module

public import Tag7.Compact
public import Tag7.Action

/-!
A compact clock can be checked without constructing the large intermediate
words. A frame records the cut, the phase of the helper, twenty paddings
and four exponents. The proof checks three physical sweeps per command.
-/

@[expose] public section
namespace Tag7.Compact
open Seven Seven.Letter

structure Frame where
  prev : Bool
  middle : Bool
  padding : List Nat
  helper : Nat
  output : Nat
  first : Nat
  second : Nat
  deriving DecidableEq

def start (x : Nat) : Frame := ⟨false, true, pads, x, 6, x, x⟩

namespace Frame
variable (f : Frame)

def pad (i : Nat) := f.padding[i]?.getD 0

def lane : Nat → Bool
  | 0 => f.prev
  | i+1 => lane i ^^ odd (f.pad i)

def p := f.lane 20

def act (i : Nat) (m : Bool) : Action := ⟨m, f.p, !f.lane i, false⟩

def ok :=
  (f.act 3 f.middle).safe true f.helper &&
  (f.act 13 (!f.middle)).safe true f.output &&
  (f.act 15 (!f.middle)).safe true f.first &&
  (f.act 17 (!f.middle)).safe true f.second

def advance (i : Nat) (m : Bool) (v : Nat) :=
  ((v : Int) + (f.act i m).change).toNat

def after : Frame :=
  ⟨f.p, !f.middle, List.ofFn (n:=20) (fun i => count (f.lane i) (f.p ^^ odd i)),
    f.advance 3 f.middle f.helper, f.advance 13 (!f.middle) f.output,
    f.advance 15 (!f.middle) f.first, f.advance 17 (!f.middle) f.second⟩

/-- The helper and two sentinels each get the same extra 4n.
The output row independently gets an extra 4h. -/
def body (n h : Nat) :=
  band f.pad 0 3 ++ (Action.data f.middle f.prev (f.helper+4*n) ++
  (band f.pad 3 13 ++ (Action.data (!f.middle) f.prev (f.output+4*h) ++
  (band f.pad 13 15 ++ (Action.data (!f.middle) f.prev (f.first+4*n) ++
  (band f.pad 15 17 ++ (Action.data (!f.middle) f.prev (f.second+4*n) ++
   band f.pad 17 20)))))))

def view (n h : Nat) := cut f.prev (f.body n h)

theorem clocks {i j : Nat} (lo : i < j) (hi : j ≤ 20) :
    Triple (f.lane i) (f.p ^^ odd i) (f.p ^^ odd i) (band f.pad i j)
      (f.lane j) (f.p ^^ odd j) (f.p ^^ odd j) (band f.after.pad i j) := by
  apply live_band _ _ _ _ _ lo (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  intro k _ hk
  rw [pad, after, List.getElem?_ofFn, dite_eq_left (by omega)]
  rfl

/-- A check at the base exponent suffices for every larger input.
Strong safety keeps the row away from a parity-changing zero test. -/
theorem row {i m} {v : Nat} (ok : (f.act i m).safe true v = true) (u : Nat) :
    Triple (f.lane i) (!f.p) (!f.p) (Action.data m f.prev (v+4*u))
      (f.lane i) (!f.p) (!f.p) (Action.data (!m) f.p (f.advance i m v+4*u)) := by
  have pos : 0 < (v:Int) + (f.act i m).change := by
    have h := ok
    simp only [Action.safe, act, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  have good : (f.act i m).safe true ((v+4*u : Nat) : Int) = true := by
    rw [Int.natCast_add]
    exact Action.lift ok (by omega)
  have tr := (f.act i m).move f.prev (v+4*u) good (by intro e; contradiction)
  rw [show ((((v+4*u : Nat) : Int) + (f.act i m).change).toNat) =
    f.advance i m v + 4*u by unfold advance; omega] at tr
  simpa [act] using tr

theorem initial (n h : Nat) : (start (2+4*n)).view 0 h = word n h := by
  simp only [view,body,word,template,Template.render,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc]
  rfl

theorem clean (n h : Nat) : Clean (f.body n h) := by
  have safe (m p v) : Clean (Action.data m p v) := by
    cases m
    · exact (bare_block _).2
    · exact ((bare_block _).proj _).2
  unfold body
  repeat' first | apply band_clean | apply safe | apply Clean.cat

theorem begins (n h : Nat) : ∃ r, f.body n h = C ++ r := by
  obtain ⟨r,e⟩ := band_start f.pad (show 0 < 3 by decide)
  rw [body,e,List.append_assoc]
  exact ⟨_,rfl⟩

theorem scan_view (n h : Nat) : scan 0 (f.view n h) = scan 0 (f.body n h) := by
  obtain ⟨r,e⟩ := f.begins n h
  rw [view,e]
  cases f.prev <;> rfl

theorem last_band (x : Nat) : scan x (band f.pad 17 20) =
    (if x = 0 then [] else [x]) := by
  simpa [scan] using scan_band f.pad (show 17 < 20 by decide) x []

theorem main (m : f.middle = true) (n h : Nat) :
    scan 0 (f.view n h) =
      [5*2^(f.output+4*h), 5*2^(f.first+4*n), 5*2^(f.second+4*n)] := by
  rw [scan_view,body,scan_ignore _ _ (clock_silent _ _ _)]
  simp only [Action.data,m,Bool.not_true,↓reduceIte,Bool.false_eq_true,mid]
  rw [scan_ignore _ _ (mid_no_a _ _), scan_ignore _ _ (clock_silent _ _ _), block, block, block, scan_tiles,
    scan_band f.pad (show 13 < 15 by decide), scan_tiles,
    scan_band f.pad (show 15 < 17 by decide), scan_tiles, last_band]
  have nz (v : Nat) : 5*2^v ≠ 0 := by have := Nat.two_pow_pos v; omega
  simp [nz]

theorem quiet (n h : Nat) (ok : f.ok = true) : quietWord (f.view n h) := by
  cases m : f.middle
  · apply few
    rw [scan_view,body,scan_ignore _ _ (clock_silent _ _ _)]
    simp only [Action.data,m,Bool.not_false,↓reduceIte,Bool.false_eq_true]
    obtain ⟨z,e⟩ := scan_open _ _ (bare_block _).1 0
    rw [e]
    have off : ∀ q v, a ∉ mid q v := fun _ _ => mid_no_a _ _
    apply Nat.lt_of_le_of_lt (scan_few _ _ z) (by decide)
    simp only [List.mem_append,not_or]
    exact ⟨clock_silent _ _ _, off _ _, clock_silent _ _ _, off _ _, clock_silent _ _ _, off _ _, clock_silent _ _ _⟩
  · simp only [Frame.ok,Bool.and_eq_true] at ok
    have high := Action.tall ok.1.2
    have bound := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ f.first+4*n by omega)
    have fail : 5*2^(f.first+4*n) ≠ 10 := by omega
    simp [quietWord,decode,f.main m,readValue,fail]

theorem go (n h : Nat) (check : f.ok = true) : Goes (f.view n h) (f.after.view n h) := by
  refine ⟨f.quiet n h check, fromCell (p:=f.p) (k:=f.p) ?_ (f.clean n h) (f.begins n h)⟩
  simp only [ok,Bool.and_eq_true] at check
  have c0 := f.clocks (show 0<3 by decide) (by decide)
  have c1 := f.clocks (show 3<13 by decide) (by decide)
  have c2 := f.clocks (show 13<15 by decide) (by decide)
  have c3 := f.clocks (show 15<17 by decide) (by decide)
  have c4 := f.clocks (show 17<20 by decide) (by decide)
  simp only [show odd 0=false by rfl, show odd 3=true by rfl, show odd 13=true by rfl,
    show odd 15=true by rfl, show odd 17=true by rfl, show odd 20=false by rfl,
    Bool.xor_false, Bool.xor_true] at c0 c1 c2 c3 c4
  exact c0.cat ((f.row check.1.1.1 n).cat (c1.cat ((f.row check.1.1.2 h).cat
    (c2.cat ((f.row check.1.2 n).cat (c3.cat ((f.row check.2 n).cat c4)))))))

/-- Check k+1 commands. Compare the entire final frame, including all
paddings. A positive number of commands produces a nonempty path. -/
def check (target : Frame) : Nat → Frame → Bool
  | 0, g => g.ok && decide (g.after = target)
  | k+1, g => g.ok && check target k g.after

theorem checked {g : Frame} {k : Nat} (ok : check g k f = true) (n h : Nat) :
    Goes (f.view n h) (g.view n h) := by
  induction k generalizing f with
  | zero =>
    rw [check,Bool.and_eq_true] at ok
    rw [← of_decide_eq_true ok.2]
    exact f.go n h ok.1
  | succ k ih =>
    rw [check,Bool.and_eq_true] at ok
    exact (f.go n h ok.1).trans (ih _ ok.2)

theorem lap : check (start 6) 31 (start 6) = true := by decide +kernel

end Frame

/-- On every positive template index the 32 commands return silently. -/
theorem cycle (n h : Nat) : Goes (word (n+1) h) (word (n+1) h) := by
  have initial : (start 6).view n h = word (n+1) h := by
    rw [← Frame.initial]
    simp only [Frame.view,Frame.body,start,Nat.add_zero,Nat.mul_zero,
      show 2+4*(n+1) = 6+4*n by omega]
    rfl
  rw [← initial]
  exact Frame.checked _ Frame.lap n h

theorem diverges (n h : Nat) : Diverges (word (n+1) h) := by
  have path := cycle n h
  have safe (k) : SafeFor k (word (n+1) h) := by
    induction k with
    | zero =>
      intro j hj
      rw [show j=0 by omega]
      exact ⟨_,rfl,path.1⟩
    | succ k ih => exact path.2.extend path.1 ih
  exact fun k => safe k k (Nat.le_refl _)

end Tag7.Compact
