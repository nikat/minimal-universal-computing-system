module

public import Examples.SevenFrames

/-!
Only the output register depends on h after the report. Keep it as a
power of the data tile or its first projection. All other letters can
be checked directly, even while the clock is disappearing.
-/

@[expose] public section

namespace Tag7.Compact
open Seven Seven.Letter

structure Tail where
  skip : Bool
  left : Word
  right : Word
  projected : Option Bool
  base : Nat
  deriving DecidableEq

namespace Tail
variable (t : Tail)

def data (h : Nat) : Word :=
  match t.projected with
  | none => block (t.base+4*h)
  | some q => F q (block (t.base+4*h))

def body (h : Nat) := t.left ++ (t.data h ++ t.right)
def view (h : Nat) := cut t.skip (t.body h)
def lane := exitBit t.skip t.left

/-- One sweep acts independently on either side of the data. A positive
base keeps the data even so that its two boundary lanes agree. -/
def pass : Tail :=
  let head := F t.skip t.left
  let rear := F t.lane t.right
  let u := exitBit t.lane t.right
  match t.projected with
  | none => ⟨u,head,rear,some t.lane,t.base⟩
  | some q => ⟨u,head,rear,none,shift t.base (!q)⟩

theorem bare (h : Nat) : Bare (t.data h) := by
  unfold data
  split
  · exact bare_block _
  · exact (bare_block _).proj _

theorem project (h : Nat) (pos : 0 < t.base) :
    exitBit t.skip (t.body h) = t.pass.skip ∧ F t.skip (t.body h) = t.pass.body h := by
  rw [body,exit_append,exit_append,splitF,splitF]
  cases a : t.projected with
  | none =>
    have hold : exitBit t.lane (t.data h) = t.lane := by
      rw [data,a]; exact evenTiles _ _
    change exitBit (exitBit t.lane (t.data h)) t.right = _ ∧
      F t.skip t.left ++ (F t.lane (t.data h) ++ F (exitBit t.lane (t.data h)) t.right) = _
    rw [hold]
    simp [pass,body,data,a]
  | some q =>
    have step := back_update q t.lane (t.base+4*h) (by omega)
    have eq : shift (t.base+4*h) (!q) = shift t.base (!q) + 4*h := by
      unfold shift; split <;> omega
    simp only [data,a,show exitBit t.skip t.left=t.lane by rfl,step.second,step.result,eq]
    simp [pass,body,data,a]

def ready := 0 < t.base ∧ 0 < t.pass.base ∧ 0 < t.pass.pass.base
instance : Decidable t.ready := by unfold ready; infer_instance

def after := t.pass.pass.pass

theorem raw (h : Nat) (ok : t.ready) :
    Triple t.skip t.pass.skip t.pass.pass.skip (t.body h) t.pass.skip t.pass.pass.skip
      t.after.skip (t.after.body h) := by
  obtain ⟨a,b⟩ := t.project h ok.1
  obtain ⟨c,d⟩ := t.pass.project h ok.2.1
  obtain ⟨e,f⟩ := t.pass.pass.project h ok.2.2
  exact ⟨a,by rw [b,c],by rw [b,d]; exact e,by rw [b,d]; exact f⟩

theorem clean (h : Nat) (l : Clean t.left) (r : Clean t.right) : Clean (t.body h) :=
  l.cat (Clean.cat (t.bare h).2 r)

/-- At most one closed group on the left and no further a on the right. -/
theorem short_scan (h : Nat) (small : (scan 0 t.left).length ≤ 1) (off : a ∉ t.right) :
    (scan 0 (t.body h)).length < 3 := by
  have splitScan (w : Word) (n : Nat) : ∃ k,
      scan n (w ++ (t.data h ++ t.right)) = scan n w ++ scan k (t.data h ++ t.right) := by
    induction w generalizing n with
    | nil => exact ⟨n,rfl⟩
    | cons x w ih =>
      cases x <;> simp only [List.cons_append,scan,List.append_assoc] <;>
        try exact ih _
      obtain ⟨k,hk⟩ := ih 0
      exact ⟨k,by rw [hk]⟩
  obtain ⟨k,e⟩ := splitScan t.left 0
  obtain ⟨m,u⟩ := scan_open _ t.right (t.bare h).1 k
  rw [body,e,u,List.length_append]
  have := scan_few _ off m
  omega

def check := decide t.ready &&
  decide (d ∉ t.left ∧ G ∉ t.left ∧ d ∉ t.right ∧ G ∉ t.right) &&
  (List.range 3).any (fun i => (t.left.drop i).take C.length == C) &&
  decide ((scan 0 t.left).length ≤ 1 ∧ a ∉ t.right)

theorem go (h : Nat) (ok : t.check = true) : Goes (t.view h) (t.after.view h) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨pos,l,r,l',r'⟩,i,_,atCell⟩,few,off⟩ := ok
  refine through (t.raw h pos) (t.clean h ⟨l,r⟩ ⟨l',r'⟩) ?_ (t.short_scan h few off)
  apply Contains.after
  refine ⟨t.left.take i,(t.left.drop i).drop C.length,?_⟩
  have eq := List.take_append_drop C.length (t.left.drop i)
  rw [atCell] at eq
  rw [eq, List.take_append_drop]


def test : Nat → Tail → Bool
  | 0, v => decide (v = ⟨true,[e],[],none,4⟩)
  | k+1, v => v.check && test k v.after

theorem drain_to_b {k} (ok : test k t = true) (h : Nat) :
    Walk quietWord (t.view h) [Seven.Letter.b] := by
  induction k generalizing t with
  | zero =>
    rw [test] at ok
    rw [of_decide_eq_true ok]
    simpa [view,body,cut,data] using drain (4+4*h)
  | succ k ih =>
    rw [test,Bool.and_eq_true] at ok
    exact (t.go h ok.1).walk.trans (ih _ ok.2)

end Tail

/-- After two commands only the output row is above exponent one. -/
def showFrame : Frame := (start 2).after.after

def shown : Tail :=
  let bnd := band showFrame.pad
  ⟨true,bnd 0 3 ++ (mid true 1 ++ bnd 3 13),
    bnd 13 15 ++ (block 1 ++ (bnd 15 17 ++ (block 1 ++ bnd 17 20))),none,5⟩

theorem shown_body (h : Nat) : showFrame.body 0 h = shown.body h := by
  simp only [Tail.body,shown,List.append_assoc]
  rfl

theorem visible (h : Nat) : decode (showFrame.view 0 h) = some (answer h) := by
  have hs := showFrame.main (by decide +kernel) 0 h
  have mask : (showFrame.view 0 h).take marker.length = marker := by
    obtain ⟨r,hr⟩ := showFrame.begins 0 h
    rw [Frame.view,hr,show showFrame.prev = true by decide +kernel]
    rfl
  have c : Clean (showFrame.view 0 h) := by
    have clean := showFrame.clean 0 h
    exact ⟨fun a => clean.1 (cut_mem a),fun a => clean.2 (cut_mem a)⟩
  rw [decode,mask,c.clear,ite_eq_left (by simp),hs]
  exact display_ok h (n:=2) (by decide)

/-- The report command and nine further commands leave just the data
block. The verified drain handles any remaining exponent. -/
theorem collapse : Tail.test 9 shown.after = true := by decide +kernel

theorem finish (h : Nat) : Reports (showFrame.view 0 h) (answer h) := by
  have ht : shown.ready := by decide +kernel
  have clean := showFrame.clean 0 h
  have front := showFrame.begins 0 h
  rw [shown_body] at clean front
  obtain ⟨s,st,silent⟩ := fromCell (shown.raw h ht) clean front
  refine ⟨_,s,.refl _,visible h,?_, silent.trans (Tail.drain_to_b _ collapse h)⟩
  rw [Frame.view,shown_body]
  exact st

/-- All inputs to template zero give one report and a later ordinary halt. -/
theorem returns (h : Nat) : FirstReport (word 0 h) (answer h) := by
  have ok : Frame.check showFrame 1 (start 2) = true := by decide +kernel
  have p := Frame.checked _ ok 0 h
  rw [← Frame.initial]
  exact ((finish h).pre p.walk).real.first

end Tag7.Compact
