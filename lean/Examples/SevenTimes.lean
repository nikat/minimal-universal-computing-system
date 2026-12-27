module

public import Examples.SevenFinish

/-!
# Exact times for the 20-cell returning family

In each sweep the part depending on h is a power of W or its first
projection. Its length is even and scales by 16^h. The two flanking
words and the cut are fixed. Count pair deletions without expanding the
input. The proof of uniqueness at *all* times comes from Compact.returns.
-/
@[expose] public section

namespace Tag7
open Seven
open Seven.Letter (b e)

/-- In the output convention of this paper even two equal observations
at different times are forbidden. -/
theorem FirstReport.at_time {w : Word} {v t : Nat} (r : FirstReport w v)
    (hit : observe w t = some v) (j y : Nat) :
    observe w j = some y ↔ j = t ∧ y = v := by
  obtain ⟨a,_,_,read,off,_,_⟩ := r
  have unique {i z : Nat} (h : observe w i = some z) : i = a := by
    by_cases he : i = a
    · exact he
    · rw [off i he] at h
      contradiction
  constructor
  · intro h
    have eq := unique h
    exact ⟨eq.trans (unique hit).symm, Option.some.inj (by rwa [← h,eq])⟩
  · rintro ⟨rfl,rfl⟩
    exact hit

/-- A sweep takes ceil(length/2) deletions, including the case where
the last old symbol is paired with the first symbol already appended. -/
private theorem costAux (old acc : Word)
    (ready : acc ++ F false old.dropLast ≠ []) :
    run ((old.length+1)/2) (old++acc) =
      some (cut (exitBit false old) (acc ++ F false old)) := by
  match old with
  | [] => simp [run,cut,exitBit,F]
  | [x] =>
    cases acc with
    | nil => exact (ready rfl).elim
    | cons y r => simp [run,step,F,cut,exitBit]
  | x::y::r =>
    have aux := costAux r (acc ++ prod x) (by
      cases r <;> simpa [F,List.append_assoc] using ready)
    rw [List.length_cons,List.length_cons,
      show (r.length+1+1+1)/2=(r.length+1)/2+1 by omega,run]
    simpa only [List.cons_append,step,Option.bind_some,List.append_assoc,F,exitBit,
      Bool.not_false,Bool.not_true] using aux

theorem sweep_time {q : Bool} {w : Word} (h : Early q w) :
    run (((cut q w).length+1)/2) (cut q w) = some (cut (exitBit q w) (F q w)) := by
  cases q with
  | false =>
    simpa [cut] using costAux w [] (by simpa [Early] using h)
  | true =>
    cases w with
    | nil => exact (h rfl).elim
    | cons x r =>
      have ready : [] ++ F false r.dropLast ≠ [] := by
        cases r with
        | nil => exact (h rfl).elim
        | cons => simpa [Early,List.dropLast_cons_cons,F] using h
      simpa [cut,F,exitBit] using costAux r [] ready

namespace Compact

private theorem projected_size (q : Bool) (n : Nat) :
    (F q (tiles n)).length = (if q then 5 else 1)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tiles,splitF,List.length_append,show exitBit q W=q by cases q <;> rfl,ih]
    cases q <;> simp [data_first.1,data_first.2] <;> omega

/-- After the clock disappears, a pair of sweeps halves the number
of tiles. The final single tile takes five steps to reach b. -/
theorem drain_time (n : Nat) : run (11*2^n-6) (block n) = some [b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := back_update false false (n+1) (by omega)
    have first := sweep_time (early_block (n+1) false)
    have second := sweep_time (early_mid (Nat.succ_pos n) false)
    rw [t.first] at first
    rw [t.second,t.result] at second
    simp only [cut, Bool.false_eq_true, ↓reduceIte,block,tiles_size,projected_size] at first second
    have pos := Nat.two_pow_pos n
    unfold block
    rw [show 11*2^(n+1)-6 =
        (10*2^(n+1)+1)/2 + ((1*2^(n+1)+1)/2 + (11*2^n-6)) by
          rw [Nat.pow_succ]; omega, run_add, first, Option.bind_some,run_add,second]
    exact ih

namespace Tail
variable (t : Tail)

/-- The length of the middle block when h=0. -/
def width : Nat := (match t.projected with
  | none => 10
  | some q => if q then 5 else 1) * 2^t.base

theorem data_size (h : Nat) : (t.data h).length = t.width * 16^h := by
  unfold data width
  cases t.projected <;> simp only [block,tiles_size,projected_size,Nat.pow_add,
    Nat.pow_mul,show 2^4=16 by rfl,Nat.mul_assoc]

def fixed := (t.left.length + t.right.length + (if t.skip then 0 else 1))/2

theorem elapsed (h : Nat) (pos : 0 < t.base) :
    ((t.view h).length + 1)/2 = t.fixed + t.width/2 * 16^h := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have twice : t.width = 2*(t.width/2) := by
    unfold width
    rw [hk,Nat.pow_succ,← Nat.mul_assoc]
    omega
  have wp : 0 < t.width := by
    apply Nat.mul_pos _ (Nat.two_pow_pos _)
    cases t.projected <;> simp <;> split <;> omega
  have dp := Nat.mul_pos wp (Nat.two_pow_pos (4*h))
  rw [Nat.pow_mul,show 2^4=16 by rfl] at dp
  rw [view,body,cut,fixed]
  cases t.skip <;> simp only [Bool.false_eq_true,↓reduceIte,List.length_tail,
    List.length_append,t.data_size] <;>
    have e := congrArg (· * 16^h) twice <;> rw [Nat.mul_assoc 2] at e <;> omega

/-- A finite certificate checks positivity and an early emission, and
accumulates the constant and variable parts of the time. -/
def tally : Nat → Tail → Option (Tail × Nat × Nat)
  | 0, v => some (v,0,0)
  | k+1, v =>
    if 0 < v.base ∧ 14 < v.pass.left.length + v.pass.width + v.pass.right.length then
      match tally k v.pass with
      | none => none
      | some (u,d,m) => some (u,v.fixed+d,v.width/2+m)
    else none

theorem timed {k : Nat} {u : Tail} {a c : Nat}
    (cert : tally k t = some (u,a,c)) (h : Nat) :
    run (a+c*16^h) (t.view h) = some (u.view h) := by
  induction k generalizing t a c with
  | zero =>
    simp only [tally,Option.some.injEq,Prod.mk.injEq] at cert
    obtain ⟨rfl,rfl,rfl⟩ := cert
    simp [run]
  | succ k ih =>
    have ok : 0 < t.base ∧ 14 < t.pass.left.length + t.pass.width + t.pass.right.length := by
      apply Classical.byContradiction
      intro bad
      simp [tally,bad] at cert
    obtain ⟨cutEq,stepEq⟩ := t.project h ok.1
    have early : Early t.skip (t.body h) := by
      apply Early.of_long
      rw [stepEq,body,List.length_append,List.length_append,data_size]
      have bound := Nat.le_mul_of_pos_right t.pass.width (show 0 < 16^h by
        exact Nat.pow_pos (by decide))
      omega
    have one := sweep_time early
    rw [stepEq,cutEq,← view,← view,t.elapsed h ok.1] at one
    cases eq : tally k t.pass with
    | none => simp [tally,ok,eq] at cert
    | some value =>
      obtain ⟨v,d,m⟩ := value
      simp [tally,ok,eq] at cert
      obtain ⟨rfl,rfl,rfl⟩ := cert
      rw [Nat.add_mul,show t.fixed+d+(t.width/2*16^h+m*16^h) =
         t.fixed+t.width/2*16^h+(d+m*16^h) by omega,run_add,one]
      exact ih _ eq
end Tail

def initial : Tail :=
  ⟨false,cells 0 3 ++ mid false 2 ++ cells 3 13,
    cells 13 15 ++ block 2 ++ cells 15 17 ++ block 2 ++ cells 17 20,none,6⟩

theorem initial_view (h : Nat) : initial.view h = word 0 h := by
  simp only [Tail.view,Tail.body,Tail.data,initial,word,template,Template.render,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rfl

theorem input_size (h : Nat) : (word 0 h).length = 390 + 640*16^h := by
  rw [← initial_view]
  change (initial.body h).length = _
  rw [Tail.body,List.length_append,List.length_append,Tail.data_size,
    show initial.width=640 by decide,show initial.left.length=204 by decide +kernel,
    show initial.right.length=186 by decide +kernel]
  omega

set_option maxRecDepth 8192 in
theorem report_time (h j y : Nat) :
    observe (word 0 h) j = some y ↔ j = 962+944*16^h ∧ y = answer h := by
  apply (returns h).at_time
  have cert : Tail.tally 6 initial = some (shown,962,944) := by decide +kernel
  have run6 := initial.timed cert h
  rw [initial_view] at run6
  rw [observe,run6,Option.bind_some]
  have eq : shown.view h = showFrame.view 0 h := by
    rw [Tail.view,Frame.view,shown_body]
    rfl
  rw [eq,visible]

set_option maxRecDepth 8192 in
theorem halt_time (h : Nat) :
    run (3056+3442*16^h) (word 0 h) = some [b] := by
  have cert : Tail.tally 36 initial = some (⟨true,[e],[],none,4⟩,3062,3266) :=
    by decide +kernel
  have run36 := initial.timed cert h
  rw [initial_view] at run36
  rw [show 3056+3442*16^h = 3062+3266*16^h + (11*2^(4+4*h)-6) by
    rw [Nat.pow_add,Nat.pow_mul,show 2^4 = 16 by rfl]
    have := Nat.pow_pos (n:=h) (show 0 < 16 by decide)
    omega,run_add,run36,Option.bind_some]
  simpa [Tail.view,cut,Tail.body,Tail.data] using drain_time (4+4*h)

set_option exponentiation.threshold 512 in
/-- The return value can itself be seven. The input has more than 10^154
letters, so this uses symbolic timing instead of generating a literal word. -/
theorem seven (j y : Nat) : observe (word 0 126) j = some y ↔
    j = 962+944*2^504 ∧ y = 7 := by
  rw [report_time,show answer 126 = 7 by decide +kernel,show 16^126=2^504 by
    rw [show 504=4*126 by rfl,Nat.pow_mul]]

#print axioms report_time
#print axioms halt_time
#print axioms seven
end Compact
end Tag7
