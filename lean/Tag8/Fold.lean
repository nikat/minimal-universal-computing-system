module

public import Tag8.Stream

@[expose] public section

namespace Tag8.Program
open Tag9 (Mask mask differences differences_pow)

variable {α : Type} [DecidableEq α] (P : Program α)

def fold (k : Nat) : Mask := differences (P.size - P.span k) P.g

theorem closed (t : Int) : mask P.g t P.len = false := by
  have e : P.len+1=P.size := by have := P.size_pos;unfold len;omega
  have pow : P.size = 2^(9+2*(P.height+P.depth)) := P.span_pow _
  have hg : P.g (t-P.size) = P.g t := by
    simpa using (P.period (t-P.size)).symm
  rw [mask,e,pow,differences_pow,← pow,hg,Bool.xor_self]

def clock : Clock α where
  toDevice := P.device
  g := P.g
  closed := P.closed
  odd := P.odd
  radius := P.radius
  spacing := P.spacing

theorem fold_top : P.fold P.depth = P.g := by
  unfold fold; rw [show P.size=P.span P.depth by rfl,Nat.sub_self];rfl

theorem gap_fold (j) : (fun t => mask P.g t (P.gap j)) = P.fold (P.index j) := by
  have eq : P.gap j + 1 = P.size-P.span (P.index j) := by
    have := P.room j
    unfold gap len at *;omega
  funext s
  rw [mask,eq];rfl

theorem fold_period {r : Nat} (hr : r ≤ P.depth) (t : Int) :
    P.fold r (t+↑(P.span r)) = P.fold r t := by
  have small : P.span r ≤ P.size := Nat.mul_le_mul_left _ (P.width_mono hr)
  have h := P.closed (t+P.span r)
  rw [mask,show P.len+1=P.size by have := P.size_pos;unfold len;omega,
    show P.size=(P.size-P.span r)+P.span r by omega,dif_add] at h
  change differences (P.span r) (P.fold r) (t+P.span r) = false at h
  rw [P.span_pow,differences_pow,← P.span_pow,Int.add_sub_cancel] at h
  simpa using h

theorem fold_reduce {r : Nat} (hr : r ≤ P.depth) (s c : Nat) :
    P.fold r (instant s c) = P.fold r (instant (s%P.width r) c) := by
  have aux (a n : Nat) :
      P.fold r (instant (a+P.width r*n) c) = P.fold r (instant a c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,show instant (a+(P.width r*n+P.width r)) c =
        instant (a+P.width r*n) c + ↑(P.span r) by unfold instant span;omega,
        P.fold_period hr,ih]
  have h := aux (s%P.width r) (s/P.width r)
  rwa [Nat.mod_add_div] at h

theorem fold_four (r : Nat) (hr : r < P.depth) (i c : Nat) :
    let f := fun j => P.fold (r+1) (instant j c)
    let w := P.width r
    P.fold r (instant i c) = (f i ^^ f (i+w) ^^ f (i+2*w) ^^ f (i+3*w)) := by
  have small : P.span (r+1) ≤ P.size := Nat.mul_le_mul_left _ (P.width_mono hr)
  have eq : P.size-P.span r = (P.size-P.span (r+1)) + 3*P.span r := by
    rw [span,P.width_next] at small
    rw [span,span,P.width_next];omega
  have shift : P.fold r (instant i c) = P.fold r (instant (i+3*P.width r) c) := by
    have h := P.fold_reduce (r:=r) (by omega) (i+3*P.width r) c
    rw [Nat.add_mul_mod_self_right,← P.fold_reduce (by omega)] at h
    exact h.symm
  intro f w
  rw [shift,fold,eq,dif_add,triple_difference _ ⟨_,P.span_pow _⟩]
  rw [show instant (i+3*P.width r) c - ↑(P.span r) = instant (i+2*w) c by
        unfold instant span w;omega,
      show instant (i+3*P.width r) c - ↑(2*P.span r:Nat) = instant (i+w) c by
        unfold instant span w;omega,
      show instant (i+3*P.width r) c - ↑(3*P.span r:Nat) = instant i c by
        unfold instant span;omega]
  change (f (i+3*w) ^^ f (i+2*w) ^^ f (i+w) ^^ f i) = _
  simp only [Bool.xor_assoc,Bool.xor_comm]

end Tag8.Program
