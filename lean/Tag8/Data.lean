module

public import Tag8.Trace

@[expose] public section

namespace Tag8
open Eight Eight.Letter

def block (n : Nat) := tiles (2^n)
def shift (n : Nat) (down : Bool) := if down then n-1 else n+1

structure Two (q p : Bool) (w out : Word) : Prop where
  first : exitBit q w = q
  second : exitBit p (F q w) = p
  result : F p (F q w) = out

theorem evenTiles (q : Bool) (n : Nat) : exitBit q (tiles n) = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tiles,exit_append,show exitBit q W = q by cases q <;> rfl,ih]

theorem paired (q p : Bool) (n : Nat) :
    Two q p (tiles (n*2)) (tiles (if q then n else n*4)) := by
  induction n with
  | zero => cases p <;> cases q <;> exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h : Two q p (W ++ W) (tiles (if q then 1 else 4)) := by
      cases p <;> cases q <;> exact ⟨rfl,rfl,rfl⟩
    rw [Nat.succ_mul,tiles,tiles,← List.append_assoc]
    refine ⟨?_,?_,?_⟩
    · rw [exit_append,h.first,ih.first]
    · rw [splitF,h.first,exit_append,h.second,ih.second]
    · rw [splitF,h.first,splitF,h.second,h.result,ih.result]
      cases q <;> simp [Nat.succ_mul,tiles]

theorem update (q p : Bool) (n : Nat) (hn : 0 < n) :
    Two q p (block n) (block (shift n q)) := by
  cases n with
  | zero => omega
  | succ n =>
    have a := paired q p (2^n)
    cases q <;> simpa [block,shift,Nat.pow_succ,Nat.mul_assoc] using a

-- The intermediate word is a power of U, shared by the two commands.
theorem pair (q p s r k : Bool) (n : Nat)
    (hn : 0 < n) (hm : 0 < shift n q)
    (legal : shift (shift n q) p = 0 → s = false) :
    let m := shift n q
    let j := shift m p
    Triple q p p (block n) q p p (F p (block m)) ∧
      Triple r s k (F p (block m)) r s (if j = 0 then !k else k) (block (shift j s)) := by
  intro m j
  have a := update q p n hn
  have c := update p r m hm
  refine ⟨⟨a.first,a.second,?_,?_⟩,⟨c.second,?_,?_,?_⟩⟩
  · rw [a.result]; exact c.first
  · rw [a.result]
  · rw [c.result]; exact evenTiles _ _
  · rw [c.result]
    by_cases hj : j = 0
    · have hs := legal hj
      change exitBit k (F s (block j)) = _
      rw [hj,hs]; cases k <;> rfl
    · rw [ite_eq_right hj]; exact (update s k j (by omega)).second
  · rw [c.result]
    by_cases hj : j = 0
    · change F k (F s (block j)) = _
      rw [hj,legal hj]; cases k <;> rfl
    · exact (update s k j (by omega)).result
end Tag8
