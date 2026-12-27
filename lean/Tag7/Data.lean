module

public import Tag7.Trace

@[expose] public section

namespace Tag7
open Seven Seven.Letter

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
    Two q p (tiles (n*2)) (tiles (if q then n*4 else n)) := by
  induction n with
  | zero => cases p <;> cases q <;> exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h : Two q p (W ++ W) (tiles (if q then 4 else 1)) := by
      cases p <;> cases q <;> exact ⟨rfl,rfl,rfl⟩
    rw [Nat.succ_mul,tiles,tiles,← List.append_assoc]
    refine ⟨?_,?_,?_⟩
    · rw [exit_append,h.first,ih.first]
    · rw [splitF,h.first,exit_append,h.second,ih.second]
    · rw [splitF,h.first,splitF,h.second,h.result,ih.result]
      cases q <;> simp [Nat.succ_mul,tiles]

theorem update (q p : Bool) (n : Nat) (hn : 0 < n) :
    Two (!q) p (block n) (block (shift n q)) := by
  cases n with
  | zero => omega
  | succ n =>
    have a := paired (!q) p (2^n)
    cases q <;> simpa [block,shift,Nat.pow_succ,Nat.mul_assoc] using a

end Tag7
