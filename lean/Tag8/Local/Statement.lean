module

public import Std

@[expose] public section

/-!
# Local hypotheses for the alphabet bound

Indices start at zero. The two projections are raw alternating selections,
without the possible cut that follows a physical sweep.
-/

namespace Tag8.Local
variable {α : Type}

def select (q : Bool) : List α → List α
  | [] => []
  | a::w => if q then select false w else a :: select true w

def sweep (P : α → List α) (q : Bool) (w : List α) := (select q w).flatMap P

/-- Eight clock equations, four data equations, and an eraser.
There is no bound on the lengths of productions, C or W. -/
structure Identities (P : α → List α) (e : α) (C W : List α) : Prop where
  erase : P e = []
  nonempty : W ≠ []
  clock : ∀ q p k : Bool, sweep P k (sweep P p (sweep P q C)) =
    if p && !k then List.replicate (if q then 2 else 1) e
    else if q == k then C else C ++ [e]
  data : ∀ q p : Bool, sweep P p (sweep P q (W ++ W)) =
    if q then W else W ++ W ++ W ++ W

end Tag8.Local
