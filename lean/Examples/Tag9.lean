module

import Solution

/-!
Two general instances of the theorem, covering both kinds of behavior.
These do not unfold the enormous physical input words.
-/

namespace Tag9.Examples

private theorem addOne {n : Nat} (i : Fin n) :
    PartialRecursive (n:=n) (fun x v => v = x i + 1) := by
  have h := PartialRecursive.comp (g:=fun _ => fun x v => v = x i)
    PartialRecursive.succ (fun _ => PartialRecursive.proj i)
  have eq : (fun x v => ∃ y : File (Fin 1), (∀ j : Fin 1, y j = x i) ∧ v = y 0 + 1)
      = (fun x v => v = x i + 1 : Graph n) := by
    funext x v
    apply propext
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [hy 0]
    · intro hv
      exact ⟨fun _ => x i,fun _ => rfl,hv⟩
  rw [← eq]
  exact h

private def base : Graph 1 := fun x v => v = x 0
private def step : Graph 3 := fun x v => v = x 0 + 1

private theorem add (x : File (Fin 1)) (n v : Nat) :
    Iteration base step x n v ↔ v = x 0 + n := by
  constructor
  · intro h
    induction h with
    | start b => exact b
    | @next j w u _ s ih =>
      change u = w+1 at s
      omega
  · intro hv
    subst v
    induction n with
    | zero => exact .start rfl
    | succ n ih => exact .next ih rfl

/-- One finite template for all pairs of summands. -/
example : ∃ t : Template (Fin 2), ∀ p x, FirstReport (t.render (inputs p x)) (p+x) := by
  have h := PartialRecursive.prec (f:=base) (g:=step) (.proj 0) (addOne 0)
  obtain ⟨t,ht⟩ := nine_symbols.2 h
  refine ⟨t,fun p x => ((ht (inputs p x)).1 _).mpr ?_⟩
  exact (add _ _ _).mpr (Nat.add_comm p x)

/-- A minimization with no zero gives infinite silent runs for every input. -/
example : ∃ t : Template (Fin 1), ∀ x, Diverges (t.render x) := by
  have h := PartialRecursive.mu (n:=1) (addOne 0)
  obtain ⟨t,ht⟩ := nine_symbols.2 h
  refine ⟨t,fun x => (ht x).2.mpr ?_⟩
  rintro ⟨v,hv,_⟩
  exact Nat.succ_ne_zero _ hv.symm

end Tag9.Examples
