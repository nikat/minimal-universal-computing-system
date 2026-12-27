module

import Solution
import Examples.Tag7
import Examples.SevenTimes
import Examples.SevenChecks
import Examples.Tag8
import Examples.Tag9
import Examples.Seeds

/-!
Three checks of the interface for arbitrary initial values. In particular,
a machine may start at halt with an empty transition table. The same pair
of complementary guards also implements both increment and an infinite loop.
-/
namespace Tag10.Examples

private def immediate : Machine 1 1 0 where
  start := 0
  halt := 0
  src := Fin.elim0
  dst := Fin.elim0
  test := Fin.elim0
  zero := Fin.elim0
  write := Fin.elim0

example (n : Nat) : Returns (encode immediate (fun _ => n) 0) n := by
  have h : immediate.Standard := by
    intro s x ne
    exact (ne (Subsingleton.elim s _)).elim
  exact ((simulation _ _ _ h).1 n).mpr (.done _)

private def tick (d : Fin 2) : Machine 2 1 2 where
  start := 0
  halt := 1
  src := fun _ => 0
  dst := fun _ => d
  test := fun _ => 0
  zero := fun i => decide (i = 0)
  write := fun _ _ => .up

private theorem valid (d) : (tick d).Standard := by
  intro s x ne
  simp [Machine.enabled, tick] at ne ⊢
  have eq : s = 0 := by omega
  by_cases h : x 0 = 0 <;> simp [eq,h]

example (n : Nat) : Returns (encode (tick 1) (fun _ => n) 0) (n+1) := by
  apply ((simulation _ _ _ (valid 1)).1 _).mpr
  obtain ⟨i,hi⟩ := ((valid 1) 0 (fun _ => n) (by decide)).1
  exact .next i (by decide) ((hi i).mpr rfl) (.done _)

example (n : Nat) : Diverges (encode (tick 0) (fun _ => n) 0) := by
  apply (simulation _ _ _ (valid 0)).2.mpr
  have loop (s x y) (run : (tick 0).Output 0 s x y) : s ≠ 0 := by
    induction run with
    | done => decide
    | next _ _ _ _ ih => exact (ih rfl).elim
  rintro ⟨y,run⟩
  exact loop _ _ _ run rfl

end Tag10.Examples
