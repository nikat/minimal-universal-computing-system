module

public import Tag8.Lower
public import Tag9.HistoryRun

@[expose] public section

namespace Tag8

open Tag9 (Machine Slot File Reversible Steps Forever Standard Outputs Halts put)
open Tag9.Packing (store extend packed reversible lift_forever)
variable {R : Type} [DecidableEq R]

namespace Packing

-- Each recursive call adds a finite set of private states and edges.
-- The final stage always consumes the designated output register.
def all {Q E : Type} [DecidableEq Q] [DecidableEq E]
    (m : Machine Q (Slot R) E) (o : R) (rs : List R) : Template R :=
  match rs with
  | [] => Lower.template (extend m o)
  | i::is => all (extend m i) o is
termination_by structural rs

variable {Q E : Type} [DecidableEq Q] [DecidableEq E] {m : Machine Q (Slot R) E}
    {x y : File R} {h : Nat}

theorem all_returns (o : R) (rs : List R) (rev : Reversible m)
    (reached : Steps m ⟨m.entry,store x 0 0⟩ ⟨m.halt,store y h 0⟩)
    (last : o ∉ rs) (zero : ∀ i, i ∉ rs → i ≠ o → y i=0) :
    Returns ((all m o rs).render x) (y o) := by
  induction rs generalizing Q E y h with
  | nil =>
    obtain ⟨k,step,eq⟩ := packed m o reached
    rw [all]
    refine Lower.returns (reversible _ _ rev) (by simp [extend]) step ?_ (a:=h+1) ?_
    · intro i
      by_cases he : i=o <;> simp [put,he]
      exact zero i (by simp) he
    · rw [eq,show 2*(h+1)+1=2*h+3 by omega]
  | cons i is ih =>
    obtain ⟨k,step,_⟩ := packed m i reached
    simp at last
    have hz (j : R) (away : j ∉ is) (ne : j ≠ o) : put y i 0 j = 0 := by
      by_cases eq : j=i
      · simp [put,eq]
      · simp [put,eq,zero j (by simp [eq,away]) ne]
    have h1 := ih (reversible m i rev) step last.2 hz
    rw [show put y i 0 o = y o by simp [put,last.1]] at h1
    rw [all]; exact h1

theorem all_diverges (o : R) (rs : List R) (rev : Reversible m)
    (forever : Forever m (store x 0 0)) :
    Diverges ((all m o rs).render x) := by
  induction rs generalizing Q E with
  | nil =>
    rw [all]
    exact Lower.diverges (reversible m o rev) (lift_forever o forever)
  | cons i is ih =>
    rw [all]
    exact ih (reversible m i rev) (lift_forever i forever)
end Packing

variable {Q E : Type} [DecidableEq Q] [DecidableEq E]
    (m : Machine Q R E) (o : R)

/-- Compute the entire input format from the machine and the choice of output,
without inspecting an input file or looking for a halting time. -/
def compile : Template R :=
  Packing.all (Tag9.History.machine m) o (m.regs.items.filter (· != o))

/-- Compute the initial queue by filling the already fixed template. -/
def encode (x : File R) : Eight.Word := (compile m o).render x

theorem computed (std : Standard m) {x : File R} {v : Nat} (out : Outputs m x o v) :
    Returns (encode m o x) v := by
  obtain ⟨y,path,rfl⟩ := out
  obtain ⟨h,reach⟩ := Tag9.History.finite m path 0
  refine Packing.all_returns o _ (Tag9.History.reversible m std) reach (by simp) ?_
  intro i hi ne
  exact (hi (by simp [ne,m.regs.complete])).elim

theorem infinite (std : Standard m) {x : File R} (no : ¬Halts m x) :
    Diverges (encode m o x) :=
  Packing.all_diverges o _ (Tag9.History.reversible m std) (Tag9.History.infinite m std no)

end Tag8
