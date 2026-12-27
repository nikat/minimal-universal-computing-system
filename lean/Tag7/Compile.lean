module
public import Tag7.History

@[expose] public section
namespace Tag7
open Tag9 (Machine Slot File Reversible Steps Forever Standard Outputs Halts put)
open Tag9.Packing (store extend packed reversible lift_forever)
variable {R : Type} [DecidableEq R]

namespace Packing

def all {Q E : Type} [DecidableEq Q] [DecidableEq E]
    (m : Machine Q (Slot R) E) (o : R) (rs : List R) : Template R :=
  match rs with
  | [] => Lower.template (extend m o)
  | i::is => all (extend m i) o is
termination_by structural rs

variable {Q E : Type} [DecidableEq Q] [DecidableEq E] {m : Machine Q (Slot R) E}
    {x y : File R}

theorem grows {k h n : Nat} (p : k+2=2^n*(2*h+3)) : h≤k := by
  have := Nat.le_mul_of_pos_left (2*h+3) (Nat.two_pow_pos n);omega

theorem push (i : R) (p : Reach m x y) : Reach (extend m i) x (put y i 0) := by
  intro a
  obtain ⟨h,le,path⟩ := p a
  obtain ⟨k,step,eq⟩ := packed m i path
  exact ⟨k,Nat.le_trans le (grows eq),step⟩

theorem all_returns (o : R) (rs : List R) (rev : Reversible m) (p : Reach m x y)
    (last : o ∉ rs) (zero : ∀ i, i ∉ rs → i ≠ o → y i=0) :
    Returns ((all m o rs).render x) (y o) := by
  induction rs generalizing Q E y with
  | nil =>
    obtain ⟨h,le,path⟩ := p (Lower.seed (extend m o))
    obtain ⟨k,step,eq⟩ := packed m o path
    rw [all]
    refine Lower.returns (reversible _ _ rev) (by simp [extend]) step ?_
      (Nat.le_trans le (grows eq)) (a:=h+1) ?_
    · intro i
      by_cases he : i=o <;> simp [put,he]
      exact zero i (by simp) he
    · rw [eq,show 2*(h+1)+1=2*h+3 by omega]
  | cons i is ih =>
    simp at last
    have hz (j : R) (away : j ∉ is) (ne : j ≠ o) : put y i 0 j = 0 := by
      by_cases eq : j=i
      · simp [put,eq]
      · simp [put,eq,zero j (by simp [eq,away]) ne]
    have h1 := ih (reversible m i rev) (push i p) last.2 hz
    rw [show put y i 0 o = y o by simp [put,last.1]] at h1
    rw [all]; exact h1

theorem all_diverges (o : R) (rs : List R) (rev : Reversible m)
    (forever : ∀ a, Forever m (store x a 0)) :
    Diverges ((all m o rs).render x) := by
  induction rs generalizing Q E with
  | nil =>
    rw [all]
    exact Lower.diverges (reversible m o rev) (lift_forever o (forever _))
  | cons i is ih =>
    rw [all]
    exact ih (reversible m i rev) (fun a => lift_forever i (forever a))

end Packing

variable {Q E : Type} [DecidableEq Q] [DecidableEq E]
    (m : Machine Q R E) (o : R)

/-- All constants, including the initial history, are computed from the
finite counter machine and the output port alone. -/
def compile : Template R :=
  Packing.all (Tag9.History.machine m) o (m.regs.items.filter (· != o))

def encode (x : File R) : Seven.Word := (compile m o).render x

theorem computed (std : Standard m) {x : File R} {v : Nat} (out : Outputs m x o v) :
    Returns (encode m o x) v := by
  obtain ⟨y,path,rfl⟩ := out
  refine Packing.all_returns o _ (Tag9.History.reversible m std) (History.reach m path) (by simp) ?_
  intro i hi ne
  exact (hi (by simp [ne,m.regs.complete])).elim

theorem infinite (std : Standard m) {x : File R} (no : ¬Halts m x) :
    Diverges (encode m o x) :=
  Packing.all_diverges o _ (Tag9.History.reversible m std) (History.active m std no)

end Tag7
