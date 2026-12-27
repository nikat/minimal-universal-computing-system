module
public import Tag7.Action

@[expose] public section
namespace Tag7

abbrev Tape := Nat → Action

namespace Tape

def tail (a : Tape) (i : Nat) : Tape := fun j => a (i+j)
def total (a : Tape) : Nat → Int
  | 0 => 0
  | n+1 => total a n + (a n).change

theorem concat (a : Tape) (n m : Nat) :
    total a (n+m) = total a n + total (tail a n) m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [←Nat.add_assoc,total,ih,total,Int.add_assoc];rfl

theorem first (a : Tape) (m : Nat) :
    total a (m+1) = (a 0).change + total (tail a 1) m := by
  rw [Nat.add_comm,concat,total,total,Int.zero_add]

theorem bounded (a : Tape) (n : Nat) : -(2*(n:Int)) ≤ total a n ∧ total a n ≤ 2*n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have := (a n).limit;omega

theorem total_eq {a b : Tape} {n : Nat} (eq : ∀ i, i<n → (a i).change=(b i).change) :
    total a n = total b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,eq _ (by omega),ih (fun i hi => eq _ (by omega))]

/-- A row trajectory, at the literal command times. Strong mode
ensures a second sentinel can always exclude a premature readout. -/
structure Path (a : Tape) (n : Nat) (s : Bool) (x y : Int) : Prop where
  result : x+total a n=y
  safe : ∀ i, i<n → (a i).safe s (x+total a i)=true

namespace Path
variable {a b : Tape} {n m : Nat} {s : Bool} {x y z : Int}

theorem nil (a : Tape) (s x) : Path a 0 s x x := ⟨by simp [total],by intro i hi;omega⟩

theorem join (h : Path a n s x y) (g : Path (tail a n) m s y z) :
    Path a (n+m) s x z := by
  refine ⟨by rw [concat,←Int.add_assoc,h.result,g.result],?_⟩
  intro i hi
  by_cases hl : i<n
  · exact h.safe _ hl
  rw [show i=n+(i-n) by omega,concat,←Int.add_assoc,h.result]
  exact g.safe _ (by omega)

theorem join_eq (h : Path a n s x y) (g : Path b m s y z) (eq : ∀ i, i<m → a (n+i) = b i) :
    Path a (n+m) s x z := by
  apply h.join
  have he (k : Nat) (hk : k≤m) : total (tail a n) k = total b k :=
    total_eq fun i hi => congrArg Action.change (eq _ (by omega))
  refine ⟨by rw [he m (Nat.le_refl _),g.result],?_⟩
  intro i hi
  rw [he i (by omega),tail];simpa [eq i hi] using g.safe i hi

theorem copy (h : Path a n s x y) (eq : ∀ i, i<n → b i = a i) :
    Path b n s x y := by
  have he (k : Nat) (hk : k≤n) : total b k = total a k :=
    total_eq fun i hi => congrArg Action.change (eq _ (by omega))
  exact ⟨by rw [he n (by omega),h.result],fun i hi => by
    rw [he i (by omega),eq _ hi];exact h.safe _ hi⟩

theorem plus (h : Path a n true x y) (d : Int) (hd : 0≤d) :
    Path a n true (x+d) (y+d) := by
  refine ⟨by have := h.result;omega,fun i hi => ?_⟩
  rw [Int.add_right_comm]
  exact Action.lift (h.safe i hi) hd

theorem raise (h : Path a n true x y) {x' y' : Int} (le : x≤x') (eq : y'=y+(x'-x)) :
    Path a n true x' y' := by
  have u := h.plus (x'-x) (by omega)
  rw [show x+(x'-x)=x' by omega,←eq] at u; exact u

theorem weak (h : Path a n true x y) (s) : Path a n s x y :=
  ⟨h.result,fun i hi => (h.safe i hi |> Action.weaken) s⟩

theorem upper (a : Tape) (n : Nat) (off : ∀ i, i<n → (a i).hit=false)
    (high : 2*n+2 ≤ x) : Path a n true x (x+total a n) := by
  refine ⟨rfl,fun i hi => Action.high (off i hi) ?_ _⟩
  have := bounded a i; omega

theorem step (h : Path a (n+1) s x y) :
    (a 0).safe s x=true ∧ Path (tail a 1) n s (x+(a 0).change) y := by
  have start := h.safe 0 (by omega)
  have res := h.result
  rw [first] at res
  refine ⟨by simpa [total] using start,⟨by omega,fun i hi => ?_⟩⟩
  have next := h.safe (i+1) (by omega)
  rw [first,←Int.add_assoc] at next
  rw [tail]; simpa [Nat.add_comm] using next

end Path

/-- Finite certificates, evaluated in the kernel. -/
def check (a : Tape) (s : Bool) (x : Int) : Nat → Bool
  | 0 => true
  | n+1 => check a s x n && (a n).safe s (x+total a n)

def cert (a : Tape) (n : Nat) (s : Bool) (x y : Int) :=
  check a s x n && decide (x+total a n=y)

theorem checked {a : Tape} {n s x y} (h : cert a n s x y = true) : Path a n s x y := by
  obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hr,?_⟩
  clear h hr
  induction n with
  | zero => intros;omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at he
    intro i hi
    by_cases e : i=n
    · subst i;exact he.2
    exact ih he.1 _ (by omega)

end Tape
end Tag7
