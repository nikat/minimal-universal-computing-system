module

public import Tag8.Local.Matrix

@[expose] public section

namespace Tag8.Local

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, v => v
  | i+1, v => f (iter f i v)

variable {n : Nat} (P : Table n)

theorem projected (q : Bool) (w : List (Fin n)) :
    matrix P (col w) = fun i => col (sweep P q w) i + col (sweep P (!q) w) i := by
  rw [matrix_col]
  funext i
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons x w ih =>
    have tail := ih false
    cases q <;> simp [col,sweep,select] at * <;> omega

theorem linear (x y : Counts n) :
    matrix P (fun j => x j + y j) = fun j => matrix P x j + matrix P y j := by
  funext j; exact dot_add ..

theorem scale (r : Nat) (x : Counts n) :
    matrix P (fun j => r * x j) = fun j => r * matrix P x j := by
  funext j; exact dot_scale ..

theorem two (w : List (Fin n)) (i : Fin n) :
    iter (matrix P) 2 (col w) i =
      (col (sweep P false (sweep P false w)) i + col (sweep P true (sweep P false w)) i) +
      (col (sweep P false (sweep P true w)) i + col (sweep P true (sweep P true w)) i) := by
  change matrix P (matrix P (col w)) i = _
  rw [projected P false w]
  rw [linear,projected P false,projected P false]; rfl

variable {P} {e : Fin n} {C W : List (Fin n)} (h : Identities P e C W)
include h

theorem data_counts : iter (matrix P) 2 (col W) = fun i => 5 * col W i := by
  funext i
  have eq := two P (W ++ W) i
  have twice : col (W ++ W) = fun j => 2*col W j := by
    funext j; simp [col,Nat.two_mul]
  rw [twice,h.data,h.data,h.data,h.data] at eq
  simp only [iter,scale,col,List.count_append,↓reduceIte,Bool.false_eq_true] at eq ⊢
  unfold col
  omega

def V (P : Table n) (C : List (Fin n)) (q : Bool) := select true (sweep P q C)

theorem halves (q : Bool) :
    sweep P false (V P C q |>.flatMap P) = (if q then [e,e] else [e]) ∧
    sweep P true (V P C q |>.flatMap P) = (if q then C else C++[e]) := by
  cases q <;> exact ⟨h.clock _ true false,h.clock _ true true⟩

theorem equal_counts : matrix P (matrix P (col (V P C false))) =
    matrix P (matrix P (col (V P C true))) := by
  rw [matrix_col,matrix_col P (V P C true),projected P false,projected P false]
  have aux := halves h
  simp only [Bool.not_false,(aux false).1,(aux false).2,(aux true).1,(aux true).2,
    ↓reduceIte,Bool.false_eq_true]
  funext i; simp [col,List.count_cons];omega

theorem clock_counts : iter (matrix P) 3 (col (C++[e])) = fun i => 6 * col (C++[e]) i := by
  have start : matrix P (col (C++[e])) = matrix P (col C) := by
    rw [matrix_col,matrix_col]
    simp [h.erase]
  funext i
  change matrix P (matrix P (matrix P (col (C++[e])))) i = _
  rw [start,projected P false C]
  rw [linear,linear]
  change iter (matrix P) 2 (col (sweep P false C)) i +
    iter (matrix P) 2 (col (sweep P true C)) i = _
  rw [two,two]
  simp only [h.clock]
  simp [col,List.count_cons,List.replicate_succ];omega

omit h
variable (P)

theorem iter_scale (d r : Nat) (x : Counts n) :
    iter (matrix P) d (fun j => r * x j) = fun j => r * iter (matrix P) d x j := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iter,ih,scale];rfl

theorem iter_mod (d : Nat) (x : Counts n) :
    iter (M P) d (at13 x) = at13 (iter (matrix P) d x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iter,ih,iter]
    funext i;exact dot_mod ..

/-- Divide away common factors of 13 before reducing the eigenvector.
In particular we need no restriction on the multiplicities in a tile. -/
theorem normalize (d r : Nat) (x : Counts n) (a : Fin n) (pos : 0 < x a)
    (eq : iter (matrix P) d x = fun i => r * x i) :
    ∃ v : Vec n, (∃ i, v i ≠ 0) ∧ iter (M P) d v = fun i => red r * v i := by
  by_cases div : ∀ i, x i % 13 = 0
  · let y : Counts n := fun i => x i / 13
    have val (i) : 13 * y i = x i := by have := div i;unfold y;omega
    have repr : x = fun i => 13*y i := funext fun i => (val i).symm
    have scaled : iter (matrix P) d y = fun i => r * y i := by
      rw [repr,iter_scale] at eq
      funext i
      have h := congrFun eq i
      change 13 * iter (matrix P) d y i = r * (13*y i) at h
      rw [Nat.mul_left_comm] at h
      omega
    have lt : y a < x a := by have := val a; omega
    exact normalize d r y a (by have := val a; omega) scaled
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp div
    refine ⟨at13 x,⟨i,fun h => hi (congrArg Fin.val h)⟩,?_⟩
    rw [iter_mod,eq];funext j; exact red_mul _ _
termination_by x a

theorem nonzero {w : List (Fin n)} (h : w ≠ []) : ∃ a, 0 < col w a := by
  cases w with
  | nil => contradiction
  | cons a l => exact ⟨a,by simp [col]⟩

end Tag8.Local
