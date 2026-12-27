module

public import Tag8.Local.Statement

@[expose] public section

/-!
# Production counts

The natural-number matrix records exact multiplicities. Its reduction
modulo 13 lets us count independent directions with only finite arithmetic.
-/

namespace Tag8.Local

abbrev K := Fin 13
def red := Fin.ofNat 13

theorem red_add (a b : Nat) : red (a+b) = red a + red b := by
  apply Fin.ext; exact Nat.add_mod a b 13

theorem red_mul (a b : Nat) : red (a*b) = red a * red b := by
  apply Fin.ext; exact Nat.mul_mod a b 13

abbrev Vec (n : Nat) := Fin n → K
abbrev Counts (n : Nat) := Fin n → Nat
abbrev Table (n : Nat) := Fin n → List (Fin n)

variable {n : Nat}

def col (w : List (Fin n)) : Counts n := fun i => w.count i
def at13 (x : Counts n) : Vec n := fun i => red (x i)
def basis (i : Fin n) := at13 (col [i])

theorem basis_at (i j : Fin n) : basis i j = if i = j then 1 else 0 := by
  by_cases h : i=j <;> simp [h,basis,at13,col] <;> rfl

def dot (x w : Counts n) := ((List.finRange n).map (fun a => x a * w a)).sum
def dot13 (x w : Vec n) := ((List.finRange n).map (fun a => x a * w a)).sum

theorem split_sum (f g : Fin n → Nat) (l : List (Fin n)) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem dot_add (x y w : Counts n) :
    dot (fun i => x i + y i) w = dot x w + dot y w := by
  simp only [dot,Nat.add_mul,split_sum]

theorem dot_scale (r : Nat) (x w : Counts n) :
    dot (fun i => r*x i) w = r*dot x w := by
  unfold dot
  induction List.finRange n with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add,Nat.mul_assoc]

theorem dot_unit (a : Fin n) (w : Counts n) : dot (col [a]) w = w a := by
  have aux (l : List (Fin n)) (h : l.Nodup) :
      (l.map (fun i => col [a] i * w i)).sum = if a ∈ l then w a else 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨ne,hd⟩ := List.nodup_cons.mp h
      rw [List.map_cons,List.sum_cons,ih hd]
      by_cases eq : a=i
      · subst a; simp [col,ne]
      · simp [col,eq]
  simpa [dot] using aux (List.finRange n) (List.nodup_finRange _)

theorem dot_col (u : List (Fin n)) (w : Counts n) :
    dot (col u) w = (u.map w).sum := by
  induction u with
  | nil =>
    unfold dot
    induction List.finRange n with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.sum_cons,ih];simp [col]
  | cons a u ih =>
    have eq : col (a::u) = fun i => col u i + col [a] i := by
      funext i; simp [col,List.count_cons]
    rw [eq,dot_add,ih,dot_unit,List.map_cons,List.sum_cons,Nat.add_comm]

theorem dot_mod (x w : Counts n) : dot13 (at13 x) (at13 w) = red (dot x w) := by
  unfold dot13 dot
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,red_add,red_mul]; rfl

def matrix (P : Table n) (x : Counts n) : Counts n :=
  fun i => dot x (fun a => col (P a) i)

def M (P : Table n) (x : Vec n) : Vec n :=
  fun i => dot13 x (at13 (fun a => col (P a) i))

theorem matrix_col (P : Table n) (w : List (Fin n)) :
    matrix P (col w) = col (w.flatMap P) := by
  funext i
  rw [matrix,dot_col]
  induction w with
  | nil => simp [col]
  | cons a w ih =>
    rw [List.map_cons,List.sum_cons,ih,List.flatMap_cons]
    exact List.count_append.symm

theorem M_col (P : Table n) (w : List (Fin n)) :
    M P (at13 (col w)) = at13 (col (w.flatMap P)) := by
  rw [← matrix_col]
  funext i; exact dot_mod _ _

theorem M_add (P : Table n) (x y : Vec n) :
    M P (fun i => x i + y i) = fun i => M P x i + M P y i := by
  funext i
  unfold M dot13
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem M_scale (P : Table n) (r : K) (x : Vec n) :
    M P (fun i => r*x i) = fun i => r*M P x i := by
  funext i
  unfold M dot13
  induction List.finRange n with
  | nil => simp [Fin.mul_zero]
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem M_zero (P : Table n) : M P (fun _ => 0) = fun _ => 0 := by
  have h := M_scale P 0 (fun _ => 0)
  simpa [Fin.zero_mul] using h

theorem M_diff (P : Table n) (x y : Vec n) :
    M P (fun i => x i - y i) = fun i => M P x i - M P y i := by
  have sub (a b : K) : a-b=a+12*b := by grind
  simp only [sub,M_add,M_scale]

end Tag8.Local
