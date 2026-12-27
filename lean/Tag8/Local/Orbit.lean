module

public import Tag8.Local.Alignment

@[expose] public section

/-!
# Two cyclic spaces over the field of 13 elements

For a nonzero x with M³x = 6x, the three vectors x, Mx, M²x are
independent. For M²y = 5y two suffice. We check the two very small
norm polynomials in the field, independently of alphabet size.
-/

namespace Tag8.Local

set_option maxHeartbeats 2000000 in
theorem cubic : ∀ a b c : K,
    a*a*a + 6*b*b*b + 10*c*c*c - 5*a*b*c = 0 → a=0 ∧ b=0 ∧ c=0 := by decide +kernel

theorem quadratic : ∀ a b : K, a*a - 5*b*b = 0 → a=0 ∧ b=0 := by decide +kernel

theorem no_zero_divisors : ∀ a b : K, a*b=0 → b ≠ 0 → a=0 := by decide +kernel

theorem solve3 (a b c u v w : K) (hu : u ≠ 0)
    (first : a*u + b*v + c*w = 0)
    (second : a*v + b*w + c*(6*u) = 0)
    (third : a*w + b*(6*u) + c*(6*v) = 0) : a=0 ∧ b=0 ∧ c=0 := by
  apply cubic
  apply no_zero_divisors _ u _ hu
  calc
    _ = (a*a-6*b*c)*(a*u + b*v + c*w) + (6*c*c-a*b)*(a*v + b*w + c*(6*u)) +
        (b*b-a*c)*(a*w + b*(6*u) + c*(6*v)) := by grind
    _ = 0 := by rw [first,second,third];grind

theorem solve2 (a b u v : K) (hu : u ≠ 0)
    (first : a*u+b*v=0) (second : a*v+b*(5*u)=0) : a=0 ∧ b=0 := by
  apply quadratic
  apply no_zero_divisors _ u _ hu
  calc
    _ = a*(a*u+b*v) - b*(a*v+b*(5*u)) := by grind
    _ = 0 := by rw [first,second];grind

variable {n : Nat} {P : Table n} {x y z : Vec n}

def three (P : Table n) (x : Vec n) (a b c : K) : Vec n :=
  fun i => a*x i + b*M P x i + c*M P (M P x) i
def twoSpace (P : Table n) (y : Vec n) (a b : K) : Vec n :=
  fun i => a*y i + b*M P y i

theorem three_free (hx : ∃ i, x i ≠ 0)
    (act : M P (M P (M P x)) = fun i => 6*x i)
    {a b c : K} (zero : three P x a b c = fun _ => 0) : a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨i,hi⟩ := hx
  have h1 := congrArg (M P) zero
  have h2 := congrArg (M P) h1
  unfold three at h1 h2
  simp only [M_add,M_scale,act,M_zero] at h1 h2
  exact solve3 _ _ _ _ _ _ hi (congrFun zero i) (congrFun h1 i) (congrFun h2 i)

theorem two_free (hy : ∃ i, y i ≠ 0) (act : M P (M P y) = fun i => 5*y i)
    {a b : K} (zero : twoSpace P y a b = fun _ => 0) : a=0 ∧ b=0 := by
  obtain ⟨i,hi⟩ := hy
  have h1 := congrArg (M P) zero
  unfold twoSpace at h1
  simp only [M_add,M_scale,act,M_zero] at h1
  exact solve2 _ _ _ _ hi (congrFun zero i) (congrFun h1 i)

theorem three_act (act : M P (M P (M P x)) = fun i => 6*x i) (a b c : K) :
    let w := three P x a b c
    M P (M P (M P w)) = fun i => 6*w i := by
  unfold three
  simp only [M_add,M_scale,act]
  funext i; grind

theorem two_act (act : M P (M P y) = fun i => 5*y i) (a b : K) :
    let w := twoSpace P y a b
    M P (M P w) = fun i => 5*w i := by
  unfold twoSpace
  simp only [M_add,M_scale,act]
  funext i; grind

def third (e b : Fin n) (z : Vec n) (a d f : K) : Vec n :=
  fun i => a*basis e i + d*basis b i + f*z i

theorem third_free {e b : Fin n} (ne : b ≠ e)
    (hz : ∃ i, i ≠ e ∧ i ≠ b ∧ z i ≠ 0)
    {a d f : K} (zero : third e b z a d f = fun _ => 0) : a=0 ∧ d=0 ∧ f=0 := by
  obtain ⟨i,ie,ib,hi⟩ := hz
  have h := congrFun zero i
  simp only [third,basis_at,ite_eq_right (Ne.symm ie),ite_eq_right (Ne.symm ib)] at h
  have eq : f=0 := no_zero_divisors _ _ (by grind) hi
  have u := congrFun zero e
  have v := congrFun zero b
  simp [third,basis_at,ne,Ne.symm ne,eq,Fin.zero_mul,Fin.mul_zero,Fin.mul_one,Fin.add_zero,Fin.zero_add]
    at u v
  exact ⟨u,v,eq⟩

theorem third_act {e b : Fin n} (he : killed P (basis e)) (hb : killed P (basis b))
    (hz : killed P z) (a d f : K) : killed P (third e b z a d f) := by
  unfold killed at *
  unfold third
  simp only [M_add,M_scale,he,hb,hz]
  funext i;grind

/-- The sixth power acts by 10, 8 and 0 on the three components. -/
theorem direct (hx : M P (M P (M P x)) = fun i => 6*x i)
    (hy : M P (M P y) = fun i => 5*y i) (hz : killed P z)
    (sum : (fun i => x i + y i + z i) = fun _ => 0) :
    x = (fun _ => 0) ∧ y = (fun _ => 0) ∧ z = (fun _ => 0) := by
  unfold killed at hz
  have once := congrArg (iter (M P) 6) sum
  simp only [iter,M_add,hx,hy,hz,M_scale,M_zero] at once
  have twice := congrArg (iter (M P) 6) once
  simp only [iter,M_add,hx,hy,M_scale,M_zero] at twice
  have all (i : Fin n) : x i = 0 ∧ y i = 0 ∧ z i = 0 := by
    have h0 := congrFun sum i
    have h1 := congrFun once i
    have h2 := congrFun twice i
    grind
  exact ⟨funext fun i => (all i).1,funext fun i => (all i).2.1,funext fun i => (all i).2.2⟩

def assemble (P : Table n) (x y z : Vec n) (e b : Fin n) (v : Vec 8) : Vec n :=
  fun i => three P x (v 0) (v 1) (v 2) i + twoSpace P y (v 3) (v 4) i +
    third e b z (v 5) (v 6) (v 7) i

theorem independent (hx : ∃ i, x i ≠ 0) (act : M P (M P (M P x)) = fun i => 6*x i)
    (hy : ∃ i, y i ≠ 0) (data : M P (M P y) = fun i => 5*y i)
    {e b : Fin n} (ne : b ≠ e) (he : killed P (basis e)) (hb : killed P (basis b))
    (hz : killed P z) (off : ∃ i, i ≠ e ∧ i ≠ b ∧ z i ≠ 0) :
    Function.Injective (assemble P x y z e b) := by
  intro u v eq
  let r := fun i => u i - v i
  have diff : assemble P x y z e b r = fun _ => 0 := by
    funext i
    have h := congrFun eq i
    unfold assemble three twoSpace third at h ⊢
    unfold r;grind
  obtain ⟨a,d,g⟩ := direct (three_act act (r 0) (r 1) (r 2)) (two_act data (r 3) (r 4))
    (third_act he hb hz (r 5) (r 6) (r 7)) diff
  obtain ⟨v0,v1,v2⟩ := three_free hx act a
  obtain ⟨v3,v4⟩ := two_free hy data d
  obtain ⟨v5,v6,v7⟩ := third_free ne off g
  have all (i : Fin 8) : r i = 0 := by
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  funext i
  have hi : u i - v i = 0 := all i
  grind

end Tag8.Local
