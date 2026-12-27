module
public import Tag7.Pascal
public import Tag7.Bridge

@[expose] public section
namespace Tag7

theorem pas_translate {u : Nat} (h : Dyad u) (b : Nat) {a : Bits}
    (off : ∀ i, i < u*b → a i = false) {t : Nat} (ht : t < u) :
    pas a (u*b+t) = pas (fun i => a (u*b+i)) t := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ] at *
    rw [Nat.add_comm (u*b) u, Nat.add_assoc, pas_add a h]
    rw [ih (fun i hi => by rw [off i (by omega),off (u+i) (by omega)];rfl)]
    apply pas_eq
    intro i hi
    simp only [off (u*b+i) (by omega),Bool.false_xor,Nat.add_assoc]

/-- A clock block has length B. 2H is the length of a half-period.
The two modified subblocks each have length r. -/
structure Shape where
  B : Nat
  r : Nat
  H : Nat
  small : 4096 ≤ B
  bp : Dyad B
  rp : Dyad r
  hp : Dyad H
  br : B < r
  room : 4*r ≤ H
  div : 2*r ∣ H
  divides : B ∣ r

namespace Shape
variable (S : Shape)

def m := 2*S.H
def J := S.H-2*S.r
def gap1 := S.H-S.r+S.B
def start (x : List Bool) : Bits :=
  fun i => if i < S.B then false else !bits x (i-S.B)
def patch (x : List Bool) (i : Nat) : Bool :=
  let j := i-S.J
  if i < S.J ∨ S.H ≤ i then false else
    if j < S.r then pas (S.start x) j else !(pas (S.start x) (j-S.r))

theorem dx : Dyad (2*S.r) := Dyad.mul ⟨1,rfl⟩ S.rp
theorem mp : Dyad S.m := Dyad.mul ⟨1,rfl⟩ S.hp
theorem j_eq : S.J+2*S.r = S.H := by have := S.room; unfold J; omega
theorem j_div : 2*S.r ∣ S.J := Nat.dvd_sub S.div (Nat.dvd_refl _)
theorem j_pos : S.B < S.J := by have := S.br; have := S.room; unfold J; omega

variable (x : List Bool)

theorem patch_start {i} (hi : i < S.r) : S.patch x (S.J+i) = pas (S.start x) i := by
  have := S.j_eq
  simp [patch,Nat.not_le.mpr (show S.J+i < S.H by omega),hi]

theorem patch_flip {i} (hi : i < S.r) :
    S.patch x (S.J+S.r+i) = !S.patch x (S.J+i) := by
  have := S.j_eq
  rw [S.patch_start x hi,patch]
  simp only [Nat.add_assoc,Nat.add_sub_cancel_left]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem patch_clean {i} (hi : i < S.B) : S.patch x (S.J+i) = false := by
  rw [S.patch_start x (Nat.lt_trans hi S.br)]
  have := pas_const (a:=S.start x) (c:=false) (n:=i) (fun j hj =>
    by simp [start, show j < S.B by omega])
  simpa using this

theorem patch_pre {i} (hi : i < S.J) : pas (S.patch x) i = false := by
  have := pas_const (a:=S.patch x) (c:=false) (n:=i) (fun j hj =>
    by simp [patch,show j < S.J by omega])
  simpa using this

theorem patch_body {i} (hi : i < 2*S.r) :
    pas (S.patch x) (S.J+i) = pas (fun k => S.patch x (S.J+k)) i := by
  obtain ⟨b,hb⟩ := S.j_div
  rw [hb]
  exact pas_translate S.dx b (fun k hk => by simp [patch,show k < S.J by omega]) hi

theorem patch_field {i} (hi : i < S.r) :
    pas (S.patch x) (S.J+i) = S.start x i := by
  rw [S.patch_body x (by omega)]
  refine Eq.trans (pas_eq (b:=pas (S.start x)) ?_) (invert _ _)
  intro k hk
  exact S.patch_start x (by omega)

theorem patch_after {i} (hi : i < S.r) :
    pas (S.patch x) (S.J+S.r+i) = decide (i=0) := by
  rw [Nat.add_assoc, S.patch_body x (by omega), pas_add _ S.rp]
  have hh : ∀ k, k ≤ i → (S.patch x (S.J+k) ^^ S.patch x (S.J+(S.r+k))) = true := by
    intro k hk
    rw [← Nat.add_assoc,S.patch_flip x (by omega)]
    simp
  simpa using pas_const hh

theorem patch_again (i) :
    pas (S.patch x) (S.H+i) = pas (S.patch x) i := by
  rw [pas_add _ S.hp]
  apply pas_eq
  intro k _
  have hk : S.patch x (S.H+k) = false := by simp [patch]
  simp [hk]

def banner : Bits := fun i => !pas (S.patch x) i

def gap (a : Nat) := false :: List.replicate (a-1) true

theorem banner_left :
    slice (S.banner x) 0 S.B = List.replicate S.B true := by
  apply slice_rep
  intro i hi
  have := S.j_pos
  simp [banner,S.patch_pre x (i:=i) (by omega)]

theorem banner_half (hx : x.length = S.r-S.B) :
    slice (S.banner x) S.B (S.H-S.B) =
      List.replicate S.J true ++ x ++ gap S.r := by
  have := S.br
  have := S.j_eq
  have := S.small
  have := S.j_pos
  rw [show S.H-S.B = S.J+(S.r-S.B)+S.r by omega, slice_cat,slice_cat]
  congr 1
  · congr 1
    · apply slice_rep
      intro i hi
      unfold banner
      by_cases h : S.B+i < S.J
      · rw [S.patch_pre x h];rfl
      rw [show S.B+i=S.J+(S.B+i-S.J) by omega,S.patch_field x (by omega)]
      simp [start,show S.B+i-S.J<S.B by omega]
    · apply slice_bits hx
      intro i hi
      unfold banner
      rw [show S.B+S.J+i = S.J+(S.B+i) by omega, S.patch_field x (by omega)]
      simp [start, show ¬ S.B+i<S.B by omega]
  · rw [show S.B+(S.J+(S.r-S.B)) = S.J+S.r by omega]
    conv => lhs; arg 3; rw [show S.r = 1 + (S.r-1) by omega]
    rw [slice_cat]
    have h : S.banner x (S.J+S.r) = false := by
      rw [banner, ←Nat.add_zero (S.J+S.r), S.patch_after x (by omega)]
      rfl
    change S.banner x (S.J+S.r) :: _ = _
    rw [h,gap]
    congr 1
    apply slice_rep
    intro i hi
    rw [banner,Nat.add_assoc _ 1 i,S.patch_after x (by omega)]
    simp

theorem banner_all (hx : x.length = S.r-S.B) :
    slice (S.banner x) S.B (S.m-S.B) =
      List.replicate S.J true ++ x ++ gap S.gap1 ++ x ++ gap S.r := by
  have := S.br
  have := S.j_eq
  have := S.small
  have := S.j_pos
  rw [show S.m-S.B=S.H-S.B+S.H by unfold m; omega,slice_cat,S.banner_half x hx,
    show S.B+(S.H-S.B)=S.H by omega]
  have same : slice (S.banner x) S.H S.H = slice (S.banner x) 0 S.H := by
    apply slice_eq;intro i _
    simp [banner,S.patch_again]
  have second : slice (S.banner x) 0 S.H =
      List.replicate S.B true ++ (List.replicate S.J true ++ x ++ gap S.r) := by
    rw [← S.banner_left x,← S.banner_half x hx]
    have cat := slice_cat (S.banner x) 0 S.B (S.H-S.B)
    rw [Nat.zero_add, show S.B+(S.H-S.B)=S.H by omega] at cat
    exact cat
  have glue (n m : Nat) : List.replicate n true ++ List.replicate m true =
      List.replicate (n+m) true := by
    induction n with
    | zero => simp
    | succ n ih => simp [Nat.succ_add,List.replicate_succ,ih]
  rw [same,second]
  have gap_glue : gap S.r ++ List.replicate S.B true ++ List.replicate S.J true =
      gap S.gap1 := by
    simp only [gap,List.cons_append,glue,show S.r-1+S.B+S.J=S.gap1-1 by unfold gap1; omega]
  rw [← gap_glue]; simp only [List.append_assoc]

end Shape
end Tag7
