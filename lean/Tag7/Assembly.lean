module
public import Tag7.Scale
public import Tag7.Residue

@[expose] public section
namespace Tag7
open Meter

theorem segment_cat (a f : Bits) (hb : 3072 ≤ b) (hc : b ≤ c) :
    segment a f c = segment a f b ++ slice (rightBit a f) b (c-b) := by
  rw [segment,segment,show c-3072=(b-3072)+(c-b) by omega,slice_cat,
    show 3072+(b-3072)=b by omega,List.append_assoc]

private theorem cat {a b c d : List Bool} (ha : a = b) (hb : c = d) :
    a ++ c = b ++ d := by rw [ha,hb]

theorem same_segment {a b f : Bits} {n : Nat} (hn : 4096 ≤ n)
    (eq : ∀ i, i<n → a i=b i) : segment a f n = segment b f n := by
  unfold segment
  apply cat
  · unfold collapsed shortened
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have he : pas (fun j => a (j+1)) (i+1) = pas (fun j => b (j+1)) (i+1) := by
      exact pas_eq (fun j hj => eq _ (by omega))
    rw [firstCount,he];rfl
  · apply slice_eq
    intro i hi
    rw [rightBit,rightBit,pas_eq (a:=a) (b:=b) (n:=3072+i) (fun j hj => eq _ (by omega))]

theorem monotone_read (h : Valid v) (w : List Bool) : v ≤ read v w := by
  induction w generalizing v with
  | nil => exact Nat.le_refl _
  | cons q w ih =>
    apply Nat.le_trans _ (ih (valid_next h q))
    cases q
    · change v ≤ bump v
      unfold Valid at h
      by_cases hv : v ≤ 2
      · have := next_big _ h.1 h.2 false
        exact Nat.le_trans (show v ≤ 4 by omega) this
      have := low_pos (v:=v-3) (by omega)
      rw [bump,ite_eq_right (by omega),ite_eq_right (by omega)]
      omega
    · exact Nat.le_add_right _ _

theorem value_prefix {u v : List Bool} (pre : u <+: v) (p : Bool) : value p u ≤ value p v := by
  obtain ⟨w,rfl⟩ := pre
  unfold value
  rw [read_cat]
  exact monotone_read (valid_read (by unfold Valid;cases p <;> decide) _) _

namespace Shape
variable (S : Shape)

def L := S.m+510

theorem too_big : 4096 ≤ S.m := by
  have := S.small;have := S.br;have := S.room
  unfold m;omega

theorem largeB : S.B ≤ S.m := by have := S.br;have := S.room;unfold m;omega

theorem aligned : S.m%4096=0 := by
  obtain ⟨k,hk⟩ := S.mp
  have h : 12 ≤ k := by
    by_cases hk' : k < 12
    · have := Nat.pow_le_pow_right (n:=2) (j:=11) (i:=k) (by decide) (by omega)
      have := S.too_big;omega
    omega
  rw [hk, show k=k-12+12 by omega,Nat.pow_add,show 2^12=4096 by rfl,Nat.mul_mod_left]

def left (S : Shape) (a : Bits) (x : List Bool) : Bits :=
  fun i => a (i%S.B) ^^ S.patch x i

theorem left_fixed (a : Bits) (x : List Bool) {i : Nat} (hi : i < S.B) :
    S.left a x i = a i := by
  have := S.j_pos
  simp [left,Nat.mod_eq_of_lt hi,patch,show i<S.J by omega]

theorem middle {a p f : Bits} {x : List Bool} (h : ∀ i, i<S.m → p i=S.left a x i)
    (off : ∀ i, S.B ≤ 4*i → f i = false) :
    slice (rightBit p f) S.B (S.m-S.B) = slice (S.banner x) S.B (S.m-S.B) := by
  apply slice_eq
  intro i hi
  have zero : pas (fun j => a (j%S.B)) (S.B+i)=false := by
    apply pas_repeat S.bp (by omega)
    intro j _
    rw [Nat.add_mod_left]
  have := S.b8
  rw [rightBit,pas_eq (b:=S.left a x) (fun j hj => h j (by omega))]
  unfold left
  rw [pas_xor,
    zero,off _ (by omega)]
  simp [banner]

theorem high {p f : Bits} (u : Bool)
    (xor : ∀ i, i<512 → (p i ^^ p (S.m+i)) = sig u i)
    (off : ∀ i, S.B ≤ 4*i → f i = false) :
    slice (rightBit p f) S.m 511 = ending u := by
  apply slice_eq
  intro i hi
  have := S.aligned
  have := S.largeB
  rw [rightBit, pas_add _ S.mp, pas_eq (b:=sig u) (fun j hj => xor _ (by omega)),off _ (by omega)]
  simp

end Shape
end Tag7
