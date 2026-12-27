module
public import Tag7.Terminal

@[expose] public section
namespace Tag7

namespace Grid

def U (j : Nat) : Int := stride j

theorem pos (r : Nat) : 1 ≤ U r := by unfold U;have := stride_pos r;omega
theorem sep {i j} (h : i<j) : 8*U i ≤ U j := by unfold U;have := stride_sep h;omega
theorem minimum {j} (h : 0<j) : 8 ≤ U j := sep h

def Position (r : Nat) (t : Int) :=
  t=0 ∨ t=4*U r ∨ (r=0 ∧ t=1)

theorem within (h : Position r t) : 0≤t ∧ t≤4*U r := by
  have := pos r;unfold Position at h;omega

def At (r j : Nat) (t z : Int) := 0<j ∧ Position r t ∧
  (z=t-U j ∨ z=t-2*U j ∨ z=t-3*U j)

theorem range (h : At r j t z) : t-3*U j ≤ z ∧ z ≤ t-U j := by
  have := pos j;obtain ⟨_,_,_⟩ := h;omega

theorem high_row (h : At r j t z) (hj : r<j) :
    -3*U j ≤ z ∧ 2*z ≤ -U j := by
  have := within h.2.1; have := sep hj; have := range h;omega

theorem low_row (h : At r j t z) (hj : j≤r) :
    (t=0 ∧ z≤-8) ∨ (t=4*U r ∧ (z=U r ∨ 2*U r≤z) ∧ z≤4*U r-8) := by
  have := minimum h.1
  obtain ⟨h1,p,o⟩ := h
  unfold Position at p
  rcases Nat.eq_or_lt_of_le hj with e|l
  · subst j;omega
  · have := sep l;omega

theorem row_order (a : At r i t z) (b : At r j v z) (lt : i<j) : False := by
  have := sep lt
  have := range a
  have := within a.2.1
  have := pos i
  by_cases big : r<j
  · have := high_row b big;omega
  have := low_row a (by omega)
  have := low_row b (by omega)
  have := range b
  have := pos r
  omega

theorem same (a : At r i t z) (b : At r j v z) : i=j ∧ t=v := by
  rcases Nat.lt_trichotomy i j with lt|eq|lt
  · exact (row_order a b lt).elim
  · subst j;refine ⟨rfl,?_⟩
    by_cases big : r<i
    · have := within a.2.1
      have := within b.2.1
      have := sep big;have := pos r
      obtain ⟨_,_,ha⟩ := a
      obtain ⟨_,_,hb⟩ := b
      omega
    have := low_row a (by omega)
    have := low_row b (by omega)
    have := pos r
    omega
  · exact (row_order b a lt).elim

theorem other_side (h : At r j t z) :
    z≤-4 ∨ (0<r ∧ (z=U r ∨ 2*U r≤z) ∧ z≤4*U r-8) := by
  by_cases big : r<j
  · have := high_row h big;have := minimum h.1;omega
  have := low_row h (by omega);have := h.1;omega

theorem unclaimed (h : 0<j) (p : Position r t) : U r ≠ t-U j := by
  have := minimum h
  have := pos r
  unfold Position at p
  rcases Nat.lt_trichotomy j r with lt|eq|lt
  · have := sep lt;omega
  · subst j;omega
  · have := sep lt;omega

end Grid
end Tag7
