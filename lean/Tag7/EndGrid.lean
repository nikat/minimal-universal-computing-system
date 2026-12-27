module
public import Tag7.Helper

@[expose] public section
namespace Tag7.Grid
open Slot

def final (N : Nat) : Chart := fun z =>
  if z=0 then terminalG else fun i =>
    (List.range N).any fun j => decide (z= -U j) && !term j i

theorem final_at (N : Nat) : final N 0 = terminalG := by simp [final]

theorem final_pick {j N : Nat} (h : j<N) :
    final N (-U j) = complement (term j) := by
  funext i
  have := pos j
  rw [final,ite_eq_right (by omega),complement,Bool.eq_iff_iff]
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨k,_,he,hk⟩
    rcases Nat.lt_trichotomy k j with lt|eq|lt
    · have := sep lt;have := pos k;omega
    · rw [←eq]; exact hk
    · have := sep lt;omega
  exact fun ht => ⟨j,h,rfl,ht⟩

theorem final_none (N j : Nat) {v : Int} (h : v= -2*U j ∨ v= -3*U j) :
    final N v=constant false := by
  funext i
  have := pos j
  rw [final,ite_eq_right (by omega),constant,Bool.eq_false_iff,ne_eq,List.any_eq_true]
  rintro ⟨k,_,he⟩
  have e := of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
  rcases Nat.lt_trichotomy k j with lt|eq|lt
  · have := sep lt;omega
  · rw [eq] at e;omega
  · have := sep lt;omega

theorem final_reserved {N} (h : 0<N) :
    final N (-1) = terminalA ∧ final N (-2)=constant false ∧ final N (-3)=constant false := by
  exact ⟨(final_pick (j:=0) h).trans terminal_near,
    final_none N 0 (.inl rfl),final_none N 0 (.inr rfl)⟩

theorem final_request {j N} (h : j<N) : sum3 (final N) 0 j=term j := by
  funext i
  rw [sum3,Int.zero_sub,final_pick h,
    final_none N j (v:=0-2*U j) (.inl (by omega)),
    final_none N j (v:=0-3*U j) (.inr (by omega))]
  simp [constant,complement]

end Tag7.Grid
