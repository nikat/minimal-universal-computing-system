module
public import Tag7.Lattice

@[expose] public section
namespace Tag7.Grid
open Slot
variable (N : Nat) (g : Gate)

theorem at_first : build N g 0 = g.centre false := by
  have := pos g.row
  rw [build,ite_eq_right (by unfold MainZone;omega),nearby];simp

theorem at_last : build N g (4*U g.row) = g.centre true := by
  have := pos g.row
  rw [build,ite_eq_right (by unfold MainZone;omega),nearby];simp [show 4*U g.row≠0 by omega]

theorem at_echo : build N g (U g.row) = constant false := by
  by_cases h : g.row=0
  · rw [build,ite_eq_right (by rw [h];decide),nearby]
    simp [h,show U 0=1 by rfl]
  have := minimum (Nat.pos_of_ne_zero h)
  rw [build,ite_eq_left (by unfold MainZone;omega)]
  exact main_empty ..

theorem helper_first : sum3 (build N g) 0 0 = g.request 0 false := by
  funext i
  have := pos g.row
  simp only [sum3,show U 0=1 by rfl]
  by_cases h : g.row=0
  · simp [build,h,MainZone,nearby,show U 0=1 by rfl,constant,complement]
  have := minimum (Nat.pos_of_ne_zero h)
  simp (disch:=omega) only [build,MainZone,nearby,ite_eq_right,ite_eq_left]
  simp [constant,Bool.xor_comm]

theorem helper_last : sum3 (build N g) (4*U g.row) 0 = g.request 0 true := by
  funext i
  simp only [sum3,show U 0=1 by rfl]
  by_cases h : g.row=0
  · simp [build,h,MainZone,nearby,show U 0=1 by rfl,constant,complement]
  have := minimum (Nat.pos_of_ne_zero h)
  simp (disch:=omega) only [build,MainZone,nearby,ite_eq_right]
  simp [constant,complement,Bool.xor_comm]

theorem helper_1 (hr : 0<g.row) :
    sum3 (build N g) 1 0 = constant true := by
  funext i
  have := minimum hr
  simp only [sum3,show U 0=1 by rfl]
  simp (disch:=omega) only [build,MainZone,nearby,ite_eq_right,ite_eq_left]
  simp [constant]

theorem helper_2 (hr : 0<g.row) :
    sum3 (build N g) 2 0 = constant false := by
  funext i
  have := minimum hr
  simp only [sum3,show U 0=1 by rfl]
  simp (disch:=omega) only [build,MainZone,nearby,ite_eq_right,ite_eq_left]
  simp [constant,Bool.xor_comm]

theorem helper_3 (hr : 0<g.row) :
    sum3 (build N g) 3 0 = g.echo 0 false := by
  funext i
  have := minimum hr
  simp only [sum3,show U 0=1 by rfl]
  simp (disch:=omega) only [build,MainZone,nearby,ite_eq_right,ite_eq_left]
  simp [constant,Bool.xor_comm]


theorem echoes (hr : 0<g.row) :
    sum3 (build N g) (U g.row+1) 0 = constant true ∧
    sum3 (build N g) (U g.row+2) 0 = constant false ∧
    sum3 (build N g) (U g.row+3) 0 = g.echo 0 true := by
  have := minimum hr
  refine ⟨?_,?_,?_⟩
  all_goals
    funext i
    simp only [sum3,show U 0=1 by rfl]
    simp only [show U g.row+1-1=U g.row by omega,show U g.row+2-2*1=U g.row by omega,
      show U g.row+3-3*1=U g.row by omega,at_echo]
    simp (disch:=omega) only [build,MainZone,nearby,ite_eq_right,ite_eq_left]
    simp [constant]

theorem first_request (hj : j<N) : sum3 (build N g) 0 j = g.request j false := by
  cases j with
  | zero => exact helper_first ..
  | succ j =>
    rw [request_main (by omega) hj (Or.inl rfl),wanted,ite_eq_left rfl]

theorem last_request (hj : j<N) : sum3 (build N g) (4*U g.row) j = g.request j true := by
  have := pos g.row
  cases j with
  | zero => exact helper_last ..
  | succ j =>
    rw [request_main (by omega) hj (.inr (.inl rfl)),wanted,ite_eq_right (by omega),
      ite_eq_left rfl]

theorem extra_request (hj : 0<j) (hj' : j<N) (hr : g.row=0) :
    sum3 (build N g) (U g.row) j = g.echo j true := by
  have := pos g.row
  rw [request_main hj hj' (.inr (.inr ⟨hr,by rw [hr];rfl⟩)),wanted,ite_eq_right (by omega),
    ite_eq_right (by omega)]

end Tag7.Grid
