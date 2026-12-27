module
public import Tag7.Credit

@[expose] public section
namespace Tag7.Gate
open Slot Grid
variable (g : Gate)

theorem handoff (j fire) : g.credit j fire 1=g.increment j false fire := by
  have := Grid.pos g.row
  have t : echoSum fire (message (g.write j) true) (1-U g.row) = 0 := by
    rw [echoSum,ite_eq_left (by omega)]
  have s : echoSum fire (message (g.write j) false) 1 = 0 := rfl
  rw [credit,ite_eq_left (by omega),localGain,t,s,increment,drift]
  by_cases h : g.row=0
  · simp [h,phase,show (U 0)=1 by rfl,flipCost]
    split <;> simp_all
    simp [show 0<j by omega]
  have he : phase g.row=true := decide_eq_true (Nat.pos_of_ne_zero h)
  simp [he,h,flipCost]

theorem global_price {N : Nat} {z : Int} (ne : z≠0) (fire : Bool) :
    (if 0<z+1 ∧ z+1≤U g.row then flipCost fire true else 0) =
    (if 0<z ∧ z≤U g.row then flipCost fire true else 0) +
      flipCost (fire && during g.row z) (build N g z (dot (phase g.row))) := by
  have := Grid.pos g.row
  by_cases h : z=U g.row
  · subst z
    rw [at_echo,ite_eq_right (by omega),ite_eq_left (by omega)]
    cases fire <;> simp [constant,during,flipCost,gain]
  rw [show during g.row z=false by simp [during,ne,h],Bool.and_false]
  rw [show flipCost false (build N g z (dot (phase g.row)))=0 by rfl,Int.add_zero]
  split <;> split <;> omega

theorem helper_price {N : Nat} {z : Int} (hr : 0<g.row) (fire : Bool) :
    let v := sum3 (build N g) z 0 (dot (phase g.row))
    flipCost (fire && (responses z || responses (z-U g.row))) v =
      echoStep fire (message (g.write 0) false) z +
      echoStep fire (message (g.write 0) true) (z-U g.row) := by
  intro v
  have := Grid.minimum hr
  obtain ⟨p1,p2,p3⟩ := echoes N g hr
  unfold v
  by_cases h : z=1 ∨ z=2 ∨ z=3
  · have off : echoStep fire (message (g.write 0) true) (z-U g.row) = 0 := by
      unfold echoStep;split <;> first | omega | (split <;> first | omega | split <;> omega)
    rw [off,Int.add_zero,show responses z=true from decide_eq_true h,
      Bool.true_or,Bool.and_true]
    rcases h with rfl|rfl|rfl
    · rw [helper_1 _ _ hr];rfl
    · rw [helper_2 _ _ hr];rfl
    · rw [helper_3 _ _ hr];rfl
  have off : echoStep fire (message (g.write 0) false) z=0 := by
    unfold echoStep;split <;> first | omega | (split <;> first | omega | split <;> omega)
  rw [off,Int.zero_add,show responses z=false from decide_eq_false h,Bool.false_or]
  by_cases k : z-U g.row=1 ∨ z-U g.row=2 ∨ z-U g.row=3
  · rw [show responses (z-U g.row)=true from decide_eq_true k,Bool.and_true]
    rcases k with k|k|k
    · rw [k,show z=U g.row+1 by omega,p1];rfl
    · rw [k,show z=U g.row+2 by omega,p2];rfl
    · rw [k,show z=U g.row+3 by omega,p3];rfl
  rw [show responses (z-U g.row)=false from decide_eq_false k,Bool.and_false]
  simp (disch:=omega) only [echoStep,ite_eq_right]
  rfl

theorem local_price {j N : Nat} (hj : j<N) {z : Int} (ne : z≠0) (fire : Bool) :
    g.localGain j fire (z+1)=g.localGain j fire z +
    (if phase j=phase g.row then 0 else
      flipCost (fire && reaction g.row j z) (sum3 (build N g) z j (dot (phase g.row)))) := by
  simp only [localGain,reaction]
  split
  · rfl
  next hs =>
    split
    · next hr =>
      have h : 0<j := by
        by_cases h : j=0
        · exact (hs (by rw [h,hr])).elim
        omega
      have := Grid.pos g.row
      by_cases he : z=U g.row
      · subst z
        rw [extra_request N g h hj hr,ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (by omega),ite_eq_left (by omega),show during g.row (U g.row)=true by
          simp [during],Bool.and_true]
        rfl
      rw [show during g.row z=false from decide_eq_false (by omega),Bool.and_false]
      simp only [flipCost,Bool.false_eq_true,↓reduceIte,Int.add_zero]
      split <;> split <;> first | omega | (split <;> omega)
    · next hr =>
      have he : j=0 := by
        by_cases h : j=0
        · exact h
        exact (hs (by simp [phase,Nat.pos_of_ne_zero hr,Nat.pos_of_ne_zero h])).elim
      subst j
      rw [show z+1-U g.row=z-U g.row+1 by omega,echo_diff,echo_diff,
        g.helper_price (Nat.pos_of_ne_zero hr) fire]
      omega

theorem account {j N : Nat} (hj : j<N) {z : Int} (ne : z≠0) (fire : Bool) :
    g.credit j fire (z+1) = g.credit j fire z +
      price (phase j) (phase g.row) (build N g z (dot (phase g.row)))
        (sum3 (build N g) z j (dot (phase g.row))) (impulse g.row j fire z) := by
  rw [credit,credit,g.global_price (N:=N) ne,g.local_price hj ne]
  simp only [price,impulse]
  omega

end Tag7.Gate
