module

public import Tag10.Round

@[expose] public section

namespace Tag10
open Ten
set_option linter.unusedSectionVars false

theorem diff_period {m : Mask} {L : Int} (h : ∀ t, m (t+L) = m t) (n : Nat) (t : Int) :
    differences n m (t+L) = differences n m t := by
  induction n generalizing m with
  | zero => exact h t
  | succ n ih =>
    apply ih (m:=delta m)
    intro s
    simp [delta,h,show s+L-1=s-1+L by omega]

theorem Chain.wrap {m : Mask} {L t : Int} {i j w} (c : Chain m t i j w)
    (h : ∀ t, m (t+L) = m t) (eq : t=L) : Chain m 0 i j w := by
  subst t
  induction c with
  | nil => exact .nil _
  | @cons i j w hp pad _ ih =>
    refine .cons hp ?_ ih
    have hk (i : Nat) : mask m L i = mask m 0 i := by simpa [mask] using diff_period h (i+1) 0
    simpa [padding,hk] using pad

namespace Plan
variable {α : Type} [DecidableEq α] (P : Plan α)

theorem wrap {w x} (h : P.Here (P.time P.rounds) false x w) :
    P.Here 0 false x w := by
  have eq : P.time P.rounds = (P.len:Int) := by
    rw [time,length_eq,Int.natCast_mul,Int.mul_comm]; rfl
  rw [eq] at h
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨v,?_,by rw [show (P.len:Int)-1=0-1+↑P.len by omega,P.period]⟩
  generalize P.keys.items = l at *
  generalize (0:Nat) = i at hv ⊢
  induction hv with
  | last lt c => exact .last lt (c.wrap P.period rfl)
  | next lt c _ ih => exact .next lt (c.wrap P.period rfl) ih

theorem at_zero : P.loc 0 = 0 := by simp [loc]
theorem at_one : P.loc 1 = 1 := Int.emod_eq_of_lt (by decide) (by have := P.width_pos;omega)
theorem at_mark : P.loc 1 = P.D P.mark := by rw [at_one,first];rfl
theorem mark_cmd : P.cmd 1 = .down := by
  have h : P.row 1 = 0 := by
    simp [row,Int.ediv_eq_zero_of_lt (by decide : (0:Int)≤1) (show (1:Int)<P.width by have := P.width_pos;omega)]
  simp [P.cmd_window P.at_mark,chan,h]
theorem zero_cmd : P.cmd 0 = .down := by simp [cmd,P.at_zero]

theorem drop : P.stream (-1) = true := by
  have h : P.loc (-1) ≠ 0 := by
    intro hz
    have := P.width_pos
    have := P.loc_small (by omega) (by omega) hz; contradiction
  have a := P.sample (-1) 7 (by decide)
  rw [show (8:Int)*(-1)+↑(7:Nat) = -1 by decide] at a
  rw [a]; simp only [tail,h,show (-1:Int)+1=0 by decide,P.at_zero]
  cases P.cmd (-1) <;> rfl

theorem fire_bits : P.stream 8=true ∧ P.stream 0=true ∧ P.stream 9=false ∧ P.stream 2=false := by
  have a := P.samples 1
  have b := P.samples 0
  rw [P.mark_cmd] at a
  rw [P.zero_cmd] at b
  simp [slice,pulse] at a b
  exact ⟨a.1.1,b.1.1,a.1.2.1,b.1.2.2.1⟩

theorem destroy_up (off : ∀ g, P.action 1=some g → g.test ≠ P.mark)
    (j : α) (ne : j ≠ P.mark) : sign P.board 8 true j = false := by
  have he : P.cmd (1-P.D j) = .stay := by
    rw [show P.cmd (1-P.D j) = _ from P.prescribed P.at_mark (some j) (fun h => ne (P.Dinj h).symm)]
    cases h : P.action 1 with
    | none => simp [chan,h]
    | some g => simp [chan,h,off g h]
  have hq := (P.samples (1-P.D j)).1
  rw [he,show 8*((1:Int)-↑(P.D j))=8-8*↑(P.D j) by omega] at hq
  have eq := (List.cons.inj hq).1
  rw [show true = (P.stream 8 ^^ false) by simp [P.fire_bits.1],P.sign_eq,eq]
  rfl

theorem end_run {w x} (h : P.Here 0 false (normal x) w) (zero : x P.mark=0)
    (off : ∀ g, P.action 1=some g → g.test ≠ P.mark) : Reports w (x P.out) := by
  have a := P.idle 0 x (by intro i; rw [at_zero]; have := P.Dpos i; omega)
  have lev : P.levels 0 x = normal x := by simpa using P.base 0 x
  unfold SlotRun at a
  rw [lev,Int.mul_zero,Int.zero_add,Int.mul_one] at a
  obtain ⟨u,⟨v,hv,hcut⟩,m⟩ := a w h
  rw [P.order] at hv
  have nd := P.keys.unique
  rw [P.order,List.nodup_cons] at nd
  have skip (i) (hi : i ∈ P.out::P.rest) : i ≠ P.mark := fun e => nd.1 (e ▸ hi)
  have h0 : P.levels 1 x P.mark = 0 := by simp [levels,height,zero,atSlot,P.at_mark]
  have h1 : P.levels 1 x P.out = 4*x P.out+2 := by
    have ne : P.loc 1 ≠ P.D P.out := fun e => skip P.out (by simp) (P.Dinj (by have := P.at_mark;omega))
    simp [levels,height,atSlot,ne]
  obtain ⟨g8,g0,g9,g2⟩ := P.fire_bits
  have g7 : lane P.stream 8 true 7 = true := by
    change (true ^^ differences (2^3) P.stream 8) = true
    rw [Tag10.differences_pow]
    change (true ^^ (P.stream 8 ^^ P.stream 0)) = true
    rw [g8,g0];rfl
  have sync : lane P.stream (8+1) true 0 = false := by
    change (true ^^ (P.stream 9 ^^ P.stream 8)) = false
    rw [g9,g8];rfl
  have eq : lane P.stream (8+1+1) false 0 = lane P.stream (8+1+1) false 7 := by
    suffices ∀ m : Mask, m 9 = false → m 2 = false →
        lane m (8+1+1) false 0 = lane m (8+1+1) false 7 from this _ g9 g2
    intro m h9 h2
    change (false ^^ (m 10 ^^ m 9)) = (false ^^ differences (2^3) m 10)
    rw [Tag10.differences_pow]
    change _ = (false ^^ (m 10 ^^ m 2))
    rw [h9,h2]
  have long := P.long
  have wide := P.width_pos
  have er := wipe hv P.mark_gap (show P.len%2=0 by rw [length_eq];omega)
    (show 7 < P.len by rw [length_eq];omega) P.last g7
    (fun i hi => P.destroy_up off i (skip i hi)) sync eq h0
  have cut_eq : lane P.board.g 8 true 0 = (P.stream (8-1) ^^ false) := by
    have hr := lane_zero P.stream 8 false
    rw [g8] at hr
    exact hr
  rw [cut_eq] at er
  obtain ⟨v1,step1,q⟩ := er
  rw [hcut] at m
  refine ⟨cut (P.stream (8-1) ^^ false) v,v1,m.walk,?_,step1,q⟩
  rw [readout hv,h0,h1,readValue,Nat.log2_two_pow]
  simp [show 4*x P.out+2+3=4*x P.out+5 by omega]
end Plan
end Tag10
