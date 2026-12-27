module

public import Tag9.Potential

@[expose] public section

namespace Tag9.Program
variable {α : Type} [DecidableEq α] (P : Program α)

theorem decompose (t : Int) : (P.col t : Int) + (t / P.D) * P.D = t := by
  have := P.Dpos
  have h := Int.emod_nonneg t (by omega : (P.D:Int) ≠ 0)
  rw [col,Int.toNat_of_nonneg h,Int.emod_add_ediv_mul]

theorem advance_pos (t : Int) :
    (P.col (t+1) = P.col t+1 ∧ P.slot (t+1) = P.slot t) ∨
    (P.col t+1=P.D ∧ P.col (t+1)=0 ∧ (P.slot (t+1) = 0 ↔ P.slot t+1=P.W)) := by
  have hl := P.col_lt t
  have e := P.decompose t
  have hd := P.Dpos
  have hw := P.Wpos
  by_cases h : P.col t+1 < P.D
  · have eq : t+1 = (↑(P.col t+1 : Nat):Int) + (t/P.D)*P.D := by omega
    rw [eq,P.col_shift,P.col_small h,P.slot_shift,
      Int.ediv_eq_zero_of_lt (by omega : (0:Int) ≤ ↑(P.col t+1:Nat))
        (by omega : (↑(P.col t+1:Nat):Int) < P.D),Int.zero_add]
    exact .inl ⟨rfl,rfl⟩
  · right
    have he : P.col t+1=P.D := by omega
    have eq : t+1 = (0:Int) + (t/P.D+1)*P.D := by rw [Int.add_mul,Int.one_mul];omega
    rw [eq,P.col_shift,P.slot_shift,Int.zero_ediv,Int.zero_add]
    refine ⟨he,by simp [col],?_⟩
    unfold slot
    generalize t / (P.D:Int) = z
    have hz := Int.emod_nonneg z (by omega : (P.W:Int) ≠ 0)
    have lt := Int.emod_lt_of_pos z (by omega : 0 < (P.W:Int))
    rw [Int.add_emod,Int.emod_eq_of_lt (by decide : (0:Int) ≤ 1) (by omega : (1:Int) < P.W)]
    by_cases edge : z % P.W + 1 = (P.W:Int)
    · rw [edge,Int.emod_self]; omega
    · rw [Int.emod_eq_of_lt (by omega : (0:Int) ≤ z % P.W + 1)
        (by omega : z % P.W + 1 < (P.W:Int))]
      omega

def gain (t : Int) := level (P.row (P.slot t)) (P.col t)
def lift (t : Int) := P.altitude (P.slot t) (P.col t)

theorem drift_next (t : Int) :
    P.gain (t+1) = P.gain t + one (P.pairAt t) ∧
    P.lift (t+1) = P.lift t + both (P.pairAt t) := by
  obtain ⟨a,b⟩ := P.local_next (P.slot t) (P.col t) (P.col_lt _)
  unfold gain lift pairAt
  rw [← a,← b]
  rcases P.advance_pos t with ⟨col,slot⟩|⟨edge,zero,wrap⟩
  · rw [col,slot]; exact ⟨rfl,rfl⟩
  · rw [edge,zero,(P.slot_end _).1,(P.slot_end _).2,(P.slot_start _).1,(P.slot_start _).2]
    simp [wrap]

theorem rest_slot {t : Nat} (lo : P.M ≤ t) (hi : t < P.T) (hc : P.col t < P.M) :
    P.slot t ≠ 0 := by
  have hd := P.Dpos
  have hw := P.Wpos
  have bound : (t:Int) < (P.W:Int) * P.D := by
    rw [← Int.natCast_mul];exact Int.ofNat_lt.mpr hi
  have lt := (Int.ediv_lt_iff_lt_mul (by omega : (0:Int) < P.D)).mpr bound
  have non := Int.ediv_nonneg (by omega : (0:Int) ≤ t) (by omega : (0:Int) ≤ P.D)
  have eq := P.decompose t
  rw [slot,Int.emod_eq_of_lt non lt]
  intro e
  have hz : (t:Int) / P.D = 0 := by omega
  rw [hz,Int.zero_mul] at eq; omega

theorem floor_bound {t : Nat} (lo : P.M ≤ t) (hi : t < P.T) (i : α) :
    -1 ≤ P.gain (t-P.distance i) + P.lift t := by
  unfold gain lift altitude
  rw [P.col_back]
  obtain ⟨h1,l1,_⟩ := P.row_info (P.slot (t-P.distance i))
  obtain ⟨h2,l2,_⟩ := P.row_info (P.slot t)
  by_cases hc : P.col t < P.M
  · have ne := P.rest_slot lo hi hc
    have := P.fits
    have a := (h1.bounds (P.col t)).1
    have b := (h2.bounds (P.col t)).2
    rw [boost,ite_eq_right ne,ite_eq_right (by omega)]
    unfold level correction; split <;> omega
  · rw [(level_past h1 (by omega : (P.row (P.slot (t-P.distance i))).length ≤ P.col t)).1,
      (level_past h2 (by omega : (P.row (P.slot t)).length ≤ P.col t)).2]
    unfold boost; repeat' first | omega | split

end Tag9.Program
