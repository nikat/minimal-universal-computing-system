module
public import Tag7.Rows
public import Tag9.Report

@[expose] public section
namespace Tag7
open Seven Seven.Letter

def answer (H : Nat) := Tag9.valuation (H+2) (H+2)

theorem answer_packed {H r m : Nat} (packed : H+2 = 2^r*(2*m+1)) :
    answer H = r := by
  have bound : r < 2^r * (2*m+1) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=r))
    (Nat.le_mul_of_pos_right _ (by omega))
  rw [answer,packed]
  exact Tag9.valuation_spec _ _ _ bound

def display (H : Nat) : Levels := fun j => if j=1 then 5+4*H else 1

theorem display_ok (H : Nat) {n : Nat} (hn : 2 ≤ n) :
    readValue (5*2^(5+4*H)) (counts (display H) 2 n) = some (answer H) := by
  have hl : (counts (display H) 2 n).length = n := by simp [counts]
  have ha : (counts (display H) 2 n).all (· == 10) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have := List.mem_range'.mp hj
    simp [display,show j≠1 by omega]
  simp [readValue,answer,hl,hn,ha,Nat.log2_two_pow,show 5+4*H-5=4*H by omega]

def Protected (x : Levels) := 2 ≤ x 2 ∨ 2 ≤ x 3

theorem protected_value (x : Levels) (h : Protected x) (n : Nat) (hn : 2≤n) :
    readValue (5*2^(x 1)) (counts x 2 n) = none := by
  have he : (counts x 2 n).all (· == 10) ≠ true := by
    intro eq
    have all (j : Nat) (hj : 2 ≤ j) (hj' : j ≤ 3) : ¬ 2 ≤ x j := by
      intro low
      have mem : 5*2^(x j) ∈ counts x 2 n :=
        List.mem_map.mpr ⟨j,(by simp;omega),rfl⟩
      have h1 := List.all_eq_true.mp eq _ mem
      have h2 := Nat.pow_le_pow_right (n:=2) (by decide) low
      simp only [beq_iff_eq] at h1;omega
    exact h.elim (all 2 (by decide) (by decide)) (all 3 (by decide) (by decide))
  simp [readValue,he]

namespace Device
variable (B : Device)

theorem main_scan (l prev u x) :
    scan 0 (cut u (B.formatRows l false prev x)) = 5*2^(x 1)::counts x 2 (B.N-2) := by
  have := B.size
  rw [B.scan_even,show B.N-1=B.N-2+1 by omega]
  rfl

theorem quiet_even (l prev u x) (ok : Protected x) :
    quietWord (cut u (B.formatRows l false prev x)) := by
  unfold quietWord decode
  have := B.size
  simp only [B.main_scan,protected_value x ok (B.N-2) (by omega),ite_self]

theorem visible (l : Padding) (H : Nat) :
    decode (cut true (B.formatRows l false true (display H))) = some (answer H) := by
  have clean : Clean (B.formatRows l false true (display H)) :=
    rack_clean _ _ _ _ _ _ (fun j _ _ => (rows_bare _ _ _ _).2)
  have good : Clean (cut true (B.formatRows l false true (display H))) :=
    ⟨fun h => clean.1 (cut_mem h),fun h => clean.2 (cut_mem h)⟩
  have eq : (cut true (B.formatRows l false true (display H))).take marker.length = marker := by
    obtain ⟨w,hw⟩ := B.begins l false true (display H)
    rw [hw];rfl
  rw [decode,ite_eq_left ⟨eq,good.clear⟩,B.main_scan]
  have := B.size
  exact display_ok H (by omega)
end Device
end Tag7
