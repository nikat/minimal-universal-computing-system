module
public import Tag7.Slot

@[expose] public section
namespace Tag7
open Slot

def Matches (a : Bits) := ∀ i, i ≤ 3073 → a i = witness i

theorem match_entries {a : Bits} (h : Matches a) {i : Nat} (hi : i ≤ 3073) :
    pas a i = (Packed.trans witness 12).testBit i := by
  rw [Packed.trans_get _ _ _ (by omega)]
  exact pas_eq (fun j hj => h _ (by omega))

theorem match_next {a : Bits} (h : Matches a) {i : Nat} (hi : i ≤ 3072) :
    pas (fun j => a (j+1)) i =
      (Packed.trans (fun j => witness (j+1)) 12).testBit i := by
  rw [Packed.trans_get _ _ _ (by omega)]
  exact pas_eq (fun j hj => h _ (by omega))

theorem short_eq {a : Bits} (h : Matches a) :
    collapsed a = shortened (Packed.trans (fun j => witness (j+1)) 12).testBit := by
  unfold collapsed shortened
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [firstCount,firstCount,match_next h (by omega)]

theorem matches_pas {a : Bits} (h : Matches a) :
    slice (pas a) 0 3072 = slice (Packed.trans witness 12).testBit 0 3072 := by
  apply slice_eq
  intro i hi
  exact match_entries h (by omega)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem starts {a : Bits} (h : Matches a) :
    pas a 3072 = true ∧ pas (fun j => a (j+1)) 3072 = false := by
  rw [match_entries h (by decide), match_next h (by decide)]
  decide +kernel

theorem short_window {a : Bits} (h : Matches a) :
    (collapsed a).length=2046 ∧ parity (collapsed a)=false ∧
    parity (slice (pas a) 0 3072) = true := by
  rw [short_eq h,matches_pas h]
  decide +kernel

end Tag7
