module
public import Tag7.Rack

@[expose] public section
namespace Tag7
open Seven Seven.Letter

theorem slice_cons (a : Bits) (i n) :
    slice a i (n+1) = a i :: slice a (i+1) n := by
  rw [slice,List.ofFn_succ,slice]
  simp [Nat.add_assoc,Nat.add_comm 1]

theorem live_band (q t : Bits) (p : Bool) (old new : Padding) {i j : Nat} (lo : i<j)
    (flow : ∀ k, i ≤ k → k < j → (q k ^^ odd (old k)) = t (k+1))
    (same : ∀ k, i < k → k < j → t k = q k)
    (out : ∀ k, i ≤ k → k < j → new k = count (q k) (p ^^ odd k)) :
    Triple (q i) (p ^^ odd i) (p ^^ odd i) (band old i j)
      (t j) (p ^^ odd j) (p ^^ odd j) (band new i j) := by
  unfold band
  generalize he : j-i=n
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [strip,strip]
    have h := cell_live (q i) (p ^^ odd i) (old i)
    rw [flow _ (by omega) lo,←out _ (by omega) lo] at h
    have next : (!(p ^^ odd i)) = (p ^^ odd (i+1)) := by simp [odd_next]
    rw [next] at h
    cases n with
    | zero =>
      rw [strip,strip,List.append_nil,List.append_nil,show j=i+1 by omega]
      exact h
    | succ n =>
      rw [same _ (by omega) (by omega)] at h
      exact h.cat (ih (i:=i+1) (by omega) (fun u hu h' => flow _ (by omega) h')
        (fun u hu h' => same _ (by omega) h') (fun u hu h' => out _ (by omega) h') (by omega))

theorem spine_cell (q : Bool) (n : Nat) :
    Spine q (cell n) [q] (q ^^ odd n) := by
  apply Spine.clock
  induction n generalizing q with
  | zero => rw [show (q ^^ odd 0)=q by simp [odd]];exact .nil
  | succ n ih =>
    rw [List.replicate_succ,odd_next,show (q ^^ (!odd n))=(!q ^^ odd n) by simp]
    exact .eraser (ih _)

theorem spine_band (q : Bits) (pad : Padding) {i j : Nat} (lo : i ≤ j)
    (flow : ∀ k, i ≤ k → k < j → (q k ^^ odd (pad k)) = q (k+1)) :
    Spine (q i) (band pad i j) (slice q i (j-i)) (q j) := by
  unfold band
  generalize he : j-i=n
  induction n generalizing i with
  | zero => rw [show j=i by omega];exact .nil
  | succ n ih =>
    have hx := spine_cell (q i) (pad i)
    rw [flow _ (by omega) (by omega)] at hx
    rw [strip,slice_cons]
    exact hx.cat (ih (i:=i+1) (by omega) (fun k hk h' => flow _ (by omega) h') (by omega))

def dusk (d' : Bits) (i n : Nat) :=
  (List.range' i n).flatMap fun k => List.replicate (firstCount d' k) (odd k)

/-- The odd mismatch in front of the helper produces a short,
irregular string of first lanes. -/
theorem sunset (q d' : Bits) (pad : Padding) {i j : Nat} (lo : i ≤ j)
    (flow : ∀ k, i ≤ k → k < j → (q k ^^ odd (pad k)) = q (k+1))
    (eq : ∀ k, i ≤ k → k < j → q k = (d' (k+1) ^^ sign k)) :
    ∃ w, Triple (q i) (odd i) (!odd i) (band pad i j)
            (q j) (odd j) (!odd j) w ∧
        Spine (!odd i) w (dusk d' i (j-i)) (!odd j) := by
  unfold band
  generalize he : j-i=n
  induction n generalizing i with
  | zero =>
    rw [show j=i by omega]
    exact ⟨[],⟨rfl,rfl,rfl,rfl⟩,.nil⟩
  | succ n ih =>
    obtain ⟨w,tr,sp⟩ := ih (i:=i+1) (by omega) (fun k hk h'=>flow _ (by omega) h')
      (fun k hk h'=>eq _ (by omega) h') (by omega)
    have h := cell_dying (q i) (odd i) (pad i)
    have hs : Spine (!odd i) (Spine.fallout (q i) (odd i))
        (List.replicate (firstCount d' i) (odd i)) (odd i) := by
      have cnt : firstCount d' i = count (q i) (odd i) := by rw [eq i (by omega) (by omega)];rfl
      rw [cnt]
      cases q i <;> cases odd i <;>
        first | exact .eraser .nil | exact .eraser (.clock .nil) |
          exact .eraser (.clock (.clock .nil))
    rw [flow _ (by omega) (by omega)] at h
    rw [odd_next,Bool.not_not] at tr sp
    rw [strip]
    exact ⟨_,h.cat tr,hs.cat sp⟩
end Tag7
