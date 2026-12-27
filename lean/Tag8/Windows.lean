module

public import Tag8.Slot
public import Tag8.Gate

@[expose] public section

namespace Tag8
open Tag9 (File Gate)

variable {α : Type}

def Clock.Motion.boundary {B : Clock α} (M : B.Motion) (s K : Nat) (x : File (Copy α)) :=
  M.word (Tag8.origin s) false K x

theorem no_events {B : Clock α} {M : B.Motion} {s : Nat} (j : Copy α)
    (off : ∀ c, c < 256 → M.change (origin s+c) = fun _ => false)
    (n : Nat) (hn : n ≤ 256) :
    samples M.change (origin s) n = (zeros n).map (toggle (B.gap j)) := by
  apply samples_eq (by simp [zeros])
  intro c hc
  rw [off c (by omega),List.getElem?_map,List.getElem?_eq_getElem (by simp [zeros,hc])]
  simp [zeros,show (toggle (B.gap j) false) = (fun _ => false) by funext i;simp [toggle]]

namespace Program
variable [DecidableEq α] (P : Program α)

theorem next_slot (s) : origin (s+1) = origin s + 256 := by unfold origin;omega

set_option maxRecDepth 4096

theorem idle_slot {s} (hs : s < P.slots) (ha : P.active s = none)
    (M : P.clock.Motion) (off : ∀ c, c < 256 → M.change (origin s+c) = fun _ => false)
    {K : Nat} {x : File (Copy α)} (hk : 5 ≤ K) (hx : ∀ i, 6 ≤ x i) :
    Goes (M.boundary s K x) (M.boundary (s+1) K x) := by
  have ctrl := P.controls hs
  rw [row,ha] at ctrl
  let j := (P.bank.out,false)
  have pre : P.clock.pre (origin s) = false := P.pre_slot s
  unfold Clock.Motion.boundary
  rw [next_slot]
  apply M.along j _ _ _ _ _ _ _ (by decide) (no_events j off 256 (by decide))
  · rw [pre,ctrl]
    exact idle_front rfl rfl (field_net ..) (by cases P.field s 14 <;> rfl) (by rfl) K hk
  · intro i
    rw [ctrl,P.signs hs]
    exact idle_data _ rfl rfl rfl (field_net ..) (by cases P.field s 14 <;> rfl)
      (field_net ..) _ (hx i)

theorem gate_slot {s r} (ha : P.active s = some r) {g : Gate α} {prep : Bool}
    (tag : P.kind s = .gate g prep) {x : File α} (ok : P.bank.Allowed g x)
    (M : P.clock.Motion)
    (mark : samples M.change (origin s) 256 =
      (hits (Bank.fired g x)).map (toggle (P.gap (g.test,r)))) :
    Goes (M.boundary s (Bank.startK prep r (Bank.fired g x)) (P.bank.before g x r))
      (M.boundary (s+1) (Bank.endK prep r (Bank.fired g x)) (P.bank.after g x r)) := by
  obtain ⟨ctrl,sign⟩ := P.active_rows ha
  rw [tag] at ctrl sign
  have pre : P.clock.pre (origin s) = false := P.pre_slot s
  unfold Clock.Motion.boundary
  rw [next_slot]
  apply M.along (g.test,r) _ _ _ _ _ _ _ (by decide) mark
  · rw [pre,ctrl]
    exact P.bank.front _ _ _ _
  · intro i
    rw [ctrl,sign]
    exact P.bank.data ok _ _ _

theorem close_live {s} (ha : P.active s = some false) (tag : P.kind s = .close)
    {x : File α} (go : x P.bank.flag ≠ 0) :
    Goes (P.clock.idle.boundary s 13 (P.bank.normal x))
      (P.clock.idle.boundary (s+1) 13 (P.bank.normal x)) := by
  obtain ⟨ctrl,sign⟩ := P.active_rows ha
  rw [tag] at ctrl sign
  have pre : P.clock.pre (origin s) = false := P.pre_slot s
  unfold Clock.Motion.boundary
  rw [next_slot]
  let j := (P.bank.out,false)
  apply P.clock.idle.along j _ 256 (zeros 256) _ _ _ _ (by decide)
    (no_events j (fun _ _ => rfl) _ (by decide))
  · rw [pre,ctrl]
    exact pass_front
  · intro i
    rw [ctrl,sign]; exact P.bank.pass x go _ _

theorem close_stop {s} (ha : P.active s = some false) (tag : P.kind s = .close)
    {H r m : Nat} (packed : H+2 = 2^r*(2*m+1)) :
    Reports (P.clock.idle.boundary s 5 (P.bank.stopFile H)) r := by
  obtain ⟨ctrl,sign⟩ := P.active_rows ha
  rw [tag] at ctrl sign
  have pre : P.clock.pre (origin s) = false := P.pre_slot s
  let j := (P.bank.out,false)
  have run := P.clock.idle.along j (origin s) reportAt (zeros reportAt) 5 2
    (P.bank.stopFile H) (P.bank.target H) (by decide) (no_events j (fun _ _ => rfl) _ (by decide))
    (by rw [pre,← samples_take _ _ (show reportAt ≤ 256 by decide),ctrl];exact approach_front)
    (fun i => by
      rw [← samples_take P.clock.control _ (show reportAt ≤ 256 by decide),ctrl,
        ← samples_take (P.clock.sign i) _ (show reportAt ≤ 256 by decide),sign]
      exact P.bank.approach_run H i _)
  exact ((P.last_pair ha tag).reports rfl packed).pre run.walk

end Program
end Tag8
