module

public import Tag8.Events

@[expose] public section

namespace Tag8

theorem Goes.after {u w v} (h : Goes w v) (p : Walk quietWord u w) : Goes u v := by
  cases p with
  | refl => exact h
  | push ok st tail => exact ⟨ok,_,st,tail.trans h.walk⟩

theorem Goes.thenWalk {u w v} (h : Goes u w) (p : Walk quietWord w v) : Goes u v := by
  obtain ⟨q,r,s,t⟩ := h
  exact ⟨q,r,s,t.trans p⟩

namespace Program
open Tag9 (File Gate)

variable {α : Type} [DecidableEq α] (P : Program α)

theorem inactive_range {k a b : Nat} (lo : k*P.stage ≤ a) (hi : b ≤ (k+1)*P.stage)
    (avoid : ∀ z, a ≤ z → z < b → z ≠ P.first k ∧ z ≠ P.second k) :
    ∀ z, a ≤ z → z < b → P.active z = none := by
  intro z l r
  cases h : P.active z with
  | none => rfl
  | some f =>
    have same : z%P.types = k := by
      obtain ⟨left,right,_⟩ := P.belongs h
      rcases Nat.lt_trichotomy (z%P.types) k with lt|eq|gt
      · have : (z%P.types+1)*P.stage ≤ k*P.stage := Nat.mul_le_mul_right _ lt;omega
      · exact eq
      · have : (k+1)*P.stage ≤ (z%P.types)*P.stage := Nat.mul_le_mul_right _ gt;omega
    obtain ⟨ne,ne'⟩ := avoid z l r
    have m := P.occupied h
    rw [same] at m
    exact (m.2.elim (fun h => ne h.1) (fun h => ne' h.1)).elim

theorem idle_range {a b} (le : a ≤ b) (stop : b ≤ P.slots)
    (inactive : ∀ z, a ≤ z → z < b → P.active z = none)
    (M : P.clock.Motion)
    (off : ∀ z, a ≤ z → z < b → ∀ c, c < 256 → M.change (origin z+c) = fun _ => false)
    {K : Nat} {x : File (Copy α)} (hk : 5 ≤ K) (hx : ∀ i, 6 ≤ x i) :
    Walk quietWord (M.boundary a K x) (M.boundary b K x) := by
  induction le with
  | refl => exact .refl _
  | @step b le ih =>
    have walk := ih (by omega) (fun z l r => inactive z l (by omega))
      (fun z l r => off z l (by omega))
    exact walk.trans (P.idle_slot (by omega : b < P.slots) (inactive b le (by omega))
      M (off b le (by omega)) hk hx).walk

def state (s K : Nat) (x : File (Copy α)) := P.clock.idle.boundary s K x

theorem leading {k} (h : k<P.count) {x : File (Copy α)}
    (K : Nat) (hk : 5 ≤ K) (hx : ∀ i, 6 ≤ x i) :
    Walk quietWord (P.state (k*P.stage) K x) (P.state (P.first k) K x) := by
  have lt := Nat.lt_trans h P.types_gt
  have upper := P.second_lt lt
  have sep := P.first_le k
  have start : k*P.stage ≤ P.first k := Nat.le_add_right ..
  exact P.idle_range start (Nat.le_trans (by omega) (P.stage_end (show k+1 ≤ P.types from lt)))
    (P.inactive_range (k:=k) (Nat.le_refl _) (by omega) (by intros;omega)) _ (by intros;rfl) hk hx

theorem trailing {k} (h : k<P.count) {x : File (Copy α)}
    (K : Nat) (hk : 5 ≤ K) (hx : ∀ i, 6 ≤ x i) :
    Walk quietWord (P.state (P.second k+1) K x) (P.state ((k+1)*P.stage) K x) := by
  have lt := Nat.lt_trans h P.types_gt
  have sep := P.first_le k
  have start : k*P.stage ≤ P.first k := Nat.le_add_right ..
  exact P.idle_range (P.second_lt lt) (P.stage_end (show k+1 ≤ P.types from lt))
    (P.inactive_range (k:=k) (by omega) (Nat.le_refl _) (by intros;omega))
    _ (by intros;rfl) hk hx

theorem gate {k : Nat} (hk : k < P.count) {g : Gate α} {prep : Bool}
    (tag : P.task k = .gate g prep) {x : File α} (ok : P.bank.Allowed g x) :
    Goes (P.state (k*P.stage) 13 (P.bank.normal x))
      (P.state ((k+1)*P.stage) (if prep && Bank.fired g x then 5 else 13) (P.bank.result g x)) := by
  let s := P.first k
  let t := P.second k
  let f := Bank.fired g x
  let M := P.clock.disturbed g.test s f
  have kn := Nat.lt_trans hk P.types_gt
  have sep : P.clock.Separated g.test s t := by
    change origin (P.second k) = origin (P.first k)+3*P.radius g.test
    rw [second,tag,offset];unfold origin radius;omega
  have lt : s<t := by
    have := P.width_pos (P.index (g.test,true))
    unfold t s
    rw [second,tag,offset];omega
  have ftag : P.kind s = .gate g prep := by rw [kind,(P.marker_mod kn).1,tag]
  have stag : P.kind t = .gate g prep := by rw [kind,(P.marker_mod kn).2,tag]
  have a := P.gate_slot (P.active_first hk) ftag ok M (P.clock.change_on sep lt f false)
  have b := P.gate_slot (P.active_second hk lt) stag ok M (P.clock.change_on sep lt f true)
  have outer := P.leading hk 13 (by decide) (P.bank.normal_big x)
  have eq : M.boundary s 13 (P.bank.normal x) = P.state s 13 (P.bank.normal x) :=
    P.clock.before ..
  have safe : 5 ≤ Bank.endK prep false f ∧ 5 ≤ Bank.endK prep true f := by
    cases prep <;> cases f <;> decide
  have middle := P.idle_range lt (Nat.le_trans (Nat.le_of_lt (P.second_lt kn)) (P.stage_end (show k+1 ≤ P.types from kn)))
    (P.inactive_range (k:=k) (by unfold s first;omega) (Nat.le_of_lt (P.second_lt kn))
      (by intros;omega))
    M (fun z hz ht => P.clock.change_off sep f (by omega) (by omega)) safe.1
    (x:=P.bank.half g x) (fun i => (P.bank.heights ok false i).2.1)
  have last := P.trailing hk _ safe.2 (x:=P.bank.result g x)
    (fun i => (P.bank.heights ok true i).2.1)
  have eq1 : Bank.startK prep false f = 13 := by cases prep <;> cases f <;> rfl
  have eq2 : Bank.startK prep true f = Bank.endK prep false f := by cases prep <;> cases f <;> rfl
  have eq3 : Bank.endK prep true f = (if prep && f then 5 else 13) := by
    cases prep <;> cases f <;> rfl
  change Goes (M.boundary s (Bank.startK prep false f) (P.bank.normal x))
    (M.boundary (s+1) (Bank.endK prep false f) (P.bank.half g x)) at a
  change Goes (M.boundary t (Bank.startK prep true f) (P.bank.half g x))
    (M.boundary (t+1) (Bank.endK prep true f) (P.bank.result g x)) at b
  rw [eq1,eq] at a
  rw [eq2] at b
  have e2 : M.boundary (t+1) (Bank.endK prep true f) (P.bank.result g x) =
      P.state (t+1) (Bank.endK prep true f) (P.bank.result g x) := P.clock.after sep _ _ _
  rw [e2] at b
  rw [← show Bank.endK prep true f = (if prep && Bank.fired g x then 5 else 13) from eq3]
  exact (((a.after outer).thenWalk middle).trans b).thenWalk last

end Program
end Tag8
