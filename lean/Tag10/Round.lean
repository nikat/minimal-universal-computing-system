import Tag10.Gate
namespace Tag10
open SixSymbol (File Gate Change adjust applyChange)
set_option linter.unusedSectionVars false

theorem unchanged {α} [DecidableEq α] (g : Gate α) (x : File α) (h : ∀ j, g.changes j = .stay) :
    g.valid x ∧ g.update x = x := by
  constructor
  · intro j _ h1; rw [h] at h1; contradiction
  · funext i; simp [Gate.update,h,applyChange]

namespace Plan
variable {α : Type} [DecidableEq α] (P : Plan α)

theorem window (s : Int) (x : File α) (i : α) (sel : P.loc s=P.D i)
    (ok : i=P.mark → 0 < x i)
    (off : ∀ g, P.action s=some g → g.test≠i) :
    P.SlotRun s x x := by
  have he : ∀ j, (P.localGate s i).changes j = .stay := by
    intro j
    cases h : P.action s with
    | none => simp [localGate,change,chan,h]
    | some g => simp [localGate,change,chan,h,off g h]
  have hu := unchanged _ x he
  simpa only [hu.2] using P.selected s x i sel ok hu.1

theorem active (s : Int) (x : File α) (g : Gate α) (sel : P.loc s=P.D g.test)
    (ok : 0 < x P.mark) (v : g.valid x) (on : P.action s=some g) :
    P.SlotRun s x (g.update x) := by
  have he : P.localGate s g.test = g := by
    have hf : P.change s g.test = g.changes := by funext i; simp [change,chan,on]
    rw [localGate,hf]
  have va : (P.localGate s g.test).valid x := he.symm ▸ v
  have run := P.selected s x g.test sel (fun h => by rw [h]; exact ok) va
  rw [he] at run
  exact run

def time (b : Nat) := 8 * ((b * P.width : Nat) : Int)
def normal (x : File α) : File α := fun i => 4*x i + 2

theorem base (b : Nat) (x : File α) :
    P.levels (↑(b * P.width : Nat)) x = normal x := by
  funext i
  have h : P.loc (↑(b*P.width:Nat)) = 0 := by
    rw [loc,Int.natCast_mul]; exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_left ..)
  have hi : (0:Int) ≠ P.D i := by have := P.Dpos i; omega
  rw [Int.natCast_mul] at h
  simp [levels,atSlot,h,hi,height,normal]

theorem round (b : Nat) (hb : b<P.rounds) (x z1 : File α) (key : α)
    (activeMark : 0 < x P.mark)
    (effect : ∀ s, P.row s=b → P.loc s=P.D key → P.SlotRun s x z1)
    (single : ∀ s, P.row s=b → ∀ g, P.action s=some g → g.test=key) :
    P.Runs (P.time b) (P.time (b+1)) (normal x) (normal z1) := by
  let val := fun k => if P.D key < k then z1 else x
  let cur := fun k : Nat => ((b*P.width+k:Nat):Int)
  have part (k : Nat) (hk : k < P.width) : P.SlotRun (cur k) (val k) (val (k+1)) := by
    obtain ⟨hl,hr⟩ := P.coords hb hk
    change P.loc (cur k) = _ at hl
    change P.row (cur k) = _ at hr
    by_cases eq : k=P.D key
    · subst k; simpa [val] using effect _ hr hl
    have same : val (k+1) = val k := by unfold val; split <;> split <;> first | rfl | omega
    rw [same]
    by_cases hi : ∃ i, k=P.D i
    · obtain ⟨i,hi⟩ := hi
      refine P.window (cur k) _ i (by rw [hl,hi]) ?_ ?_
      · intro h; subst i
        have := P.Dpos key
        rw [P.first] at hi
        unfold val; rw [if_neg (by omega)]
        exact activeMark
      · intro g on e1
        rw [single _ hr g on] at e1
        exact eq (hi.trans (congrArg P.D e1.symm))
    · exact P.idle _ _ (fun i h => hi ⟨i,by omega⟩)
  have all (k : Nat) (hk : k ≤ P.width) (pos : 0<k) :
      P.Runs (P.time b) (8*cur k) (normal x) (P.levels (cur k) (val k)) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hs := part k (by omega)
      unfold SlotRun at hs
      rw [show cur k+1=cur (k+1) by unfold cur;omega] at hs
      cases k with
      | zero =>
        have h0 : cur 0 = ↑(b*P.width:Nat) := by simp [cur]
        rw [h0,show val 0 = x by simp [val],base] at hs
        exact hs
      | succ m => exact (ih (by omega) (by omega)).thenRun hs
  have fw := P.width_pos
  have hk := P.Dsmall key
  have h := all P.width (by omega) (by omega)
  rw [show cur P.width = ↑((b+1)*P.width:Nat) by simp [cur,Nat.succ_mul],
      show val P.width=z1 by unfold val; rw [if_pos (by omega)],base] at h
  exact h

theorem execute_round {b : Nat} (x : File α) (pos : 0<x P.mark) (hb : b < P.rounds)
    (g : Gate α) (act : P.gates[b]? = some (some g)) (va : g.valid x) :
    P.Runs (P.time b) (P.time (b+1)) (normal x) (normal (g.update x)) := by
  have h (s) (hs : P.row s=b) : P.action s = some g := by simp [action,hs,act]
  apply P.round b hb _ _ g.test pos
  · exact fun s hs sel => P.active _ _ g sel pos va (h s hs)
  · intro s hs g1 hg; rw [h s hs] at hg; cases hg; rfl

theorem skip_round {b : Nat} (x : File α) (pos : 0<x P.mark) (hb : b < P.rounds)
    (act : P.gates[b]? = some none) :
    P.Runs (P.time b) (P.time (b+1)) (normal x) (normal x) := by
  have h (s) (hs : P.row s=b) : P.action s = none := by simp [action,hs,act]
  apply P.round b hb _ _ P.mark pos
  · exact fun s hs sel => P.window _ _ _ sel (fun _ => pos) (by simp [h s hs])
  · intro s hs g1 hg; rw [h s hs] at hg; contradiction
end Plan
end Tag10
