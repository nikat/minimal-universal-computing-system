module

public import Tag8.Stage

@[expose] public section

namespace Tag8.Program
open Tag9 (File Code Executes)

variable {α : Type} [DecidableEq α] (P : Program α)

theorem count_eq : P.count = P.code.length+2 := by simp [count,tasks]

theorem prep : P.task P.code.length = .gate P.bank.prepare true := by
  rw [task,tasks,List.getElem?_append_right (by simp),List.length_map,Nat.sub_self]
  rfl

theorem last : P.task (P.code.length+1) = .close := by
  rw [task,tasks,List.getElem?_append_right (by simp),List.length_map,
    show P.code.length+1-P.code.length=1 by omega]
  rfl

def here (x : File α) := P.state 0 13 (P.bank.normal x)

/-- Process an arbitrary prefix of legal source gates. -/
theorem prefix_run {gs : Code α} {x y : File α} (ex : Executes gs x y) (k : Nat)
    (fit : k+gs.length ≤ P.code.length)
    (matchG : ∀ i g, gs[i]? = some g → P.task (k+i) = .gate g false) :
    Walk quietWord (P.state (k*P.stage) 13 (P.bank.normal x))
      (P.state ((k+gs.length)*P.stage) 13 (P.bank.normal y)) := by
  induction ex generalizing k with
  | nil => exact .refl _
  | @gate gs y g x ok _ ih =>
    rw [List.length_cons] at fit ⊢
    have tag := matchG 0 g rfl
    have head := P.gate (k:=k) (by rw [P.count_eq];omega) tag (P.bank.valid g x ok)
    rw [P.bank.result_eq g x ok] at head
    rw [show k+(gs.length+1)=k+1+gs.length by omega]
    exact head.walk.trans (ih (k+1) (by omega) (fun i g eq => by
      rw [show k+1+i=k+(i+1) by omega]
      exact matchG (i+1) g eq))

theorem source {x y : File α} (ex : Executes P.code x y) :
    Walk quietWord (P.here x) (P.state (P.code.length*P.stage) 13 (P.bank.normal y)) := by
  have eq (i g) (h : P.code[i]? = some g) : P.task (0+i) = .gate g false := by
    have hi : i < P.code.length := by
      by_cases hi : i<P.code.length
      · exact hi
      · rw [List.getElem?_eq_none (by omega)] at h;contradiction
    rw [task,tasks,Nat.zero_add,List.getElem?_append_left (by simp [hi]),List.getElem?_map,h]
    rfl
  simpa only [Nat.zero_mul,Nat.zero_add,here] using
    P.prefix_run ex 0 (by omega) eq

theorem tail_slots (x : File α) :
    Walk quietWord (P.state (P.count*P.stage) 13 (P.bank.normal x))
      (P.state P.slots 13 (P.bank.normal x)) := by
  apply P.idle_range (P.stage_end (Nat.le_of_lt P.types_gt)) (Nat.le_refl _) _
    P.clock.idle (by intros;rfl) (by decide) (P.bank.normal_big x)
  intro z hz _
  cases h : P.active z with
  | none => rfl
  | some f =>
    have lim : (z%P.types+1)*P.stage ≤ P.count*P.stage :=
      Nat.mul_le_mul_right _ (P.occupied h).1
    have := (P.belongs h).2.1
    omega

theorem periodic (j : Nat) (t : Int) :
    Tag9.differences j P.g (t+P.size) = Tag9.differences j P.g t := by
  induction j generalizing t with
  | zero => exact P.period t
  | succ j ih =>
    rw [Tag9.delta_tail,Tag9.delta,ih,show t+P.size-1=t-1+P.size by omega,ih];rfl

theorem reset (x : File α) : P.state P.slots 13 (P.bank.normal x) = P.here x := by
  have eq : time (origin P.slots) = time (origin 0)+P.size := by unfold time origin size;omega
  have mask : Tag9.mask P.g (time (origin P.slots)) = Tag9.mask P.g (time (origin 0)) := by
    funext i; rw [eq,Tag9.mask,Tag9.mask,P.periodic]
  have before (s) : P.clock.pre (origin s) = false := P.pre_slot _
  have same : P.clock.idle.line (time (origin P.slots)) = P.clock.idle.line (time (origin 0)) :=
    mask
  unfold here state Clock.Motion.boundary Clock.Motion.word
  rw [before,before,same]

/-- Each continuing lap is a positive, silent sequence of literal steps. -/
theorem lap {x y : File α} (ex : Executes P.code x y) (live : y P.bank.flag ≠ 0) :
    Goes (P.here x) (P.here y) := by
  let k := P.code.length+1
  have small : k < P.count := by rw [count_eq];unfold k;omega
  have run := P.gate (k:=P.code.length) (by rw [count_eq];omega) P.prep (P.bank.prep_allowed y)
  have fire : Bank.fired P.bank.prepare y = false := decide_eq_false live
  rw [fire,P.bank.skip _ y live] at run
  have tag : P.kind (P.first k) = .close := by
    rw [kind,(P.marker_mod (Nat.lt_trans small P.types_gt)).1];exact P.last
  have step := P.close_live (P.active_first small) tag live
  have eq : P.second k = P.first k := by rw [second,show P.task k=.close from P.last];rfl
  have endRun := P.trailing small 13 (by decide) (P.bank.normal_big y)
  rw [eq,show k+1=P.count by rw [count_eq]] at endRun
  have last := P.tail_slots y
  rw [P.reset] at last
  exact ((((run.after (P.source ex)).thenWalk (P.leading small 13 (by decide)
    (P.bank.normal_big y))).trans step).thenWalk endRun).thenWalk last

/-- On termination only H remains nonzero. Its packed value is read
exactly once and the queue subsequently reaches the singleton b. -/
theorem finish {x y : File α} (ex : Executes P.code x y) (clear : ∀ i, i ≠ P.bank.out → y i = 0)
    {r m : Nat} (packed : y P.bank.out+2 = 2^r * (2*m+1)) :
    Reports (P.here x) r := by
  let k := P.code.length+1
  have small : k < P.count := by rw [count_eq];unfold k;omega
  have run := P.gate (k:=P.code.length) (by rw [count_eq];omega) P.prep (P.bank.prep_allowed y)
  have fire : Bank.fired P.bank.prepare y = true := decide_eq_true (clear _ P.bank.distinct)
  rw [fire,P.bank.stop y clear] at run
  have tag : P.kind (P.first k) = .close := by
    rw [kind,(P.marker_mod (Nat.lt_trans small P.types_gt)).1];exact P.last
  have out := P.close_stop (P.active_first small) tag packed
  exact out.pre (((P.source ex).trans run.walk).trans
    (P.leading small 5 (by decide) (P.bank.stop_big _)))

end Tag8.Program
