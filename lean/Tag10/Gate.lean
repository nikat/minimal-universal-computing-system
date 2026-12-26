import Tag10.Run
namespace Tag10
open SixSymbol (File Gate Change adjust applyChange)
set_option linter.unusedSectionVars false
def height (v : Nat) (here : Bool) := 4*v + (if here then 0 else 2)
def flips (b : Bool) := [b,b,false,false,b,b]

theorem track_test (v : Nat) (p : Change) (guard : Bool)
    (ok : guard = true → v > 0) (good : v=0 → p = .up) :
    track guard true false (flips (v==0)) (pulse p) (pulse .down)
      (height v true) (height v true) := by
  cases v with
  | zero =>
    rw [good rfl]
    have : guard = false := by cases guard <;> simp_all
    subst guard; simp [track,under,flips,pulse,height,adjust]
  | succ v =>
    cases p <;> simp [track,under,flips,pulse,height,adjust,Nat.mul_succ] <;> omega

theorem track_plain (v : Nat) (p c : Change) (g flag : Bool) :
    track g flag false (flips false) (pulse p) (pulse c) (height v false) (height v false) := by
  cases c <;> cases p <;> simp [track,under,flips,pulse,height,adjust] <;> omega

theorem track_other (n v : Nat) (p c : Change) (g : Bool)
    (valid : n=0 → c=.down → v>0) (good : n=0 → p=.up) :
    track g false false (flips (n==0)) (pulse p) (pulse c) (height v false)
      (height (if n=0 then applyChange c v else v) false) := by
  by_cases hn : n=0
  · subst n; rw [good rfl]
    cases c with
    | down =>
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valid rfl rfl))
      simp [track,under,flips,pulse,height,adjust,applyChange,Nat.mul_succ] <;> omega
    | stay | up => simp [track,under,flips,pulse,height,adjust,applyChange] <;> omega
  · rw [show (n==0)=false by simp [hn], if_neg hn]; exact track_plain _ _ _ _ _

theorem track_pair (n : Nat) (g h k p q flag : Bool)
    (nok : h=true → k=false) (safe : g=true → h=true → 0<n) :
    track g flag false [false,false] (pair p q) (pair h k) (height n h) (height n k) := by
  cases h <;> cases k <;> cases p <;> cases q <;>
    simp_all [height,pair,track,under,adjust] <;> omega

namespace Plan
variable {α : Type} [DecidableEq α] (P : Plan α)

def atSlot (s : Int) (i : α) := decide (P.loc s = P.D i)
def levels (s : Int) (x : File α) : File α := fun i => height (x i) (P.atSlot s i)

theorem tails (s : Int) (i : α) :
    P.tail (s-P.D i) = pair (P.atSlot s i) (P.atSlot (s+1) i) := by
  simp only [tail,atSlot,show s-(P.D i:Int)+1 = s+1-P.D i by omega,P.loc_shift]

theorem next_off (s : Int) (i : α) (h : P.atSlot s i = true) : P.atSlot (s+1) i = false := by
  have hz : (1:Int) % (P.width:Int) = 1 := Int.emod_eq_of_lt (by decide) (by have := P.width_pos; omega)
  unfold atSlot at *
  simp only [decide_eq_true_eq,decide_eq_false_iff_not] at *
  intro h'
  have eq : (s+1) % (P.width:Int) = s % P.width := h'.trans h.symm
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show s+1-s=1 by omega,hz] at eq
  contradiction

theorem tail_runs (s : Int) (x : File α) (ok : P.atSlot s P.mark = true → 0 < x P.mark) :
    P.Runs (8*s+6) (8*(s+1)) (P.levels s x) (P.levels (s+1) x) := by
  rw [show 8*(s+1)=8*s+6+↑(2:Nat) by omega]
  apply P.run_track _ 2 P.mark [false,false] _ _ (by decide)
  intro i
  rw [show 8*s+6-8*↑(P.D i)=8*(s-↑(P.D i))+6 by omega,
      (P.samples s).2,(P.samples _).2,P.tails]
  have hh := track_pair (x i) (decide (i=P.mark)) (P.atSlot s i) (P.atSlot (s+1) i)
    (decide (P.loc s=0)) (decide (P.loc (s+1)=0)) (decide (i=P.mark)) (P.next_off s i)
    (by intro h; simp at h; subst i; exact ok)
  unfold levels tail
  exact hh

def SlotRun (s : Int) (x z1 : File α) :=
  P.Runs (8*s) (8*(s+1)) (P.levels s x) (P.levels (s+1) z1)

theorem idle (s : Int) (x : File α) (free : ∀ i, P.loc s ≠ P.D i) :
    P.SlotRun s x x := by
  have hf (i) : P.atSlot s i=false := by simp [atSlot,free]
  refine Runs.thenRun ?_ (P.tail_runs s x (by simp [hf]))
  apply P.run_track _ 6 P.mark (flips false) _ _ (by decide)
  intro i
  rw [show 8*s-8*↑(P.D i)=8*(s-↑(P.D i)) by omega,(P.samples _).1,(P.samples _).1]
  simp only [levels,hf]
  exact track_plain _ _ _ _ _

def change (s : Int) (i j : α) := P.chan s i (some j)
def localGate (s : Int) (i : α) : Gate α := ⟨i,P.change s i⟩

theorem selected (s : Int) (x : File α) (i : α) (sel : P.loc s = P.D i)
    (ok : i = P.mark → 0 < x i) (valid : (P.localGate s i).valid x) :
    P.SlotRun s x ((P.localGate s i).update x) := by
  have hp : x i = 0 → P.cmd s = .up := by
    intro hz
    rw [P.cmd_window sel,chan]
    split
    · next h => have := ok h.1; omega
    · rfl
  have hsame (j) : P.atSlot s j = decide (j=i) := by
    simp only [atSlot,sel]
    by_cases he : j=i
    · subst j; simp
    · simp [he,Int.ofNat_inj,show P.D i ≠ P.D j from fun e => he (P.Dinj e).symm]
  have hk : P.atSlot s P.mark = true → 0 < (P.localGate s i).update x P.mark := by
    rw [hsame,decide_eq_true_eq]
    intro he; subst i; simpa [localGate,Gate.update] using ok rfl
  refine Runs.thenRun ?_ (P.tail_runs s _ hk)
  apply P.run_track _ 6 i (flips (x i == 0)) _ _ (by decide)
  intro j
  rw [show 8*s-8*↑(P.D j)=8*(s-↑(P.D j)) by omega,(P.samples _).1,(P.samples _).1]
  by_cases he : j=i
  · subst j
    have hh : P.cmd (s-P.D i) = .down := by simp [cmd,loc_shift,sel]
    simp only [levels,hsame,decide_true,hh,localGate,Gate.update,↓reduceIte]
    exact track_test _ _ _ (by simpa using ok) hp
  · have hh : P.cmd (s-P.D j) = P.change s i j :=
      P.prescribed sel (some j) (fun e => he (P.Dinj e).symm)
    simp only [levels,hsame,he,decide_false,hh,localGate,Gate.update,↓reduceIte]
    exact track_other _ _ _ _ _ (valid j) hp
end Plan
end Tag10
