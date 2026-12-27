module
public import Tag7.Relay

@[expose] public section
namespace Tag7.Program
open Tag9 (File Change Executes)
open Slot (minimum)

variable {α : Type} [DecidableEq α] (M : Program α)

theorem flag_index : M.index M.ports.halt=2 := by simp [index,M.ports.distinct]

theorem last_touch (x : File α) :
    Execute M.N (touch 2 .down) (M.array x 20) (M.array x (lifted (x M.ports.halt)))
      (decide (x M.ports.halt=0)) := by
  rw [←M.flag_index]
  exact M.touch_main x _ _ (by decide) (by unfold lifted;split <;> rfl)

theorem live {x : File α} (go : x M.ports.halt≠0) :
    Runs M.N close (M.array x 20) (M.array x 20) := by
  have test := M.last_touch x
  rw [lifted,ite_eq_right go] at test
  refine .step test (.step (fire:=false) ?_ (.nil _))
  exact ⟨fun j _ => M.lower x (by decide) j,by exact Int.le_refl _,by simp [Gate.delta]⟩

theorem safe {x : File α} (go : x M.ports.halt≠0) (j : Nat) :
    minimum j+4≤M.array x 20 j := by
  by_cases h : j=0
  · subst j;exact Int.le_refl _
  by_cases e : j=2
  · subst j
    change (20:Int)≤16+4*↑(x M.ports.halt);omega
  have hm : minimum j=12 := by simp [minimum,Slot.baseH,h,e]
  rw [hm]; exact M.lower x (by decide) j

theorem done {x : File α} (clear : ∀ i, i≠M.ports.value → x i=0) :
    Runs M.N close (M.array x 20) (exiting (x M.ports.value)) := by
  have test := M.last_touch x
  have zero := clear _ M.ports.distinct
  rw [zero,lifted,ite_eq_left rfl] at test
  refine .step test (.step (fire:=true) ?_ (.nil _))
  refine ⟨fun i _ => M.lower x (by decide) i,rfl,?_⟩
  intro j _
  match j with
  | 0 => rfl
  | 1 => exact (Int.add_zero _).symm
  | 2 =>
    change (16:Int)=16+4*↑(x M.ports.halt)+0
    rw [zero];rfl
  | j+3 =>
    have gz : M.get x (j+3)=0 := by
      unfold get
      cases e : M.name (j+3) with
      | some i => exact clear i (M.other (by omega) e)
      | none => rfl
    simp [exiting,Slot.minimum,Slot.baseH,array,gz,Gate.delta,phase,shiftAmount]

variable (T : M.book.block.Tuning)

def here (x : File α) := M.book.opening T (M.array x 20)

theorem lap {x y : File α} (run : Executes M.code x y) (go : y M.ports.halt≠0) :
    Goes (M.here T x) (M.here T y) :=
  M.book.lap T ((M.passes run).cat (M.live go)) (fun i _ => M.safe go i)

theorem finish {x y : File α} {a r : Nat} (run : Executes M.code x y)
    (clear : ∀ i, i≠M.ports.value → y i=0)
    (large : T.c.k≤y M.ports.value) (packed : y M.ports.value+2=2^r*(2*a+1)) :
    Reports (M.here T x) r := by
  have h := M.book.complete T ((M.passes run).cat (M.done clear)) large
  rw [answer_packed packed] at h
  exact h

end Tag7.Program
