module
public import Tag7.Lower
public import Tag9.HistoryRun

@[expose] public section
namespace Tag7
open Tag9 (Machine Slot File Config Steps Standard Halts Forever Active)
open Tag9.Packing (store)
variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]

/-- Delay fixing the initial history until all packing registers have
been wired. Every whole computation preserves its lower bound. -/
def Reach (m : Machine Q (Slot R) E) (x y : File R) :=
  ∀ a, ∃ h, a≤h ∧ Steps m ⟨m.entry,store x a 0⟩ ⟨m.halt,store y h 0⟩

namespace History
open Tag9.History
variable (m : Machine Q R E)

omit [DecidableEq Q] [DecidableEq R] in
theorem increasing (e : E) (h : Nat) : h≤logNext m e h := by
  have hn := (index m e).isLt
  have := Nat.le_mul_of_pos_right h (show 0<N m by omega)
  unfold logNext;omega

theorem steps {c d : Config Q R} (p : Steps m c d) (a : Nat) :
    ∃ h, a≤h ∧ Steps (machine m) (checkpoint m c a) (checkpoint m d h) := by
  induction p generalizing a with
  | refl => exact ⟨a,Nat.le_refl _,.refl _⟩
  | push e enabled _ ih =>
    obtain ⟨first,tail⟩ := Tag9.History.segment m enabled a
    obtain ⟨k,h,more⟩ := ih (logNext m e a)
    exact ⟨k,Nat.le_trans (increasing m e a) h,.push _ first (tail.trans more)⟩

theorem reach {x y : File R} (p : Steps m ⟨m.entry,x⟩ ⟨m.halt,y⟩) :
    Reach (machine m) x y := fun a => steps m p a

theorem active (std : Standard m) {x : File R} (non : ¬Halts m x) (a : Nat) :
    Forever (machine m) (store x a 0) := by
  have aux (k : Nat) (c : Config Q R) (h : Nat) (path : Steps m ⟨m.entry,x⟩ c) :
      Active (machine m) k (checkpoint m c h) := by
    induction k generalizing c h with
    | zero => trivial
    | succ k ih =>
      have ne : c.pc ≠ m.halt := by
        intro he
        apply non
        exact ⟨c.data,by rw [← he];exact path⟩
      obtain ⟨e,he⟩ := std.total c ne
      obtain ⟨first,tail⟩ := Tag9.History.segment m he h
      exact ⟨_,first,(ih _ (logNext m e h) (path.trans (.one e he rfl))).pre tail⟩
  exact fun k => aux k _ a (.refl _)

end History
end Tag7
