module

public import Tag9.Drift

@[expose] public section

namespace Tag9

theorem advance_int (n : Nat) (hn : 5 ≤ n) (q p s : Bool) :
    (advance n q p s : Int) = n + drift q + drift p + drift s := by
  cases q <;> cases p <;> cases s <;> simp [advance,low,shift,drift] <;> omega

theorem free_track (n : Nat) (hn : 5 ≤ n) (u : Bool) (c r : Tick) :
    Track u false [false] [c] [r] n (advance n r.1 c.1 c.2) := by
  have hm : 0 < shift n r.1 := by unfold shift; split <;> omega
  have hl : 0 < low n r.1 c.1 := by unfold low shift; repeat' first | omega | split
  simp [Track,Valid,hm,Nat.ne_of_gt hl] <;> omega

namespace Program
variable {α : Type} [DecidableEq α] (P : Program α)

def exponent (x : File α) (t : Nat) (i : α) :=
  (P.bank.normal x i : Int) + P.gain (t-P.distance i) + P.lift t

def exps (x : File α) (t : Nat) : File α := fun i => (P.exponent x t i).toNat

theorem high (x : File α) {t : Nat} (lo : P.M ≤ t) (hi : t < P.T) (i : α) :
    5 ≤ P.exponent x t i := by
  have := P.floor_bound lo hi i
  unfold exponent Bank.normal; omega

theorem next (x : File α) {t : Nat} (lo : P.M ≤ t) (hi : t < P.T) (i : α) :
    P.exps x (t+1) i = advance (P.exps x t i) (P.board.signal (some i) t).1
      (P.board.signal none t).1 (P.board.signal none t).2 := by
  have bound := P.high x lo hi i
  have hn : 5 ≤ P.exps x t i := by unfold exps; omega
  rw [P.control,P.shifted]
  have h := advance_int _ hn (P.pairAt (t-P.distance i)).1 (P.pairAt t).1 (P.pairAt t).2
  have hx : P.exponent x (t+1) i = P.exponent x t i +
      one (P.pairAt (t-P.distance i)) + both (P.pairAt t) := by
    unfold exponent
    rw [Int.natCast_add,Int.natCast_one,
      show (t:Int)+1-P.distance i = t-P.distance i+1 by omega,
      (P.drift_next _).1,(P.drift_next _).2]
    omega
  unfold one both at hx
  unfold exps at *
  omega

theorem restore_start (x : File α) : P.exps x P.M = P.bank.normal x := by
  have hm : P.M < P.D := by have := P.fits;omega
  have even := P.panel_size.2
  funext i
  unfold exps exponent gain lift altitude
  rw [P.col_back,P.col_small hm,P.slot_small hm,
    (level_past (P.row_info _).1 (P.row_info _).2.1).1,
    (level_past (P.row_info _).1 (P.row_info _).2.1).2]
  simp [boost,even]

theorem restore_end (x : File α) : P.exps x P.T = P.bank.normal x := by
  have period := P.period 0
  simp [slot,col] at period
  have ec : P.col P.T = 0 := by simpa [col] using period.2
  have es : P.slot P.T = 0 := by simpa [slot] using period.1
  funext i
  unfold exps exponent gain lift
  rw [P.col_back,ec,es,(P.slot_start _).1,(P.slot_start _).2]
  simp

theorem idle (x : File α) {t : Nat} (lo : P.M ≤ t) (hi : t < P.T) :
    P.board.Runs t (t+1) (P.exps x t) (P.exps x (t+1)) := by
  apply P.board.run_track t 1 P.bank.flag [false] _ _ (by decide)
  intro i
  rw [P.next x lo hi]
  have := P.high x lo hi i
  exact free_track _ (by unfold exps; omega) _ _ _

theorem rest (x : File α) :
    P.board.Runs P.M P.T (P.bank.normal x) (P.bank.normal x) := by
  have aux (t : Nat) (lo : P.M < t) (hi : t ≤ P.T) :
      P.board.Runs P.M t (P.exps x P.M) (P.exps x t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t=P.M
      · subst t; exact P.idle x (Nat.le_refl _) hi
      · exact (ih (by omega) (by omega)).thenRun (P.idle x (by omega) hi)
  simpa only [P.restore_start,P.restore_end] using aux P.T P.room (Nat.le_refl _)

end Program
end Tag9
