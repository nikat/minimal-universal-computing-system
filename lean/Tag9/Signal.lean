module

public import Tag9.Stream

@[expose] public section

namespace Tag9

theorem differences_pow (k : Nat) (g : Mask) (t : Int) :
    differences (2^k) g t = (g t ^^ g (t - (2^k:Nat))) := by
  have twice (n m : Nat) (f : Mask) :
      differences m (differences n f) = differences (n+m) f := by
    induction n generalizing f with
    | zero => rw [Nat.zero_add]; rfl
    | succ n ih => rw [Nat.succ_add]; exact ih (delta f)
  induction k generalizing t g with
  | zero => rfl
  | succ k ih =>
    have h (f : Mask) (t : Int) : differences (2^k) f t =
        (f t ^^ f (t - (2^k:Nat))) := by exact ih f t
    rw [Nat.pow_succ,Nat.mul_two,← twice,h,ih,ih]
    rw [show t - (2^k:Nat) - (2^k:Nat) = t - (↑(2^k+2^k:Nat):Int) by omega]
    generalize g t = a, g (t-↑(2^k:Nat)) = b, g (t-↑(2^k+2^k:Nat)) = c
    cases a <;> cases b <;> cases c <;> rfl

theorem lane_shift (g : Mask) (t : Int) (i k : Nat) (he : i+1 = 2^k) :
    lane g t (g t) i = g (t - (i+1:Nat)) := by
  rw [lane,mask,he,differences_pow]
  simp [Int.natCast_pow]

theorem samples_eq {f : Nat → Tick} {n : Nat} {r : List Tick} (len : r.length = n)
    (h : ∀ i, i < n → r[i]? = some (f i)) : samples f 0 n = r := by
  have hi (t k i : Nat) (hi : i < k) : (samples f t k)[i]? = some (f (t+i)) := by
    induction k generalizing t i with
    | zero => omega
    | succ k ih =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [samples,List.getElem?_cons_succ,ih _ _ (by omega),show t+1+i=t+(i+1) by omega]
  have hl (t k : Nat) : (samples f t k).length = k := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => simp [samples,ih]
  apply List.ext_getElem?
  intro i
  by_cases lt : i<n
  · simp [hi 0 n i lt,h i lt]
  · rw [List.getElem?_eq_none (by rw [hl];omega),List.getElem?_eq_none (by omega)]

namespace Program
variable {α : Type} [DecidableEq α] (P : Program α)

theorem last (t : Int) (p : Bool) : lane P.stream t p P.len = p := by
  have same (s : Int) : P.stream (s-P.len) = P.stream s := by
    simpa using (P.stream_period (s-P.len)).symm
  have hz (s : Int) : differences P.len P.stream s = false := by
    rw [P.len_pow,differences_pow,← P.len_pow,same]; simp
  simp only [lane,mask,delta_tail,delta,hz]; simp

def board : Board α where
  toBank := P.bank
  gap := P.gap
  len := P.len
  g := P.stream
  small := P.small
  first := P.first
  sorted := P.ordered
  odd := P.odd
  width := by unfold len; omega
  last := P.last

theorem first_lane (t : Int) (i : α) :
    lane P.stream t (P.stream t) (P.gap i) = P.stream (t-2*(P.distance i:Int)) := by
  have hp := P.distance_pos i
  have h : P.gap i+1 = 2*P.distance i := by unfold gap;omega
  have he : P.gap i+1 = 2^(pos i P.bank.keys.items + P.k + 1) := by
    rw [h,Nat.pow_succ,← P.distance_pow,Nat.mul_comm]
  rw [lane_shift _ _ _ _ he,h]; simp

theorem control (t : Nat) : P.board.signal none t = P.pairAt t := by
  simp [Board.signal,board,time,P.stream_even,P.stream_odd]

theorem shifted (t : Nat) (i : α) : P.board.signal (some i) t = P.pairAt (t-P.distance i) := by
  simp only [Board.signal,board,time,P.first_lane]
  rw [show 2*(t:Int)-2*P.distance i=2*(t-P.distance i:Int) by omega,
    show 2*(t:Int)+1-2*P.distance i=2*(t-P.distance i:Int)+1 by omega,
    P.stream_even,P.stream_odd]

theorem matches_panel : P.board.Matches 0 P.M (P.bank.panel P.code) := by
  intro o
  apply samples_eq (P.bank.panel_length _ _)
  intro i hi
  cases o with
  | none => rw [P.control]; exact P.control_at hi
  | some j => rw [P.shifted]; exact P.signal_at hi j

end Program
end Tag9
