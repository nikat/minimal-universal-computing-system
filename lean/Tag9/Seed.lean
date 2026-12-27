module

public import Tag9.Rest

@[expose] public section

namespace Tag9
open Nine

def alphabet : Word := [.A,.d,.G,.a,.b,.v,.y,.z,.e]
theorem alphabet_size : alphabet.length = 9 ∧ alphabet.Nodup ∧ ∀ c : Letter, c ∈ alphabet :=
  ⟨rfl,by decide,by intro c;cases c <;> decide⟩

-- The leading bits of successive rows of the XOR triangle.
def past (f : Mask) (t : Int) : Nat → List Bool
  | 0 => []
  | n+1 => f t :: past f (t-1) n

def adjacent (xs : List Bool) := List.zipWith Bool.xor xs xs.tail

def triangle : Nat → List Bool → List Bool
 | 0, _ => []
 | n+1, xs => xs.headD false :: triangle n (adjacent xs)

theorem adj (m : Mask) (t : Int) (n : Nat) :
    adjacent (past m t (n+1)) = past (delta m) t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact congrArg ((delta m t) :: ·) (ih (t-1))

theorem triangle_at (m : Mask) (t : Int) {n i : Nat} (h : i<n) :
    (triangle n (past m t n))[i]? = some (differences i m t) := by
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [triangle,List.getElem?_cons_succ,adj]; exact ih _ (by omega)

def strip (bits : List Bool) (i : Nat) : Nat → Word
 | 0 => []
 | n+1 => cell (bit (bits[i]?.getD false)) ++ strip bits (i+1) n

variable {α : Type} [DecidableEq α]

def emit (B : Board α) (bits : List Bool) (x : File α) (i : Nat) : List α → Word
 | [] => strip bits i (B.len-i)
 | j::js => strip bits i (B.gap j-i) ++ (block (x j) ++ emit B bits x (B.gap j) js)

namespace Program
variable (P : Program α)

def bits := triangle P.len (past (delta P.stream) (-1) P.len)
def seed (x : File α) := cut (P.stream (-1)) (emit P.board P.bits (P.bank.normal x) 0 P.bank.keys.items)

theorem strip_chain (i n : Nat) (h : i+n ≤ P.len) :
    Chain P.stream 0 i (i+n) (strip P.bits i n) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    rw [strip,show i+(n+1) = i+1+n by omega]
    have hb : P.bits[i]? = some (mask P.stream (-1) i) :=
      triangle_at _ _ (by omega : i<P.len)
    have lim (b : Bool) : bit b < 3 := by cases b <;> decide
    refine .cons ⟨_,lim _⟩ ?_ (ih _ (by omega))
    rw [pad_eq,hb]
    change bit (mask P.stream (-1) i) % 2 = bit (mask P.stream (-1) i)
    cases mask P.stream (-1) i <;> rfl

theorem build (x : File α) (i : Nat) (js : List α) (small : i < P.len)
    (ord : js.Pairwise (fun a b => P.gap a < P.gap b))
    (before : ∀ j ∈ js, i < P.gap j) :
    Layout P.stream 0 P.len i (P.board.regs x js) (emit P.board P.bits x i js) := by
  have build (i j) (h : i < j) (l : j ≤ P.len) :
      Chain P.stream 0 i j (strip P.bits i (j-i)) := by
    rw [← show i+(j-i)=j by omega] at l
    have r := P.strip_chain i (j-i) l
    rwa [show i+(j-i)=j by omega] at r
  induction js generalizing i with
  | nil => exact .done (build i _ small (by omega))
  | cons j js ih =>
    have lt := before j (by simp)
    rw [List.pairwise_cons] at ord
    exact .more (build i _ lt (Nat.le_of_lt (P.small j))) (ih _ (P.small j) ord.2 ord.1)

def Here (x : File α) := P.board.Here 0 false (P.bank.normal x)

theorem start (x : File α) : P.Here x (P.seed x) := by
  have lt (i : α) : 0 < P.gap i := Nat.lt_trans (by decide) (P.first i)
  exact ⟨_,P.build _ 0 _ (Nat.lt_trans (lt _) (P.small P.bank.flag)) P.ordered
    (fun i _ => lt i),by simp [seed,board,time]⟩

theorem period_difference (i : Nat) (t : Int) :
    differences i P.stream (t+P.len) = differences i P.stream t := by
  induction i generalizing t with
  | zero => exact P.stream_period _
  | succ i ih =>
    rw [delta_tail,delta,ih,show t+P.len-1=t-1+P.len by omega,ih];rfl

theorem wrap_chain {w i j} (h : Chain P.stream (time P.T) i j w) :
    Chain P.stream (time 0) i j w := by
  have ht : time P.T = time 0 + P.len := by simp [time,len]
  induction h with
  | nil => exact .nil _
  | cons a hp _ ih =>
    simp only [ht,padding,mask,P.period_difference] at hp
    exact .cons a hp ih

theorem wrap_layout {w i rs} (h : Layout P.stream (time P.T) P.len i rs w) :
    Layout P.stream (time 0) P.len i rs w := by
  induction h with
  | done hc => exact .done (P.wrap_chain hc)
  | more hc _ ih => exact .more (P.wrap_chain hc) ih

theorem reset {x w} (h : P.board.Here P.T false (P.bank.normal x) w) : P.Here x w := by
  have ht : time P.T - 1 = time 0 - 1 + P.len := by
    simp only [time,len,Int.natCast_mul]; omega
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨_,P.wrap_layout hv,by simp only [board,ht,P.stream_period]⟩

theorem lap {x y w} (exec : Executes P.code x y) (live : y P.bank.flag ≠ 0)
    (hw : P.Here x w) : ∃ v, P.Here y v ∧ Goes w v := by
  have run := Board.panel_run exec P.matches_panel live
  rw [Nat.zero_add] at run
  obtain ⟨_,hv,go⟩ := run.thenRun (P.rest y) w hw
  exact ⟨_,P.reset hv,go⟩

theorem stop {x y w r m} (exec : Executes P.code x y) (done : y P.bank.flag = 0)
    (clean : ∀ i ∈ P.bank.rest, y i = 0) (packed : y P.bank.out + 2 = 2^r*(2*m+1))
    (hw : P.Here x w) : Reports w r :=
  Board.panel_report exec P.matches_panel done clean packed hw

end Program
end Tag9
