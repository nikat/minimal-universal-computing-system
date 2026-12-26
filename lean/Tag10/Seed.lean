import Tag10.Final
namespace Tag10
open Ten
open SixSymbol (File Mask differences delta adjacent past)
open ReversibleCounter (pos)
set_option linter.unusedSectionVars false

def alphabet : Word := [.A,.d,.G,.a,.b,.t,.v,.y,.z,.e]
theorem alphabet_size : alphabet.length = 10 ∧ alphabet.Nodup ∧ ∀ c : Letter, c ∈ alphabet :=
  ⟨rfl,by decide,by intro c;cases c <;> decide⟩

-- The leading bits of successive rows of the XOR triangle.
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
 | j::js => strip bits i (B.gap j-i) ++ (counter (x j) ++ emit B bits x (B.gap j) js)

theorem sorted (l : List α) (h : l.Nodup) :
    l.Pairwise (fun x y => pos x l < pos y l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.pairwise_cons]
    have ne (i) (hi : i ∈ l) : i ≠ a := by intro he;subst i;exact h.1 hi
    exact ⟨fun i hi => by simp [pos,ne i hi],
      List.Pairwise.imp_of_mem (fun {i j} hi hj e => by simpa [pos,ne i hi,ne j hj] using e) (ih h.2)⟩

namespace Plan
variable (P : Plan α)

def bits := triangle P.len (past (delta P.stream) (-1) P.len)
def seed (x : File α) := cut true (emit P.board P.bits (normal x) 0 P.keys.items)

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

theorem gap_lt (j : α) : P.board.gap j < P.board.len := by
  have := P.long
  have := P.Dsmall j
  simp only [board,P.length_eq]
  have := P.width_pos
  omega

theorem gap_order : P.keys.items.Pairwise (fun i j => P.board.gap i < P.board.gap j) := by
  apply List.Pairwise.imp _ (sorted _ P.keys.unique)
  intro i j h
  have := P.gap4 h; have := P.Dpos i
  simp only [board]; omega

theorem build (x : File α) (i : Nat) (js : List α) (small : i < P.board.len)
    (ord : js.Pairwise (fun a b => P.board.gap a < P.board.gap b))
    (before : ∀ j ∈ js, i < P.board.gap j) :
    Fits P.board 0 x i js (emit P.board P.bits x i js) := by
  have build (i j) (h : i < j) (l : j ≤ P.board.len) :
      Chain P.board.g 0 i j (strip P.bits i (j-i)) := by
    rw [← show i+(j-i)=j by omega] at l
    have r := P.strip_chain i (j-i) l
    rwa [show i+(j-i)=j by omega] at r
  induction js generalizing i with
  | nil => exact .last small (build i _ small (by omega))
  | cons j js ih =>
    have lt := before j (by simp)
    rw [List.pairwise_cons] at ord
    exact .next lt (build i _ lt (Nat.le_of_lt (P.gap_lt j))) (ih _ (P.gap_lt j) ord.2 ord.1)

theorem begin_run (x : File α) : P.Here 0 false (normal x) (P.seed x) := by
  have lt (j : α) : 0 < P.board.gap j := by
    have := P.Dpos j; simp only [board]; omega
  exact ⟨_,P.build _ 0 _ (Nat.lt_trans (lt _) (P.gap_lt P.mark)) P.gap_order
    (fun j _ => lt j),by simp [seed,P.drop]⟩
end Plan
end Tag10
