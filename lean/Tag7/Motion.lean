module

public import Tag7.Flow

@[expose] public section
namespace Tag7
open Seven Seven.Letter
open Tag9 (Mask differences mask)

/-- Lane at one cell in an unperturbed clock. -/
def primary (g : Mask) (t : Int) (i : Nat) := g t ^^ mask g t i ^^ sign i
def delay3 (g : Mask) (t : Int) (w : Nat) :=
  !(g (t-w) ^^ g (t-↑(2*w:Nat)) ^^ g (t-↑(3*w:Nat)))

theorem primary_first (g : Mask) (t : Int) : primary g t 0=g (t-1) := by
  simp [primary,sign,mask,differences,Tag9.delta]

theorem primary_gap (g : Mask) (t : Int) (i : Nat) :
    (!primary g t (gap i)) = delay3 g t (width i) := by
  rw [primary,mask,gap_eq,Tag8.triple_difference g (width_dyad _),gap_sign]
  simp [delay3]

theorem primary_flow (g : Mask) (t : Int) (i : Nat) :
    (primary g t i ^^ odd (count (primary g (t-1) i) (g (t-1) ^^ odd i))) =
      primary g t (i+1) := by
  have eq := Tag9.pad_eq g t i
  unfold Tag9.padding at eq
  have e : sign (i+1) = odd i := by
    unfold sign odd; by_cases hi : i%2=1
    · simp [hi,show (i+1)%2=0 by omega]
    · simp [hi,show (i+1)%2≠0 by omega]
  rw [count_odd,primary,primary,primary,←eq,e]
  simp [Bool.xor_left_comm,Bool.xor_comm]

structure Device where
  L : Nat
  N : Nat
  size : 4 ≤ N
  even : N%2=0
  long : gap N<L
  par : odd L=false
  g : Mask
  closed : ∀ t, differences (L+1) g t=true

namespace Device
variable (B : Device)

theorem last (t) : primary B.g t B.L=B.g t := by
  have := B.long
  have := gap_pos B.N
  have ho := B.par
  unfold odd at ho
  have e : sign B.L=true := by unfold sign; rw [decide_eq_true (by simp at ho;omega)]
  rw [primary,mask,B.closed,e];simp

/-- q is the lane on each clock cell. An insertion can make it distinct
from the incoming lane front at exactly that gap. -/
structure Motion where
  p : Mask
  q : Int → Bits
  front : Int → Bits
  origin : ∀ t, q t 0 = p (t-1)
  endAt : ∀ t, front t B.L = p t
  flow : ∀ t i, (q t i ^^ odd (count (q (t-1) i) (p (t-1) ^^ odd i))) = front t (i+1)
  stable : ∀ t i, (∀ j, j<B.N → gap j ≠ i) → front t i = q t i

def idle : B.Motion where
  p := B.g
  q := primary B.g
  front := primary B.g
  origin := primary_first _
  endAt := B.last
  flow := primary_flow _
  stable := by intros;rfl

namespace Motion
variable {B} (M : B.Motion)

def pad (t : Int) : Padding := fun i => count (M.q (t-1) i) (M.p (t-1) ^^ odd i)
def control (t : Int) (j : Nat) := !M.front t (gap j)
def hit (t : Int) (j : Nat) := M.front t (gap j) ^^ M.q t (gap j)
def body (t : Int) (v : Blocks) := rack B.L (M.pad t) v 0 0 B.N

theorem live {i j t} (lo : i<j) (free : ∀ s, s<B.N → gap s≤i ∨ j≤gap s) :
    Triple (M.q t i) (M.p t ^^ odd i) (M.p t ^^ odd i)
      (band (M.pad t) i j) (M.front t j) (M.p t ^^ odd j) (M.p t ^^ odd j)
      (band (M.pad (t+1)) i j) := by
  exact live_band _ _ _ _ _ lo (fun k _ _ => M.flow t k)
    (fun k hk hk' => M.stable t k (fun s hs => by have := free s hs; omega))
    (by intros; simp [pad])

theorem gap_inside {B : Device} {i : Nat} (h : i<B.N) : gap i < B.L :=
  Nat.lt_trans (gap_lt h) B.long

end Motion
end Device
end Tag7
