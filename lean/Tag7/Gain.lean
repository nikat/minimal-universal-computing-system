module
public import Tag7.Fields

@[expose] public section
namespace Tag7.Meter

def Valid (v : Nat) := 0 < v ∧ v ≠ 3

theorem valid_next (h : Valid v) (q : Bool) : Valid (next v q) := by
  have := next_big v h.1 h.2 q
  unfold Valid;omega

theorem valid_read (h : Valid v) (w : List Bool) : Valid (read v w) := by
  induction w generalizing v with
  | nil => exact h
  | cons q w ih => exact ih (valid_next h q)

theorem residue_next (h : Valid v) (q : Bool) :
    (next v q+3)%12 = (v+6*q.toNat)%12 := by
  cases q
  · change (bump v+3)%12 = (v+6*0)%12
    unfold Valid at h
    rw [bump]
    split
    · omega
    split <;> omega
  · change (v+3+3)%12 = (v+6*1)%12
    omega

theorem residue (h : Valid v) (w : List Bool) :
    (read v w+3*w.length)%12 = (v+6*(parity w).toNat)%12 := by
  induction w generalizing v with
  | nil => simp [parity]
  | cons q w ih =>
    rw [read_one,parity,List.length_cons]
    have h1 := residue_next h q
    have h2 := ih (valid_next h q)
    generalize parity w = b at *
    cases q <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,
      Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true] at * <;> omega

theorem read_even (hv : Valid v) (h : v%2=0) (w : List Bool) (hl : w.length%2=0) :
    read v w % 2 = 0 := by
  have := residue hv w
  omega

@[simp] theorem read_ones (v n : Nat) :
    read v (List.replicate n true) = v+3*n := by
  induction n generalizing v <;> simp [List.replicate_succ,next, *] <;> omega

theorem read_gap (hv : Valid v) (hv' : v%2=0) (hn : 0 < n) :
    read v (Shape.gap n) = v+3*n+6 := by
  rw [Shape.gap,read_one,read_ones,show next v false = v+9 from even_bump hv'
    (by have := hv.1;omega)]
  omega

end Tag7.Meter

namespace Tag7
open Meter

theorem Dyad.mod8 (h : Dyad n) (hn : 8 ≤ n) : n%8=0 := by
  obtain ⟨k,rfl⟩ := h
  have hk : 3 ≤ k := by
    by_cases hl : k < 3
    · have : 2^k ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  rw [show k=k-3+3 by omega,Nat.pow_add, show 2^3=8 by rfl,Nat.mul_mod_left]

def loss (u : Bool) : Nat := if u then 3494 else 27914
def pick (y : Nat) := decide (y%24 = 14)

theorem loss_mod {y : Nat} (hy : y%12=2) : (loss (pick y)+y)%24 = 4 := by
  unfold loss pick
  split <;> simp_all <;> omega

structure Scale (S : Shape) where
  k : Nat
  even : k%2=0
  count : 2^k = 16*S.m
  mod24 : (16*S.m)%24 = 16
  j : Nat
  wide : 8*2^(j+2) ≤ (S.r-S.B)/2 ∧ 8*S.m ≤ 2^(j+2)*((S.r-S.B)/2)

namespace Shape
variable (S : Shape)

theorem b8 : S.B%8 = 0 := S.bp.mod8 (Nat.le_trans (by decide) S.small)
theorem r8 : S.r%8 = 0 := S.rp.mod8 (by have := S.small;have := S.br;omega)
theorem h8 : S.H%8 = 0 := S.hp.mod8 (by have := S.small;have := S.br; have := S.room;omega)

def fuel (y : Nat) := (16*S.m-loss (pick y)-(y+3*S.J)-3*(S.H+S.B)-12-12*((S.r-S.B)/2))/12

theorem account (c : Scale S) {y : Nat} (hy : y%12=2) (big : y+100000 < S.m) :
    S.fuel y%2 = 0 ∧ 4*S.fuel y ≤ 8*S.m ∧
      y+3*S.J+(3*S.gap1+6)+12*((S.r-S.B)/2)+12*S.fuel y+3*S.r+6 =
      16*S.m-loss (pick y) := by
  have ht := c.mod24
  have hq := loss_mod hy
  have ha : loss (pick y) ≤ 27914 := by unfold loss; split <;> decide
  have := S.small
  have := S.b8
  have := S.r8
  have := S.h8
  have := S.br
  have := S.room
  have := S.j_eq
  unfold fuel gap1
  unfold m at *
  omega

def tune (c : Scale S) {pre : List Bool} (hy : value false pre % 12=2)
    (big : value false pre+100000 < S.m) :
    {x : List Bool // x.length = S.r-S.B ∧
      value false (pre ++ slice (S.banner x) S.B (S.m-S.B)) =
        16*S.m-loss (pick (value false pre))} := by
  let y := value false pre
  have yv : Valid y := valid_read (v:=2) (by unfold Valid; decide) pre
  change y%12=2 at hy
  have := S.b8
  have := S.r8
  have := S.h8
  have := S.br
  have := S.room
  have := S.j_eq
  obtain ⟨fu,bd,eq⟩ := S.account c hy big
  obtain ⟨room,width⟩ := c.wide
  obtain ⟨x,hx,hit⟩ := bridge (j:=c.j) (v:=y+3*S.J) rfl (by omega) (by omega)
    (by omega) fu room (Nat.le_trans bd width)
  have hx' : x.length = S.r-S.B := by omega
  refine ⟨x,hx',?_⟩
  have gap := hit (3*S.gap1+6) (by unfold gap1;omega)
  have vy : Valid (y+3*S.J) := by rw [← read_ones];exact valid_read yv _
  have vx := valid_read vy x
  have ex := read_even vy (by omega) x (by omega)
  rw [S.banner_all _ hx']
  simp only [value,read_cat,read_ones]
  change read (read (read (read (y+3*S.J) x) (Shape.gap S.gap1)) x) (Shape.gap S.r) = _
  rw [read_gap vx ex (by unfold gap1;omega), Nat.add_assoc (read _ _) _ 6, gap]
  have valid : Valid (y+3*S.J+(3*S.gap1+6)+12*((S.r-S.B)/2)+12*S.fuel y) := by
    have : 0 < S.gap1 := by unfold gap1;omega
    unfold Valid; omega
  rw [read_gap valid (by unfold gap1; omega) (by omega)]
  exact eq

end Shape
end Tag7
