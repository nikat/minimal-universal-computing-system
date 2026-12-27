module

public import Tag7.FinalBand

@[expose] public section
namespace Tag7

/-- Place N rows on a tuned stream. The last row has at least one
complete band behind it in the short block. -/
structure Setup where
  b : Block
  T : b.Tuning
  N : Nat
  size : 4 ≤ N
  even : N%2=0
  fit : gap N < b.B
  identity : b.f = flags N

namespace Setup
variable (P : Setup)

def device : Device where
  L := P.T.S.L
  N := P.N
  size := P.size
  even := P.even
  long := by
    have hb := P.T.S.largeB
    rw [P.T.len] at hb
    have := P.fit; unfold Shape.L;omega
  par := by
    have := P.T.S.aligned
    unfold Shape.L odd; rw [decide_eq_false (by omega)]
  g := P.T.g
  closed := P.T.closed

def t := P.b.now-1
def a := age P.T.g P.b.now
def q := primary P.T.g P.t
def nextQ := landing P.a P.b.f
def pad := P.device.idle.pad P.t
def k := P.T.c.k

theorem entry (i : Nat) (hi : i ≤ 3073) : P.a i = Slot.witness i :=
  P.T.realized.first i hi

theorem instant (i : Nat) (hi : i ≤ 3073) : P.device.g (P.b.now-i) = Slot.witness i :=
  P.entry i hi

theorem quiet : P.device.g P.t = false := (P.instant 1 (by decide)).trans mirror_start.2.1
theorem previous : P.device.g (P.t-1) = true := by
  rw [t,show P.b.now-1-1=P.b.now-↑(2:Nat) by omega]
  exact (P.instant 2 (by decide)).trans mirror_start.2.2.1
theorem earlier : P.device.g (P.t-1-1) = true := by
  rw [t,show P.b.now-1-1-1=P.b.now-↑(3:Nat) by omega]
  exact (P.instant 3 (by decide)).trans mirror_start.2.2.2

set_option maxRecDepth 8192 in
theorem at_gap : P.q (gap 0) = false := by
  have hh := (starts P.T.realized.first).2
  have eq : (fun j => age P.T.g P.b.now (j+1)) = age P.T.g P.t := by
    funext j; unfold t age;apply congrArg P.T.g;omega
  rw [eq,age_pas] at hh
  have hz : P.T.g P.t = false := P.quiet
  rw [q,primary,Tag9.mask,hz,show gap 0+1=3072 by rfl,hh,gap_sign]
  rfl

theorem at_end : P.q P.device.L = false := (P.device.last P.t).trans P.quiet

theorem next_start : P.nextQ (gap 0) = false := by
  have h : pas P.a 3072=true := (starts P.T.realized.first).1
  rw [nextQ,landing,rightBit,show gap 0+1=3072 by rfl,h]; rfl

theorem next_end : P.nextQ P.device.L = false := by
  have h : pas P.a (P.device.L+1)=true := P.T.realized.clock
  have hl : P.b.B ≤ 4*((P.device.L+1)/4) := by
    have := P.T.S.largeB;rw [P.T.len] at this
    change P.b.B ≤ 4*((P.T.S.m+510+1)/4);omega
  rw [nextQ,landing,rightBit,h,P.b.cleared _ hl];simp

theorem before :
    ∃ w, Triple true false true (band P.pad 0 (gap 0))
        false true false w ∧ Spine true w (collapsed P.a) false := by
  have hz : P.T.g P.t=false := P.quiet
  have ha : (fun j => P.a (j+1)) = age P.T.g P.t := by
    funext j;unfold a t age;apply congrArg P.T.g;omega
  obtain ⟨w,tr,sp⟩ := sunset P.q (pas (fun j => P.a (j+1))) P.pad (i:=0) (j:=gap 0)
    (by omega) (fun i _ _ => primary_flow P.T.g P.t i) (fun i _ _ => by
      rw [q,primary,hz,ha,age_pas,Bool.false_xor];rfl)
  have eq : P.q 0=true := (primary_first _ _).trans P.previous
  rw [eq,P.at_gap,gap_odd] at tr
  rw [gap_odd] at sp
  have hd : dusk (pas (fun j => P.a (j+1))) 0 (gap 0 - 0) = collapsed P.a := by
    unfold dusk collapsed shortened; rw [List.range_eq_range']; rfl
  rw [hd] at sp
  exact ⟨w,tr,sp⟩

theorem band (x : Bool) {i j} (hi : 0<i) (lt : i<j)
    (state : ∀ k, i≤k → k<j → P.b.f ((k+1)/4) = x) :
    ∃ w, Triple (P.q i ^^ x) (!odd i) (!odd i) (Tag7.band P.pad i j)
         (P.q j ^^ x) (!odd j) (!odd j) w ∧
       Spine (P.nextQ i) w (shell P.a P.b.f i j) (P.nextQ j) := by
  have h := P.device.final_band _ P.quiet P.b.f x hi lt state
  rw [show P.t+1=P.b.now by unfold t;omega] at h
  exact h
end Setup
end Tag7
