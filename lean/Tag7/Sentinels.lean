module
public import Tag7.Setup

@[expose] public section
namespace Tag7
open Seven Seven.Letter

def residue (H : Nat) : Blocks
  | 0 => W
  | 1 => F false (block (4+4*H))
  | _+2 => [Letter.b]

namespace Setup
variable (P : Setup)

/-- First lanes on the data, before the changes caused by the
singletons. The other tests at the last window are used at t−1. -/
def Aim : Prop := ∀ j, 2 ≤ j → j<P.N → P.q (gap j) = !odd j

theorem sentinels (aim : P.Aim) (H j n : Nat) (hj : 2≤j) (len : j+1+n=P.N) :
    let w := residue H j ++ rack P.device.L P.pad (residue H) (gap j) (j+1) n
    ∃ v, Triple (P.q (gap j) ^^ odd j) false false w false true true v ∧
      Spine (P.nextQ (gap j)) v (shell P.a P.b.f (gap j) P.device.L) false := by
  intro w
  induction n generalizing j with
  | zero =>
    have rem : (!odd j) = false := by
      have := P.even
      simp [odd,show j%2=1 by omega]
    have last := P.band (!odd j) (gap_pos j) (j:=P.device.L)
      (Device.Motion.gap_inside (B:=P.device) (by change j<P.N;omega))
      (fun k hk _ => by
        rw [P.identity];exact flags_band hj (by omega) (by omega) (by intros;omega))
    obtain ⟨v,tr,sp⟩ := last
    rw [P.at_end,P.device.par,gap_odd,aim j hj (by omega),rem] at tr
    rw [P.next_end] at sp
    have eq : residue H j = [Letter.b] := by match j with | 0|1 => omega | _+2 => rfl
    dsimp only [w]
    rw [eq,aim j hj (by omega),Bool.not_xor_self]
    exact ⟨v, Triple.cat (show Triple true false false [Letter.b] false false false [] from
      ⟨rfl,rfl,rfl,rfl⟩) tr, sp⟩
  | succ n ih =>
    obtain ⟨v,tr,sp⟩ := P.band (!odd j) (gap_pos j) (j:=gap (j+1))
      (gap_lt (by omega)) (fun k hk he => by
        rw [P.identity];exact flags_band hj (by omega) (by omega) (by intros;omega))
    obtain ⟨v',tr',sp'⟩ := ih (j+1) (by omega) (by omega)
    rw [gap_odd,gap_odd,aim j hj (by omega),Bool.xor_self] at tr
    rw [odd_next] at tr'
    have eq : residue H j = [Letter.b] := by match j with | 0|1 => omega | _+2 => rfl
    dsimp only [w]
    rw [eq,aim j hj (by omega),Bool.not_xor_self,rack]
    have z := sp.cat sp'
    rw [shell_cat (gap_lt (show j<j+1 by omega) |> Nat.le_of_lt)
      (Device.Motion.gap_inside (B:=P.device) (by change j+1<P.N;omega) |> Nat.le_of_lt)] at z
    exact ⟨_, Triple.cat (show Triple true false false [Letter.b] false false false [] from
      ⟨rfl,rfl,rfl,rfl⟩) (tr.cat tr'), z⟩

theorem right (aim : P.Aim) (H : Nat) :
    ∃ v, Triple (P.q (gap 1)) false false
      (rack P.device.L P.pad (residue H) (gap 1) 2 (P.N-2)) false true true v ∧
      Spine (P.nextQ (gap 1)) v (shell P.a P.b.f (gap 1) P.device.L) false := by
  have := P.size
  obtain ⟨v,tr,sp⟩ := P.band false (gap_pos 1) (j:=gap 2) (gap_lt (by decide))
    (fun k _ he => by rw [P.identity];exact flags_before _ (by omega))
  obtain ⟨u,tr',sp'⟩ := P.sentinels aim H 2 (P.N-3) (by omega) (by omega)
  rw [gap_odd,gap_odd,Bool.xor_false,Bool.xor_false] at tr
  rw [show odd 2=false by rfl,Bool.xor_false] at tr'
  rw [show P.N-2=P.N-3+1 by omega,rack]
  have z := sp.cat sp'
  rw [shell_cat (gap_lt (show 1<2 by decide) |> Nat.le_of_lt)
      (Device.Motion.gap_inside (B:=P.device) (by change 2<P.N;omega) |> Nat.le_of_lt)] at z
  exact ⟨_,tr.cat tr',z⟩

end Setup
end Tag7
