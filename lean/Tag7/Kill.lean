module

public import Tag7.Silence

@[expose] public section
namespace Tag7.Setup
open Seven Seven.Letter

variable (P : Setup)

theorem left :
    ∃ v, Triple false false false (Tag7.band P.pad (gap 0) (gap 1))
      (P.q (gap 1)) false false v ∧
      Spine false v (shell P.a P.b.f (gap 0) (gap 1)) (P.nextQ (gap 1)) := by
  obtain ⟨v,tr,sp⟩ := P.band false (gap_pos 0) (j:=gap 1) (gap_lt (by decide))
    (fun k _ he => by rw [P.identity];exact flags_before _ (Nat.le_trans he (gap_le (by decide))))
  rw [gap_odd,gap_odd,Bool.xor_false,Bool.xor_false,P.at_gap] at tr
  rw [P.next_start] at sp
  exact ⟨v,tr,sp⟩

def remains (H : Nat) := rack P.device.L P.pad (residue H) 0 0 P.N

theorem kill (H : Nat) (aim : P.Aim) (guard : P.k ≤ H) :
    Walk quietWord (cut true (P.remains H)) [Letter.b] := by
  obtain ⟨l1,tr1,h1⟩ := P.before
  obtain ⟨l2,tr2,h2⟩ := P.left
  obtain ⟨r,tr3,h3⟩ := P.right aim H
  have helper : Triple false true false (residue H 0) false false false [] :=
    ⟨rfl,rfl,rfl,rfl⟩
  have transit := tr1.cat (helper.cat (tr2.cat ((finalPower H _).cat tr3)))
  have len := P.size
  have form : P.remains H = Tag7.band P.pad 0 (gap 0) ++
      (residue H 0 ++ (Tag7.band P.pad (gap 0) (gap 1) ++
      (residue H 1 ++ rack P.device.L P.pad (residue H) (gap 1) 2 (P.N-2)))) := by
    unfold remains
    conv => lhs; arg 6; rw [show P.N=P.N-2+2 by omega]
    rfl
  rw [← form,List.nil_append,← List.append_assoc,← List.append_assoc] at transit
  have clean : Clean (P.remains H) := rack_clean _ _ _ _ _ _ (fun j _ _ => (residue_ok _ j).2)
  have someCell : Contains (P.remains H) := by
    have hs : gap (0+P.N) < P.device.L := by rw [Nat.zero_add]; exact P.device.long
    obtain ⟨w,hw⟩ := rack_start P.pad (residue H) (gap_pos 0) hs
    exact ⟨[],w,hw⟩
  have silent : (scan 0 (P.remains H)).length < 3 :=
    oneRow (residue H) (fun j hj _ => other_residue _ _ hj) (residue_ok _ 0).1
  have go := through transit clean someCell silent
  have hl := h1.cat h2
  have cover := P.device.long
  change gap P.N<P.device.L at cover
  have hi := gap_lt (i:=1) (j:=P.N) (by omega)
  have low : 3072 ≤ gap 1+1 := by decide
  have pre : collapsed P.a ++ shell P.a P.b.f (gap 0) (gap 1) =
       segment P.a P.b.f (gap 1+1) := by
    rw [segment,shell,show gap 0+1=3072 by rfl,show gap 1-gap 0=gap 1+1-3072 by decide]
  rw [pre] at hl
  refine go.walk.trans (P.T.stop hl h3 (.tiles ?_) ?_ ?_)
  · unfold k at guard;omega
  · rw [shell, segment_cat _ _ (b:=gap 1+1) (c:=P.T.S.L+1) low (by change gap 1+1≤P.device.L+1;omega),
       Nat.add_sub_add_right]
    rfl
  · have := P.fit
    rw [segment_cat _ _ (b:=gap 1+1) (c:=P.b.B) low (by omega)]
    exact List.prefix_append ..

end Tag7.Setup
