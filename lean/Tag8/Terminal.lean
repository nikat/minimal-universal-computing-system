module

public import Tag8.Destroy

@[expose] public section

namespace Tag8
open Eight Eight.Letter

theorem Residue.finish {v : Word} {H : Nat}
    (res : Residue false true v (bs (2^(4+8*H+1)))) :
    Walk quietWord v [b] := by
  have no : D ∉ F false v := avoids G D (by intro c;cases c <;> decide) v false res.second
  have big : 12 < (F false v).length := by
    rw [res.result,bs,List.length_replicate]
    exact Nat.lt_of_lt_of_le (by decide : 12 < 2^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have run := (sweep (noMarker res.first no) (Early.of_long big)).walk
  rw [res.parity,res.result] at run
  have eq (n) : cut true (bs n) = bs (n-1) := by cases n <;> rfl
  rw [eq] at run
  exact run.trans (exhaustion _).1

variable {α : Type} [DecidableEq α]

/-- The unique report, the destructive command, the last residue sweep,
and the complete halving tail on literal words. -/
theorem terminal (B : Device (Copy α)) (U : Bank α) (keys : B.keys = U.keys)
    (aligned : ∀ i, B.gap (i,false)%2 = B.gap (i,true)%2) (l m n : Line)
    (ha : ∀ i, (m i ^^ m (i+1)) = l i) (hb : ∀ i, (n i ^^ n (i+1)) = m i)
    (leftA : l 0 = false) (leftB : m 0 = false) (leftC : n 0 = true)
    (rightA : l B.L = false) (rightB : m B.L = false) (rightC : n B.L = false)
    (a : ∀ j, l (B.gap j) = false) (b : ∀ j, m (B.gap j) = j.2)
    (c : ∀ r, n (B.gap (U.out,r)) = false) (H : Nat) :
    Reports (cut true (B.queue l 2 (U.target H))) (answer H) := by
  have pos (i) : 0 < U.target H i := by unfold Bank.target;split <;> omega
  let f := middle B.gap l true (U.target H)
  have single (j) (hj : j ∈ twins U.others) : f j = [Letter.b] := by
    have ne : j.1 ≠ U.out := fun e => U.out_free (e ▸ (in_twins j _).mp hj)
    simp only [f,middle,Bank.target,ite_eq_right ne,a];rfl
  have output (c') : f (U.out,c') = F true (block (4+8*H+2)) := by
    simp [f,middle,Bank.target,a,shift,show 7+8*H-1 = 4+8*H+2 by omega]
  have tr := finalA ha B.ordered (Nat.zero_le _) (U.target H) pos a
  rw [leftA,rightA,Bool.xor_false] at tr
  let a0 : Triple true true true (block 2) true true true [Letter.b,Letter.b] :=
    ⟨rfl,rfl,rfl,rfl⟩
  let b0 : Triple true true true [Letter.b,Letter.b] true true false [] :=
    ⟨rfl,rfl,rfl,rfl⟩
  let n' : Line := fun i => !(n i)
  have flow (i) : (n' i ^^ n' (i+1)) = m i := by
    rw [← hb];unfold n'; cases n i <;> cases n (i+1) <;> rfl
  have ord := B.ordered
  rw [keys] at ord
  obtain ⟨v,tv,res⟩ := destroy flow aligned b U.out U.others ord f single (4+8*H)
    output (fun j => by simp [n',c])
  change Triple (true ^^ m 0) true false (body B.L B.gap m f 0 U.keys)
    (true ^^ m B.L) true false v at tv
  rw [← keys,leftB,rightB,Bool.xor_false] at tv
  have resid : Residue false true v (bs (2^(4+8*H+1))) := by
    simpa only [n',leftC,rightC,Bool.not_true,Bool.not_false] using res
  let j := (U.out,false)
  have run := B.realize j (K:=2) (x:=U.target H) (l:=l) (m:=m)
    (mid:=f) (t:=[Letter.b,Letter.b]) (out:=v) (by decide)
    (fun _ => midContains _ _) (.inr (.inl ⟨_,rfl⟩)) (.inl resid.first)
    (a0.cat tr) (b0.cat tv)
  obtain ⟨w,st,path⟩ := run
  exact ⟨_,w,.refl _,readout U B keys l H,st,path.trans resid.finish⟩

namespace Clock

/-- Just four rows of lane information suffice to justify the last pair. -/
structure Last (B : Clock α) (U : Bank α) (t : Nat) : Prop where
  front : B.pre t = true
  controls : B.control t = (true,true)
  first : ∀ j, B.sign j t = true
  middle : ∀ j, Tag9.mask B.g (time t+1) (B.gap j) = j.2
  low : (B.control (t+1)).1 = false
  output : ∀ r, B.sign (U.out,r) (t+1) = false

theorem Last.reports {B : Clock α} {U : Bank α} {t : Nat} (h : B.Last U t)
    (keys : B.keys = U.keys) {H r m : Nat} (packed : H+2 = 2^r*(2*m+1)) :
    Reports (B.idle.word t false 2 (U.target H)) r := by
  have first := h.first
  have last := h.output
  have a : B.g (time t) = true := congrArg Prod.fst h.controls
  have b : B.g (time t+1) = true := congrArg Prod.snd h.controls
  have c : B.g (time (t+1)) = false := h.low
  have ht : time (t+1) = time t+1+1 := by unfold time;omega
  have prev : B.g (time t-1) = true := h.front
  unfold Motion.word
  rw [h.front,Bool.xor_false,← answer_packed packed]
  apply terminal B.toDevice U keys (fun i => by rw [B.odd,B.odd])
    (Tag9.mask B.g (time t)) (Tag9.mask B.g (time t+1))
    (Tag9.mask B.g (time (t+1))) (ideal_step _ _) (by rw [ht];exact ideal_step _ _)
    _ _ _ (B.closed _) (B.closed _) (B.closed _) _ h.middle _ H
  · simp [Tag9.mask,Tag9.differences,Tag9.delta,a,prev]
  · simp [Tag9.mask,Tag9.differences,Tag9.delta,a,b]
  · simp [Tag9.mask,Tag9.differences,Tag9.delta,c,
      show time (t+1)-1 = time t+1 by omega,b]
  · intro j
    simpa [sign,a] using first j
  · intro r
    simpa [sign,c] using last r

end Clock
end Tag8
