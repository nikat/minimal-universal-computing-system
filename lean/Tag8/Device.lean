module

public import Tag8.Pair

@[expose] public section

namespace Tag8
open Eight Eight.Letter
open Tag9 (File)

structure Device (ι : Type) where
  L : Nat
  gap : ι → Nat
  keys : List ι
  full : ∀ i, i ∈ keys
  ordered : Ordered L gap 0 keys

namespace Device
variable {ι : Type} (B : Device ι)

def queue (l : Line) (K : Nat) (x : File ι) :=
  block K ++ body B.L B.gap l (input x) 0 B.keys

theorem quiet (l : Line) {K : Nat} (hk : 2 < K) (x : File ι) (u : Bool) :
    quietWord (cut u (B.queue l K x)) :=
  trigger_quiet hk _ u

theorem ends (j : ι) (l : Line) (data : ι → Word) (w : Word) :
    Ends (w ++ body B.L B.gap l data 0 B.keys) :=
  (body_end l data B.ordered (Nat.lt_trans (B.ordered.before j (B.full j))
    (B.ordered.below j (B.full j)))).prepend w

theorem protectedB (j : ι) (l : Line) (data : ι → Word) (w : Word)
    (has : ∀ i, b ∈ data i) (p : Bool) :
    Masked p (w ++ body B.L B.gap l data 0 B.keys) := by
  have := B.full j
  cases h : B.keys with
  | nil => simp [h] at this
  | cons i xs =>
    rw [body,← List.append_assoc]
    exact mid_masked (List.mem_append_left _ (has i))
      ((band_end _ (B.ordered.before i (by simp [h]))).prepend _) p

/-- Combine both commands and all intermediate tag steps. The initial
queue may itself be the reporting queue, so only the interior is silent. -/
theorem realize {l m : Line} {p s u v : Bool} {x : File ι} {mid : ι → Word}
    {K : Nat} {t out : Word} (j : ι) (hk : 0 < K)
    (mil : ∀ i, b ∈ mid i) (mt : Starts (t ++ body B.L B.gap m mid 0 B.keys))
    (atEnd : Starts out)
    (ha : Triple u p p (B.queue l K x) p p p (t ++ body B.L B.gap m mid 0 B.keys))
    (hb : Triple p s s (t ++ body B.L B.gap m mid 0 B.keys) s s v out) :
    Move quietWord (cut u (B.queue l K x)) (cut v out) := by
  have clean : Clean (B.queue l K x) := ((block_clear _).cat (body_clear _ _)).clean
  have hm := clean.next u p p
  rw [ha.result] at hm
  have a1 := physical ha (B.ends j ..) clean mt (triggered hk _ _)
  have endB := B.ends j m mid t
  have startB := sweep (B.protectedB j m mid t mil p) (endB.emits p s s).1
  exact a1.join startB.1 (physical hb endB hm atEnd startB.2)

variable [DecidableEq ι]

theorem move {l m n : Line} {K K' : Nat} {x z' : File ι} {p s hit : Bool}
    (j : ι) (rule : Rules B.L l m n p s (B.gap j) hit)
    (lastA : l B.L = false) (lastB : m B.L = false) (link : (s ^^ m 0) = p)
    (front : Valid false K (p ^^ l 0) p s) (front' : K' = next K (p ^^ l 0) p s)
    (ok : ∀ i, Valid (decide (i=j) && hit) (x i) (p ^^ l (B.gap i)) p s)
    (val : ∀ i, z' i = next (x i) (p ^^ l (B.gap i)) p s) :
    Move quietWord (cut (p ^^ l 0) (B.queue l K x)) (cut (s ^^ hit) (B.queue n K' z')) := by
  obtain ⟨a1,b1⟩ := simulate x z' B.ordered (Nat.zero_le _) rule (.inr (B.full j))
    (fun i _ => ok i) (fun i _ => val i)
  obtain ⟨a0,b0⟩ := pair (p ^^ l 0) p s (s ^^ m 0) s K front.first front.second front.legal
  have ne : shift (shift K (p ^^ l 0)) p ≠ 0 := fun h => Bool.noConfusion (front.atZero.mp h)
  rw [ite_eq_right ne,← show K' = shift (shift (shift K (p ^^ l 0)) p) s from front'] at b0
  have ht : 0 < B.gap j := B.ordered.before j (B.full j)
  have h0 : toggle (B.gap j) hit 0 = false := by simp [toggle,show B.gap j ≠ 0 by omega]
  rw [h0,Bool.xor_false] at b1
  have ha := a0.cat a1
  have hb := b0.cat b1
  rw [lastA,Bool.xor_false] at ha
  rw [lastB,Bool.xor_false,link] at hb
  refine B.realize j front.first (fun i => midContains _ _) (midStarts _ _ _) ?_ ha hb
  unfold queue block
  have := Nat.two_pow_pos K'
  generalize 2^K' = u at *
  cases u with
  | zero => omega
  | succ u =>
    rw [tiles,List.append_assoc]
    exact .inr (.inr ⟨_,rfl⟩)

end Device
end Tag8
