module

public import Tag8.Sweep

@[expose] public section

namespace Tag8
open Eight Eight.Letter

-- After the first one or five deletions of A, an emitted b protects
-- the rest of the sweep. Before it appears, the marker already differs.
theorem trigger_move (n : Nat) (r : Word) (u : Bool) :
    let w := tiles (n+2) ++ r
    Move quietWord (cut u w) (cut (exitBit u w) (F u w)) := by
  intro w
  cases u with
  | false =>
    have h := pending ([a,e,a,e,a,e,z,a] ++ (tiles (n+1) ++ r)) [b]
      (by decide) (.inl ⟨b,by simp,rfl⟩)
    exact ⟨_,rfl,h⟩
  | true =>
    have h := pending (cut true (tiles (n+1) ++ r)) [b] (by decide) (.inl ⟨b,by simp,rfl⟩)
    refine ⟨_,rfl,.push (mismatch 5 ?_) rfl (.push (mismatch 3 ?_) rfl
      (.push (mismatch 1 ?_) rfl (.push (mismatch 0 ?_) rfl ?_)))⟩
    all_goals try exact fun h => nomatch h
    simpa [w,cut,tiles,W,prod,F,exitBit] using h

theorem trigger_quiet {K : Nat} (hk : 2 < K) (r : Word) (u : Bool) :
    quietWord (cut u (block K ++ r)) := by
  have len := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ K from hk)
  obtain ⟨n,h⟩ : ∃ n, 2^K = n+5 := ⟨2^K-5,by omega⟩
  rw [block,h]
  cases u
  · exact mismatch 0 (fun h => nomatch h)
  · exact mismatch 39 (fun h => nomatch h)

theorem triggered {K : Nat} (hk : 0 < K) (r : Word) (u : Bool) :
    let w := block K ++ r
    Move quietWord (cut u w) (cut (exitBit u w) (F u w)) := by
  have len := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ K from hk)
  obtain ⟨n,h⟩ : ∃ n, 2^K = n+2 := ⟨2^K-2,by omega⟩
  rw [block,h]
  exact trigger_move n r u

-- The final cell ensures that the third sweep sees a G after all
-- occurrences of a in the old queue, even during destruction.
def Ends (w : Word) := ∃ r x, w = r ++ cell (bit x)

theorem Ends.guarded {w} (h : Ends w) (u p : Bool) : Screen (F p (F u w)) := by
  obtain ⟨r,x,rfl⟩ := h
  rw [splitF,splitF p]
  apply screen_end
  all_goals
    generalize exitBit u r = i
    generalize exitBit p (F u r) = j
    cases i <;> cases j <;> cases x <;> decide

/-- The final clock cell emits early on all three sweeps, even when wiped. -/
theorem Ends.emits {w} (h : Ends w) (u p k : Bool) :
    Early u w ∧ Early p (F u w) ∧ Early k (F p (F u w)) := by
  obtain ⟨r,x,rfl⟩ := h
  rw [splitF,splitF p]
  refine ⟨Early.prepend _ ?_,Early.prepend _ ?_,Early.prepend _ ?_⟩
  all_goals
    generalize exitBit u r = i
    generalize exitBit p (F u r) = j
    generalize exitBit k (F p (F u r)) = t
    unfold Early
    cases i <;> cases j <;> cases x <;> cases t <;> decide

def Clean (w : Word) := d ∉ w ∧ G ∉ w

theorem Clean.next {w} (h : Clean w) (u p k : Bool) : Clean (F k (F p (F u w))) := by
  refine ⟨avoids D d ?_ _ k (avoids G D ?_ _ p (avoids d G ?_ _ u h.1)),
    avoids d G ?_ _ k (avoids D d ?_ _ p (avoids G D ?_ _ u h.2))⟩
  all_goals intro c; cases c <;> decide

theorem physical {u p k w j out} (tr : Triple u p k w p k j out)
    (endCell : Ends w) (clean : Clean w) (start : Starts out)
    (fst : Move quietWord (cut u w) (cut (exitBit u w) (F u w))) :
    Move quietWord (cut u w) (cut j out) := by
  have h1 := avoids G D (by intro c;cases c <;> decide) w u clean.2
  have h2 := avoids G D (by intro c;cases c <;> decide) _ p
    (avoids d G (by intro c;cases c <;> decide) w u clean.1)
  rw [← tr.result] at start
  obtain ⟨_,early,late⟩ := endCell.emits u p k
  have s2 := sweep (noMarker h1 h2) early
  have s3 := sweep (third h2 (endCell.guarded u p) start) late
  rw [tr.c] at fst
  rw [tr.mid] at s2
  rw [tr.last,tr.result] at s3
  exact (fst.join s2.1 s2.2).join s3.1 s3.2

/-- The leading data tiles in B give b before any D. -/
theorem midStarts (p : Bool) (n : Nat) (r : Word) :
    Starts (F p (block n) ++ r) := by
  have := Nat.two_pow_pos n
  unfold block
  generalize 2^n = m at *
  cases m with
  | zero => omega
  | succ m =>
    rw [tiles,splitF]
    cases p <;> exact .inr (.inl ⟨_,rfl⟩)

theorem midContains (p : Bool) (n : Nat) : b ∈ F p (block n) := by
  have := Nat.two_pow_pos n
  unfold block
  generalize 2^n = m at *
  cases m with
  | zero => omega
  | succ m =>
    rw [tiles,splitF]
    exact List.mem_append_left _ (by cases p <;> decide)

theorem mid_masked {w r : Word} (has : b ∈ r) (h : Ends w) (p : Bool) :
    Masked p (w ++ r) := by
  apply overlap _ has
  obtain ⟨v,x,rfl⟩ := h
  rw [splitF]
  exact List.mem_append_right _ (by generalize exitBit p v = q; cases q <;> cases x <;> decide)

end Tag8
