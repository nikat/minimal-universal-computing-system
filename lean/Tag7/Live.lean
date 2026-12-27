module

public import Tag7.Motion

@[expose] public section
namespace Tag7.Device.Motion
open Seven Seven.Letter

variable {B : Device} (M : B.Motion)

theorem live_all (t : Int) (v w : Blocks)
    (data : ∀ j, j<B.N →
       Triple (M.front t (gap j)) (!M.p t) (!M.p t) (v j)
         (M.q t (gap j)) (!M.p t) (!M.p t) (w j)) :
    Triple (M.p (t-1)) (M.p t) (M.p t) (M.body t v)
      (M.p t) (M.p t) (M.p t) (M.body (t+1) w) := by
  have aux (i s n : Nat) (len : s+n=B.N) (lo : i<gap s)
      (prior : ∀ j, j<s → gap j≤i) :
      Triple (M.q t i) (M.p t ^^ odd i) (M.p t ^^ odd i) (rack B.L (M.pad t) v i s n)
        (M.p t) (M.p t) (M.p t) (rack B.L (M.pad (t+1)) w i s n) := by
    induction n generalizing i s with
    | zero =>
      rw [Nat.add_zero] at len
      subst s
      have h := M.live (t:=t) (Nat.lt_trans lo B.long) (fun j hj => .inl (prior _ hj))
      rw [M.endAt,B.par,Bool.xor_false] at h
      exact h
    | succ n ih =>
      have h := M.live (t:=t) lo (fun j _ => by
        rcases Nat.lt_or_ge j s with h|h
        · exact .inl (prior _ h)
        · exact .inr (gap_le h))
      have tail := ih (gap s) (s+1) (by omega) (gap_lt (by omega))
        (fun j hj => gap_le (by omega))
      rw [gap_odd,Bool.xor_true] at h tail
      exact h.cat ((data s (by omega)).cat tail)
  have r := aux 0 0 B.N (by omega) (gap_pos _) (by intros;omega)
  rw [M.origin,show odd 0=false by rfl,Bool.xor_false] at r
  exact r

theorem actual (t : Int) (v w : Blocks)
    (clean : ∀ j, j<B.N → Clean (v j))
    (data : ∀ j, j<B.N →
       Triple (M.front t (gap j)) (!M.p t) (!M.p t) (v j)
         (M.q t (gap j)) (!M.p t) (!M.p t) (w j)) :
    Move quietWord (cut (M.p (t-1)) (M.body t v)) (cut (M.p t) (M.body (t+1) w)) := by
  exact fromCell (M.live_all _ _ _ data)
    (rack_clean _ _ _ _ _ _ (fun j _ hj => clean j (by omega)))
    (rack_start _ _ (gap_pos 0) (by rw [Nat.zero_add];exact B.long))

end Tag7.Device.Motion
