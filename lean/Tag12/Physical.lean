import Tag12.Blocks

namespace Tag12
open Sym

def Front (w : Word) := ∃ x r, w = dCell x ++ r
def Back (w : Word) := ∃ r n, w = r ++ counter n

theorem counter_ends (n : Nat) (u p : Bool) :
    Ends (F u (counter n)) ∧ (F p (F u (counter n)) = [] ∨ Ends (F p (F u (counter n)))) := by
  have p1 : ∀ m, Ends (F u (tiles (m+1))) := by
    intro m
    induction m with
    | zero =>
      cases u
      · exact ⟨[b,z,b,b,b,z,b],b,rfl,rfl⟩
      · exact ⟨[b,e],b,rfl,rfl⟩
    | succ m ih =>
      rw [tiles,splitF,show exitBit u W = u by cases u <;> rfl]
      exact ih.add _
  have p2 : ∀ m, F p (F u (tiles m)) = [] ∨ Ends (F p (F u (tiles m))) := by
    intro m
    induction m generalizing p with
    | zero => left; simp [tiles,F]
    | succ m ih =>
      rw [tiles,splitF,show exitBit u W = u by cases u <;> rfl,splitF]
      rcases ih (exitBit p (F u W)) with h | h
      · rw [h,List.append_nil]
        cases u <;> cases p
        · exact .inr ⟨[t,t,t],t,rfl,rfl⟩
        · exact .inr ⟨[e,t,e],t,rfl,rfl⟩
        · exact .inr ⟨[t],t,rfl,rfl⟩
        · exact .inl rfl
      · exact .inr (h.add _)
  refine ⟨?_,p2 _⟩
  unfold counter
  rw [← Nat.sub_add_cancel (Nat.two_pow_pos n)]
  exact p1 _

-- If the second projection of T vanishes, its first lane was true
-- and its second lane was true. A second tile would have emitted tt.
theorem counter_empty (n : Nat) (u p : Bool) (h : F p (F u (counter n)) = []) :
    exitBit u (counter n) = true ∧ exitBit p (F u (counter n)) = false := by
  unfold counter at *
  match he : 2^n with
  | 0 => have := Nat.two_pow_pos n; omega
  | 1 =>
    rw [he] at h
    cases u <;> cases p <;> first | contradiction | exact ⟨rfl,rfl⟩
  | m+2 =>
    rw [he,tiles,tiles,← List.append_assoc,splitF,splitF,List.append_eq_nil_iff] at h
    have hn := h.1
    cases u <;> cases p <;> contradiction

theorem back_ends {u p k w out} (h : Back w) (tr : Triple u p k w p k out) :
    Ends (F u w) ∧ (kill p k = false → Ends (F p (F u w))) := by
  obtain ⟨r,n,rfl⟩ := h
  rw [splitF,splitF]
  refine ⟨(counter_ends n _ p).1.add _, fun live => ?_⟩
  rcases (counter_ends n (exitBit u r) (exitBit p (F u r))).2 with f | f
  · obtain ⟨hp,hk⟩ := counter_empty _ _ _ f
    have c := tr.c
    have mid := tr.mid
    rw [exit_append,hp] at c
    rw [splitF,exit_append,hk] at mid
    rw [← c,← mid] at live
    contradiction
  · exact f.add _

-- Both possible starts of the second sweep produce a partner.
theorem second (p : Bool) (r : Word) (h : Ends (z::y::d::r)) :
    Hidden (cut p (z::y::d::r)) ∧
    Move Hidden (cut p (z::y::d::r))
      (cut (exitBit p (z::y::d::r)) (F p (z::y::d::r))) := by
  cases p
  · exact ⟨h.hidden, start (by decide) (.inr h)⟩
  · have f := h.tail (by simp)
    exact ⟨f.hidden, start (by decide) (.inr f)⟩

theorem first_two {u p k w out} (h : Triple u p k w p k out)
    (a1 : Front w) (a2 : Back w) :
    Move Hidden (cut u w) (cut k (F p (F u w))) := by
  have hc : Move Hidden (cut u w) (cut p (F u w)) := by
    rw [← h.c]
    obtain ⟨x,r,hw⟩ := a1
    rw [hw]
    have aux (s : Sym) (xs : Word) := start (x:=D) (s:=s) (r:=xs)
      (by decide) (.inl ⟨d,by simp [prod],rfl⟩)
    cases u <;> cases x <;> apply aux
  have hp := (back_ends a2 h).1
  have hm := h.mid
  have head : ∃ r, F u w = z::y::d::r := by
    obtain ⟨x,r,rfl⟩ := a1
    rw [splitF]
    cases x <;> cases u <;> exact ⟨_,rfl⟩
  obtain ⟨r,hr⟩ := head
  rw [hr] at hc hp hm ⊢
  have hs := second p r hp
  rw [hm] at hs
  exact hc.join hs.1 hs.2

-- A full D cell produces output before the last old symbol can need it.
theorem early_third {w} (front : Front w) (u p k : Bool) :
    Early (cut k (F p (F u w))) := by
  obtain ⟨x,r,rfl⟩ := front
  rw [splitF,splitF]
  have moveCut (v : Word) : cut k (F p (F u (dCell x)) ++ v) =
      cut k (F p (F u (dCell x))) ++ v := by
    cases x <;> cases u <;> cases p <;> cases k <;> rfl
  rw [moveCut]
  apply Early.append
  cases x <;> cases u <;> cases p <;> cases k <;>
    simp [cut,dCell,pad,prod,F,Early]

theorem physical {u p k w out} (h : Triple u p k w p k out)
    (a1 : Front w) (a2 : Back w) (live : kill p k = false) :
    Move Hidden (cut u w) (cut k out) := by
  obtain ⟨v,hv,walk⟩ := first_two h a1 a2
  refine ⟨v,hv,walk.trans ?_⟩
  have ends := (back_ends a2 h).2 live
  have ev := h.last
  rw [← h.result]
  have early := early_third a1 u p k
  generalize F p (F u w) = xs at *
  have mask : cut k xs ≠ [] → Ends (cut k xs) := by
    cases k
    · exact fun _ => ends
    · cases xs with
      | nil => simp [cut]
      | cons _ _ => exact ends.tail
  have eq : exitBit false (cut k xs) = k ∧ F false (cut k xs) = F k xs := by
    cases k <;> cases xs <;> first | exact ⟨ev,rfl⟩ | contradiction
  simpa only [eq.1,eq.2,List.append_nil,List.nil_append] using
    pending (cut k xs) [] (.inr (.inl early)) (.inr mask)

-- On erasure the last t need not exist. The second projection and
-- the entire third output contain no a, so neither does any mixed queue.
theorem no_data (xs acc : Word) (ev : exitBit false xs = false)
    (old : a ∉ xs) (new : a ∉ acc ++ F false xs) :
    Walk (fun w => a ∉ w) (xs ++ acc) (acc ++ F false xs) := by
  match xs with
  | [] => simp [F]; exact .refl _
  | [_] => contradiction
  | x::s::rest =>
    have ha : a ∉ acc := fun h => new (List.mem_append_left _ h)
    refine .push (by simpa only [List.mem_append,not_or] using And.intro old ha) rfl ?_
    change Walk _ ((rest ++ acc) ++ prod x) _
    rw [F,← List.append_assoc] at new
    have recStep := no_data rest (acc ++ prod x) ev
      (fun h => old (by simp [h])) new
    simpa only [F,List.append_assoc] using recStep

theorem no_a_second (w : Word) (u p : Bool) (clean : b ∉ w) :
    a ∉ F p (F u w) := by
  have avoids (x y' : Sym) (ok : ∀ c, c ≠ x → y' ∉ prod c) (xs : Word) (q : Bool)
      (hx : x ∉ xs) : y' ∉ F q xs := by
    induction xs generalizing q with
    | nil => simp [F]
    | cons s rest ih =>
      simp at hx
      rw [consF]
      have hs := ok s (Ne.symm hx.1)
      cases q <;> simp [hs,ih _ hx.2]
  apply avoids t a (by intro c; cases c <;> simp [prod])
  exact avoids b t (by intro c; cases c <;> simp [prod]) w u clean

end Tag12
