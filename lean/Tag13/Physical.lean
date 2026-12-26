import Tag13.Blocks

namespace Tag13
open Sym

def Front (w : Word) := ∃ x y' r, w = dCell x ++ (dCell y' ++ r)
def Back (w : Word) := ∃ r x n, w = r ++ (iCell x ++ counter n)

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

theorem back_ends {w} (h : Back w) (u p : Bool) :
    Ends (F u w) ∧ Ends (F p (F u w)) := by
  obtain ⟨r,x,n,rfl⟩ := h
  rw [splitF,splitF,splitF,splitF]
  refine ⟨((counter_ends n _ p).1.add _).add _, Ends.add _ ?_⟩
  generalize exitBit u r = j
  generalize exitBit p (F u r) = l
  rcases (counter_ends n (exitBit j (iCell x)) (exitBit l (F j (iCell x)))).2 with f | f
  · rw [f,List.append_nil]
    have base (l' : Bool) : Ends (F l' [i,z,i,i]) := by
      cases l'
      · exact ⟨[H],H,rfl,rfl⟩
      · exact ⟨[e],H,rfl,rfl⟩
    have extra : Ends (F l [y,y,y,y,i,z,i,i]) := by
      change Ends (F l ([y,y,y,y] ++ [i,z,i,i]))
      rw [splitF]
      exact (base _).add _
    cases x <;> cases j <;> first | exact base _ | exact extra
  · exact f.add _

theorem second (p : Bool) (r : Word) (h : Ends ([d,z,d,d] ++ r)) :
    Hidden (cut p ([d,z,d,d] ++ r)) ∧
    Move Hidden (cut p ([d,z,d,d] ++ r))
      (cut (exitBit p ([d,z,d,d] ++ r)) (F p ([d,z,d,d] ++ r))) := by
  cases p
  · exact ⟨h.hidden, start (.inl (by decide)) (.inr h)⟩
  · have f := h.tail (by simp)
    exact ⟨f.hidden, start (.inl (by decide)) (.inr f)⟩

theorem third (k : Bool) (s : Sym) (r : Word)
    (ne : r ≠ []) (h : Ends (s::G::r)) (ev : exitBit k (s::G::r) = k) :
    Hidden (cut k (s::G::r)) ∧
    Move Hidden (cut k (s::G::r)) (cut k (F k (s::G::r))) := by
  cases k
  · refine ⟨h.hidden, ?_⟩
    exact by simpa only [ev] using (start (.inr (show exitBit false r = false from ev)) (.inr h))
  · have f := h.tail (by simp)
    cases r with
    | nil => contradiction
    | cons _ _ =>
      refine ⟨f.hidden, ?_⟩
      have h' := start (.inl (by decide)) (.inr f)
      change exitBit false (G :: _) = true at ev
      rw [ev] at h'
      exact h'

theorem twoD (u : Bool) {w} (h : Front w) :
    ∃ r, F u w = [d,z,d,d] ++ r ∧ (∀ p, F p r ≠ []) := by
  obtain ⟨x,y',r,rfl⟩ := h
  rw [splitF,splitF]
  have one (s q : Bool) : ∃ r', F q (dCell s) = [d,z,d,d] ++ r' := by
    cases s <;> cases q
    · exact ⟨[],rfl⟩
    · exact ⟨[y,y,y,y],rfl⟩
    · exact ⟨[],rfl⟩
    · exact ⟨[y,y,y,y],rfl⟩
  obtain ⟨v',hv⟩ := one x u
  obtain ⟨t',ht⟩ := one y' (exitBit u (dCell x))
  rw [hv,ht,List.append_assoc]
  refine ⟨_,rfl,fun p => ?_⟩
  have hn (q : Bool) : F q [d,z,d,d] ≠ [] := by cases q <;> decide
  simp [splitF,hn]
  intro _
  cases exitBit p v' <;> simp [F,prod]

theorem physical {u p k w out} (h : Triple u p k w p k out)
    (a1 : Front w) (a2 : Back w) : Move Hidden (cut u w) (cut k out) := by
  have hc : Move Hidden (cut u w) (cut p (F u w)) := by
    rw [← h.c]
    obtain ⟨x,y',r,hw⟩ := a1
    rw [hw]
    have aux (s : Sym) (xs : Word) := start (x:=D) (s:=s) (r:=xs)
      (.inl (by decide)) (.inl ⟨d,by simp [prod],rfl⟩)
    cases u <;> cases x <;> apply aux
  obtain ⟨hp,hk⟩ := back_ends a2 u p
  have he := h.last
  have hm := h.mid
  rw [← h.result]
  obtain ⟨r,hr,hn⟩ := twoD u a1
  rw [hr] at hc hp hk he hm ⊢
  have hs := second p r hp
  rw [hm] at hs
  have mid := hc.join hs.1 hs.2
  rw [splitF,show exitBit p [d,z,d,d] = p by cases p <;> rfl] at mid hk he ⊢
  have g : ∃ s, F p [d,z,d,d] = [s,G] := by
    cases p
    · exact ⟨G,rfl⟩
    · exact ⟨e,rfl⟩
  obtain ⟨s,hs'⟩ := g
  rw [hs'] at mid hk he ⊢
  have ht := third k s _ (hn p) hk he
  exact mid.join ht.1 ht.2

end Tag13
