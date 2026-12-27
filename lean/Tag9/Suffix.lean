module

public import Tag9.Cleanup

@[expose] public section

namespace Tag9
open Nine Nine.Letter

variable {α : Type} {B : Board α} {t : Int} {i : Nat} {w : Word} {x : File α}

def Alternates (B : Board α) (t : Int) : Bool → List α → Prop
  | p, [] => p = true
  | p, j::js => lane B.g t p (B.gap j) = true ∧ Alternates B t (!p) js

theorem alternating [DecidableEq α] {xs : List α} (nd : xs.Nodup)
    (even : xs.length%2 = 0)
    (signals : ∀ j ∈ xs, lane B.g t true (B.gap j) = decide (pos j xs % 2 = 0)) :
    Alternates B t true xs := by
  suffices aux : ∀ p, (p = true ↔ xs.length%2 = 0) →
      (∀ j ∈ xs, lane B.g t p (B.gap j) = decide (pos j xs % 2 = 0)) →
        Alternates B t p xs from aux true (by simp [even]) signals
  clear signals even
  induction xs with
  | nil => exact fun _ hp _ => hp.mpr rfl
  | cons j js ih =>
    intro p hp h
    rw [List.nodup_cons] at nd
    simp only [List.length_cons] at hp
    refine ⟨by simpa [pos] using h j (by simp),ih nd.2 _ ?_ ?_⟩
    · cases p <;> simp at hp ⊢ <;> omega
    · intro k hk
      have ne : k ≠ j := by intro e; subst k; exact nd.1 hk
      have he := h k (by simp [hk])
      simp only [pos_cons,ne,↓reduceIte] at he
      rw [show lane B.g t (!p) (B.gap k) = !(lane B.g t p (B.gap k)) by
        unfold lane; cases p <;> cases mask B.g t (B.gap k) <;> rfl,he]
      by_cases hz : pos k js%2=0
      · simp [hz,show (pos k js+1)%2=1 by omega]
      · simp [hz,show (pos k js+1)%2=0 by omega]

-- In A each auxiliary register emits a singleton. In B each singleton
-- consumes a lane switch, leaving only residues in the suffix.
theorem discard {xs : List α} {p : Bool}
    (layout : Layout B.g t B.len i (B.regs x xs) w)
    (lt : i < B.len) (odd : i%2=1)
    (ones : ∀ j ∈ xs, x j = 1)
    (first : ∀ j ∈ xs, lane B.g t true (B.gap j) = true)
    (second : Alternates B (t+1) p xs) :
    ∃ mid s, Ash (B.len-i) s ∧
      Triple (lane B.g t true i) true true w true true true mid ∧
      Triple (lane B.g (t+1) p i) true false mid true true false s ∧
      exitBit (lane B.g (t+1+1) true i) s = true := by
  induction xs generalizing w i p with
  | nil =>
    change p = true at second
    subst p
    cases layout with
    | done ch =>
      obtain ⟨_,h,tr⟩ := ch.live true true rfl
      obtain ⟨_,ash,tr2,par⟩ := h.wipe
      specialize par true
      rw [B.last] at tr tr2 par
      exact ⟨_,_,ash,tr,tr2,par⟩
  | cons j js ih =>
    cases layout with
    | @more _ _ _ c _ _ ch tail =>
      obtain ⟨_,h,tr⟩ := ch.live true true rfl
      obtain ⟨_,ash,tr2,par⟩ := h.destroy_odd p odd (B.odd j)
      obtain ⟨m,s,ash',ta,tb,par'⟩ := ih tail (B.small j) (B.odd j)
        (fun k hk => ones k (by simp [hk])) (fun k hk => first k (by simp [hk])) second.2
      have qa : Triple (lane B.g t true (B.gap j)) true true (block (x j))
          (lane B.g t true (B.gap j)) true true [b] := by
        rw [first j (by simp),ones j (by simp)]
        exact ⟨rfl,rfl,rfl,rfl⟩
      have qb : Triple (lane B.g (t+1) p (B.gap j)) true false [b]
          (lane B.g (t+1) (!p) (B.gap j)) true false [] := by
        rw [show lane B.g (t+1) (!p) (B.gap j) = !(lane B.g (t+1) p (B.gap j)) by
          unfold lane; cases p <;> cases mask B.g (t+1) (B.gap j) <;> rfl,second.1]
        exact ⟨rfl,rfl,rfl,rfl⟩
      have le : i ≤ B.gap j := by
        suffices ∀ {a b s}, Chain B.g t a b s → a ≤ b from this ch
        intro a b s h1; induction h1 <;> omega
      have := B.small j
      rw [show B.len-i = B.gap j-i+(B.len-B.gap j) by omega]
      exact ⟨_,_,ash.cat ash',tr.cat (qa.cat ta),tr2.cat (qb.cat tb),
        by rw [exit_append,par,par']⟩
end Tag9
