module

public import Tag8.Data

@[expose] public section

namespace Tag8
open Eight Eight.Letter

/-- A proper remainder of the old word followed by the productions so far.
We allow cuts at both parities, which simplifies the checks inside a sweep. -/
def Masked (q : Bool) (w : Word) : Prop :=
  ∀ front rest, w = front ++ rest → rest ≠ [] → quietWord (rest ++ F q front)

/-- An emission before the last old letter supplies a partner if needed. -/
def Early (q : Bool) (w : Word) := F q w.dropLast ≠ []

theorem Early.prepend {q w} (r : Word) (h : Early (exitBit q r) w) :
    Early q (r ++ w) := by
  have ne : w ≠ [] := by intro eq; simp [eq,Early,F] at h
  unfold Early at *
  rw [List.dropLast_append_of_ne_nil ne,splitF]
  simp [h]

theorem Early.of_long {q w} (big : 12 < (F q w).length) : Early q w := by
  have ne : w ≠ [] := by intro eq; simp [eq,F] at big
  intro h
  have small (i : Bool) (x : Letter) : (F i [x]).length ≤ 12 := by
    cases i <;> cases x <;> decide
  have e := congrArg (F q) (List.dropLast_concat_getLast ne)
  rw [splitF,h,List.nil_append] at e
  exact Nat.not_lt_of_ge (small _ _) (by rwa [e])

theorem sweepAux (old acc : Word) (ready : acc ++ F false old.dropLast ≠ [])
    (ok : ∀ l r, old = l ++ r → r ≠ [] → quietWord (r ++ (acc ++ F false l))) :
    Walk quietWord (old ++ acc) (cut (exitBit false old) (acc ++ F false old)) ∧
      (old ≠ [] → Move quietWord (old ++ acc) (cut (exitBit false old) (acc ++ F false old))) := by
  have here (h : old ≠ []) : quietWord (old ++ acc) := by
    simpa [F] using ok [] old rfl h
  match old with
  | [] => exact ⟨by simpa [F,cut,exitBit] using (Walk.refl acc : Walk quietWord acc acc),by simp⟩
  | [x] =>
    cases acc with
    | nil => exact (ready rfl).elim
    | cons c r =>
      exact ⟨.push (here (by simp)) rfl (.refl _),fun _ => ⟨_,rfl,.refl _⟩⟩
  | x::s::r =>
    have restWalk := sweepAux r (acc ++ prod x)
      (by cases r <;> simpa [F,List.append_assoc] using ready) (by
        intro l rest eq nz
        simpa only [F,List.append_assoc] using
          ok (x::s::l) rest (by simp [eq]) nz)
    have go : Move quietWord ((x::s::r) ++ acc)
        (cut (exitBit false (x::s::r)) (acc ++ F false (x::s::r))) := by
      refine ⟨(r ++ acc) ++ prod x,rfl,?_⟩
      simpa only [exitBit,Bool.not_false,Bool.not_true,F,List.append_assoc] using restWalk.1
    exact ⟨Goes.walk ⟨here (by simp),go⟩,fun _ => go⟩

theorem sweep {q : Bool} {w : Word} (h : Masked q w) (early : Early q w) :
    Goes (cut q w) (cut (exitBit q w) (F q w)) := by
  have aux (v : Word) (hv : Masked false v) (ok : Early false v) :
      Goes v (cut (exitBit false v) (F false v)) := by
    have nz : v ≠ [] := by intro eq; simp [eq,Early,F] at ok
    have hh := sweepAux v [] ok (fun l r eq ne => hv l r eq ne)
    exact ⟨by simpa [F] using hv [] v rfl nz,by simpa using hh.2 nz⟩
  cases q with
  | false => exact aux _ h early
  | true =>
    cases w with
    | nil => exact (early rfl).elim
    | cons x r =>
      simp only [F,cut,exitBit,↓reduceIte,List.tail_cons,Bool.not_true]
      apply aux r _ (by
        cases r with
        | nil => exact (early rfl).elim
        | cons => simpa only [Early,List.dropLast_cons_cons,F] using early)
      intro l v eq ne
      simpa [F] using h (x::l) _ (by simp [eq]) ne

theorem noMarker {q w} (old : D ∉ w) (new : D ∉ F q w) : Masked q w := by
  rintro l r rfl _
  rw [splitF] at new
  exact plain (by simp only [List.mem_append,not_or] at *; exact ⟨old.2,new.1⟩)

-- In sweep one of B, a later data block still carries b until an earlier
-- cell has emitted d. Both inhibit the decoder.
theorem overlap {q : Bool} {x r : Word} (left : d ∈ F q x) (right : b ∈ r) :
    Masked q (x ++ r) := by
  intro l s eq _
  rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,_⟩ | ⟨u,_,rfl⟩
  · rw [splitF]
    exact hidden (List.mem_append_right _ (List.mem_append_left _ left)) rfl
  · exact hidden (List.mem_append_left _ (List.mem_append_right _ right)) rfl

/-- At the second image of the clock, every a is followed by some G. -/
def Screen (w : Word) := ∀ l r, w = l ++ r → G ∉ r → a ∉ r

theorem screen_end {w r : Word} (hg : G ∈ r) (ha : a ∉ r) : Screen (w ++ r) := by
  intro l s eq no
  rcases List.append_eq_append_iff.mp eq with ⟨u,_,rfl⟩ | ⟨u,_,rfl⟩
  · exact fun bad => ha (List.mem_append_right _ bad)
  · exact (no (List.mem_append_right _ hg)).elim

def Starts (w : Word) := D ∉ w ∨ (∃ r, w = b::r) ∨ ∃ r, w = W ++ r

theorem starts_old {w r : Word} (h : Starts w) (old : D ∉ r) (fresh : a ∉ r)
    (ne : r ≠ []) : quietWord (r ++ w) := by
  rcases h with none | ⟨v,rfl⟩ | ⟨v,rfl⟩
  · exact plain (by simp [old,none])
  · exact hidden (List.mem_append_right _ (List.mem_cons_self ..)) rfl
  · rcases r with _|⟨c,_|⟨f,t⟩⟩
    · contradiction
    · exact mismatch 7 (fun h => nomatch h)
    · have hf : f ≠ a := fun e' => fresh (by simp [e'])
      exact mismatch 1 (fun h => hf (Option.some.inj h))

theorem starts_of_prefix {x w : Word} (h : Starts w) (hp : List.IsPrefix x w) : Starts x := by
  rcases h with h | ⟨r,rfl⟩ | ⟨r,rfl⟩
  · exact .inl fun hm => h (hp.mem hm)
  · cases List.prefix_or_prefix_of_prefix hp (List.prefix_append [b] r) with
    | inl sub => exact .inl fun hm => (by decide : D ∉ [b]) (sub.mem hm)
    | inr sub => obtain ⟨s,rfl⟩ := sub; exact .inr (.inl ⟨s,rfl⟩)
  · cases List.prefix_or_prefix_of_prefix hp (List.prefix_append W r) with
    | inl sub => exact .inl fun hm => (by decide : D ∉ W) (sub.mem hm)
    | inr sub => obtain ⟨s,rfl⟩ := sub; exact .inr (.inr ⟨s,rfl⟩)

theorem third {q w} (old : D ∉ w) (guarded : Screen w) (start : Starts (F q w)) :
    Masked q w := by
  intro l r eq ne
  by_cases hg : G ∈ r
  · exact hidden (List.mem_append_left _ hg) rfl
  have hp : List.IsPrefix (F q l) (F q w) := by rw [eq,splitF]; exact List.prefix_append ..
  exact starts_old (starts_of_prefix start hp)
    (fun hm => old (eq ▸ List.mem_append_right _ hm)) (guarded _ _ eq hg) ne

end Tag8
