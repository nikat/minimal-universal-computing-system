module

public import Tag7.Data

@[expose] public section

namespace Tag7
open Seven Seven.Letter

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

theorem Early.of_long {q w} (big : 14 < (F q w).length) : Early q w := by
  have ne : w ≠ [] := by intro eq; simp [eq,F] at big
  intro h
  have small (i : Bool) (x : Letter) : (F i [x]).length ≤ 14 := by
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

end Tag7
