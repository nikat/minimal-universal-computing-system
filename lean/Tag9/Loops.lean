module

public import Tag9.While

@[expose] public section

namespace Tag9.While

variable {x y z : Store} {i : Nat} {a b c : Cmd}

theorem Exec.unique (h : Exec c x y) (e : Exec c x z) : y = z := by
  induction h generalizing z with
  | inc | dec => cases e; rfl
  | seq _ _ ih jh =>
    cases e with
    | seq first second =>
      cases ih first
      exact jh second
  | exit he =>
    cases e with
    | exit => rfl
    | more h => contradiction
  | more he _ _ ih jh =>
    cases e with
    | exit => contradiction
    | more _ first second =>
      cases ih first
      exact jh second

theorem Exec.parts (h : Exec (.seq a b) x z) : ∃ y, Exec a x y ∧ Exec b y z := by
  cases h with
  | seq h e => exact ⟨_,h,e⟩

/-- A finite prefix of completed iterations, allowing a further iteration. -/
inductive Rounds (i : Nat) (b : Cmd) (x : Store) : Store → Prop
  | nil : Rounds i b x x
  | step {s t : Store} : Rounds i b x s → s i ≠ 0 → Exec b s t → Rounds i b x t

theorem Rounds.follow (r : Rounds i b x y) (e : Exec (.loop i b) y z) :
    Exec (.loop i b) x z := by
  induction r with
  | nil => exact e
  | step _ h body ih => exact ih (.more h body e)

theorem Rounds.done (r : Rounds i b x y) (h : y i = 0) : Exec (.loop i b) x y :=
  r.follow (.exit h)

theorem Exec.rounds (e : Exec (.loop i b) x y) : Rounds i b x y ∧ y i = 0 := by
  suffices ∀ {c u v}, Exec c u v → c = .loop i b → Rounds i b x u →
      Rounds i b x v ∧ v i = 0 from this e rfl .nil
  intro c u v h
  induction h with
  | inc | dec | seq => intro eq; contradiction
  | exit he => intro heq r; cases heq; exact ⟨r,he⟩
  | more he body _ _ ih => intro heq r; cases heq; exact ih rfl (.step r he body)

def erase (i : Nat) := Cmd.loop i (.dec i)

theorem erased (i : Nat) (x : Store) : Exec (erase i) x (put x i 0) := by
  generalize h : x i = n
  induction n generalizing x with
  | zero =>
    have eq : put x i 0 = x := by
      funext j
      by_cases hj : j=i
      · subst j; simp [put,h]
      · simp [put,hj]
    rw [eq]
    exact .exit h
  | succ n ih =>
    refine .more (by omega) .dec ?_
    have run := ih (down x i) (by simp [down,put,h])
    have eq : put (down x i) i 0 = put x i 0 := by
      funext j
      by_cases hj : j=i <;> simp [put,down,hj]
    rwa [eq] at run

end Tag9.While
