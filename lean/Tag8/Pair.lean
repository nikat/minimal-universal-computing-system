module

public import Tag8.Line

@[expose] public section

namespace Tag8
open Eight

/-- A zero exponent is legal only at the third update, on lane zero.
That single tile changes the third lane downstream. -/
def low (n : Nat) (q p : Bool) := shift (shift n q) p
def next (n : Nat) (q p s : Bool) := shift (low n q p) s

structure Valid (hit : Bool) (n : Nat) (q p s : Bool) : Prop where
  first : 0 < n
  second : 0 < shift n q
  atZero : low n q p = 0 ↔ hit = true
  safe : hit = true → s = false

theorem Valid.legal {h n q p s} (v : Valid h n q p s) (e : low n q p = 0) :
    s = false := v.safe (v.atZero.mp e)

/-- At most one hit per command pair. Index i counts cells before a gap. -/
def toggle (J : Nat) (hit : Bool) (i : Nat) := decide (J ≤ i) && hit

variable {ι : Type} {L i : Nat} {gap : ι → Nat} {xs : List ι}
    {l m n : Line} {p s hit : Bool} {test : ι}

/-- Only physical cells 0 through L-1 constrain the next clock row. -/
structure Rules (L : Nat) (l m n : Line) (p s : Bool) (J : Nat) (hit : Bool) : Prop where
  a : ∀ i, i < L → (m i ^^ m (i+1)) = l i
  b : ∀ i, i < L → (n i ^^ n (i+1)) = (m i ^^ toggle J hit i)
  safe : hit = true → s = false

def input (x : ι → Nat) (j : ι) := block (x j)
def middle (gap : ι → Nat) (l : Line) (p : Bool) (x : ι → Nat) (j : ι) :=
  F p (block (shift (x j) (p ^^ l (gap j))))

theorem Rules.line {a b J : Nat} (rule : Rules L l m n p s J hit)
    (le : a ≤ b) (last : b ≤ L) (side : J ≤ a ∨ b ≤ J) :
    Triple (p ^^ l a) p p (band l a b) (p ^^ l b) p p (band m a b) ∧
    Triple (s ^^ m a) s (s ^^ toggle J hit a) (band m a b)
      (s ^^ m b) s (s ^^ toggle J hit a) (band n a b) := by
  constructor
  · have live : kill p (p ^^ false) = false := by cases p <;> rfl
    simpa using band_live le live (l:=l) (m:=m)
      (fun i _ hi => by simp [rule.a i (Nat.lt_of_lt_of_le hi last)])
  · apply band_live le
    · have := rule.safe
      cases hit <;> cases s <;> simp_all [kill,toggle]
    · intro i ha hb
      rw [rule.b i (Nat.lt_of_lt_of_le hb last)]
      rcases side with h | h
      · simp [toggle,h,show J ≤ i by omega]
      · simp [toggle,show ¬J ≤ a by omega,show ¬J ≤ i by omega]

variable [DecidableEq ι]

theorem simulate (x z' : ι → Nat) (ord : Ordered L gap i xs) (le : i ≤ L)
    (rule : Rules L l m n p s (gap test) hit) (pos : gap test ≤ i ∨ test ∈ xs)
    (ok : ∀ j ∈ xs, Valid (decide (j=test) && hit) (x j) (p ^^ l (gap j)) p s)
    (val : ∀ j ∈ xs, z' j = next (x j) (p ^^ l (gap j)) p s) :
    let w := body L gap l (input x) i xs
    let mid := body L gap m (middle gap l p x) i xs
    let out := body L gap n (input z') i xs
    Triple (p ^^ l i) p p w (p ^^ l L) p p mid ∧
    Triple (s ^^ m i) s (s ^^ toggle (gap test) hit i) mid
      (s ^^ m L) s (s ^^ hit) out := by
  induction xs generalizing i with
  | nil =>
    have ht : gap test ≤ i := by simpa using pos
    simpa only [body,toggle,decide_eq_true ht,Bool.true_and] using rule.line le (Nat.le_refl _) (.inl ht)
  | cons j js ih =>
    have hi := ord.before j (by simp)
    have hj := ord.below j (by simp)
    have before : gap test ≤ i ∨ gap j ≤ gap test := by
      rcases pos with f | h
      · exact Or.inl f
      rcases List.mem_cons.mp h with eq | h
      · exact Or.inr (by rw [eq];omega)
      · exact Or.inr (Nat.le_of_lt (ord.tail.before _ h))
    have after : gap test ≤ gap j ∨ test ∈ js := by
      rcases pos with f | h
      · exact Or.inl (by omega)
      rcases List.mem_cons.mp h with eq | h
      · exact Or.inl (by rw [eq];omega)
      · exact Or.inr h
    obtain ⟨a1,b1⟩ := rule.line (Nat.le_of_lt hi) (Nat.le_of_lt hj) before
    obtain ⟨a3,b3⟩ := ih ord.tail (Nat.le_of_lt hj) after
      (fun a ha => ok a (by simp [ha])) (fun a ha => val a (by simp [ha]))
    have v := ok j (by simp)
    obtain ⟨a2,b2⟩ := pair (p ^^ l (gap j)) p s (s ^^ m (gap j))
      (s ^^ toggle (gap test) hit i) (x j) v.first v.second v.legal
    have sw : (if low (x j) (p ^^ l (gap j)) p = 0
        then !(s ^^ toggle (gap test) hit i) else s ^^ toggle (gap test) hit i) =
        (s ^^ toggle (gap test) hit (gap j)) := by
      simp only [v.atZero]
      by_cases eq : j=test
      · subst j
        cases hit <;> cases s <;> simp [toggle,show ¬gap test ≤ i by omega]
      · have hh : gap test ≤ i ↔ gap test ≤ gap j := by
          have ne : gap test ≠ gap j := by
            rcases after with h|h
            · rcases pos with f|f
              · omega
              · have := ord.tail.before test ((List.mem_cons.mp f).resolve_left (Ne.symm eq))
                omega
            · have := ord.tail.before test h
              omega
          omega
        simp [eq,toggle,hh]
    change Triple _ _ _ _ _ _ (if low _ _ _ = 0 then _ else _) (block (next _ _ _ _)) at b2
    rw [sw,← val j (by simp)] at b2
    exact ⟨a1.cat (a2.cat a3),b1.cat (b2.cat b3)⟩

end Tag8
