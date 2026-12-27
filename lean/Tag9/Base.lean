module
public import Tag9.Machine

@[expose] public section
namespace Tag9
variable {α : Type} [DecidableEq α]

def pos (i : α) (xs : List α) := xs.idxOf i

theorem pos_cons {i j : α} {xs : List α} :
    pos i (j::xs) = if i = j then 0 else pos i xs + 1 := by
  unfold pos; rw [List.idxOf_cons]; by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem pos_lt {i : α} {xs : List α} (h : i ∈ xs) : pos i xs < xs.length :=
  List.idxOf_lt_length_iff.mpr h

theorem pos_inj {i j : α} {xs : List α} (hi : i ∈ xs) (hj : j ∈ xs)
    (same : pos i xs = pos j xs) : i = j := by
  have a : xs[pos i xs]'(pos_lt hi) = i := List.getElem_idxOf _
  have b : xs[pos j xs]'(pos_lt hj) = j := List.getElem_idxOf _
  rw [← a,← b]; congr

-- Every finite family used in the construction is supplied by an explicit list.
def collect (xs : List α) := xs.foldr (fun i l => if i ∈ l then l else i::l) ([] : List α)

theorem collect_spec (xs : List α) :
    (collect xs).Nodup ∧ ∀ i, i ∈ collect xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [collect]
  | cons j xs ih =>
    change (if j ∈ collect xs then collect xs else j::collect xs).Nodup ∧ _
    have eq : collect (j::xs) = if j ∈ collect xs then collect xs else j::collect xs := rfl
    rw [eq]
    split
    · next h =>
      refine ⟨ih.1,fun i => ?_⟩
      rw [ih.2,List.mem_cons]
      have hj := (ih.2 _).mp h
      exact ⟨Or.inr,fun a => a.elim (by rintro rfl;exact hj) id⟩
    · next h => exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,by simp [ih.2]⟩

def makeEnum (xs : List α) (full : ∀ i, i ∈ xs) : Enum α :=
  ⟨collect xs,(collect_spec xs).1, fun i => ((collect_spec xs).2 i).mpr (full i)⟩

inductive Change where | down | up | stay
  deriving DecidableEq

def applyChange (c : Change) (n : Nat) :=
  match c with
  | .down => n-1
  | .up => n+1
  | .stay => n

structure Gate (X : Type) where
  test : X
  changes : X → Change

def Gate.update (g : Gate α) (x : File α) : File α :=
  fun j => if j=g.test then x j else if x g.test = 0 then applyChange (g.changes j) (x j) else x j

def Gate.valid (g : Gate α) (x : File α) : Prop :=
  ∀ i, x g.test = 0 → g.changes i = .down → 0 < x i

abbrev Code (X : Type) := List (Gate X)

inductive Executes : Code α → File α → File α → Prop where
  | nil (x) : Executes [] x x
  | gate {gs y g x} : Gate.valid g x → Executes gs (g.update x) y → Executes (g::gs) x y

theorem Executes.append {gs hs : Code α} {x y z} (a : Executes gs x y) (b : Executes hs y z) :
    Executes (gs++hs) x z := by
  induction a with
  | nil => exact b
  | gate ok _ ih => exact .gate ok (ih b)

end Tag9
