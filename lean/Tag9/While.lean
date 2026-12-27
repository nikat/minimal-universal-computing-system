module

public import Tag9.Base

@[expose] public section

/-!
A structured counter language. A loop tests for positivity before each
iteration. Each command mentions only finitely many register numbers.
The compilation to a finite controller uses continuations as labels.
-/

namespace Tag9.While

abbrev Store := File Nat

inductive Cmd where
  | inc (i : Nat)
  | dec (i : Nat)
  | seq (a b : Cmd)
  | loop (i : Nat) (body : Cmd)
  deriving DecidableEq

def up (x : Store) (i : Nat) := put x i (x i + 1)
def down (x : Store) (i : Nat) := put x i (x i - 1)

inductive Exec : Cmd → Store → Store → Prop
  | inc {x i} : Exec (.inc i) x (up x i)
  | dec {x i} : Exec (.dec i) x (down x i)
  | seq {a b x y z} : Exec a x y → Exec b y z → Exec (.seq a b) x z
  | exit {i b x} : x i = 0 → Exec (.loop i b) x x
  | more {i b x y z} : x i ≠ 0 → Exec b x y → Exec (.loop i b) y z → Exec (.loop i b) x z

abbrev Stack := List Cmd

def finish : Stack → Store → Store → Prop
  | [], x, z => x = z
  | c::k, x, z => ∃ y, Exec c x y ∧ finish k y z

def next (k : Stack) (x : Store) : Cmd → Stack × Store
  | .inc i => (k, up x i)
  | .dec i => (k, down x i)
  | .seq a b => (a::b::k, x)
  | .loop i b => (if x i = 0 then k else b :: .loop i b :: k, x)

theorem undo {c k x z} (h : finish (next k x c).1 (next k x c).2 z) :
    finish (c::k) x z := by
  cases c with
  | inc => exact ⟨_, .inc, h⟩
  | dec => exact ⟨_, .dec, h⟩
  | seq =>
    obtain ⟨_, a, _, b, m⟩ := h
    exact ⟨_, .seq a b, m⟩
  | loop i b =>
    by_cases he : x i = 0
    · simp only [next,he,ite_true] at h
      exact ⟨_, .exit he, h⟩
    · simp only [next,he,ite_false] at h
      obtain ⟨_, a, _, l, m⟩ := h
      exact ⟨_, .more he a l, m⟩

/-- All program locations inside a command with a given return address.
A loop returns to its own label, so its body occurs just once. -/
def labels (k : Stack) : Cmd → List Stack
  | .inc i => [.inc i :: k]
  | .dec i => [.dec i :: k]
  | .seq a b => (.seq a b :: k) :: (labels (b::k) a ++ labels k b)
  | .loop i b => (.loop i b :: k) :: labels (.loop i b :: k) b

def within (pool : List Stack) (k : Stack) (c : Cmd) :=
  ∀ u ∈ labels k c, u ∈ pool

def good (pool : List Stack) : Stack → Prop
  | [] => True
  | c::k => within pool k c ∧ good pool k

variable {pool : List Stack} {k : Stack} {c : Cmd}

theorem head_mem (h : good pool (c::k)) : c::k ∈ pool :=
  h.1 _ (by cases c <;> simp [labels])

theorem seq_good {a b} (h : good pool (.seq a b::k)) :
    good pool (a::b::k) :=
  ⟨fun u hu => h.1 u (by simp [labels,hu]), fun u hu => h.1 u (by simp [labels,hu]), h.2⟩

theorem loop_good {i b} (h : good pool (.loop i b::k)) :
    good pool (b :: .loop i b :: k) :=
  ⟨fun u hu => h.1 u (by simp [labels,hu]), h⟩

theorem next_good (h : good pool (c::k)) (x : Store) :
    good pool (next k x c).1 := by
  cases c with
  | inc | dec => exact h.2
  | seq => exact seq_good h
  | loop i b =>
    by_cases he : x i = 0
    · simpa [next,he] using h.2
    · simpa [next,he] using loop_good h

end Tag9.While
