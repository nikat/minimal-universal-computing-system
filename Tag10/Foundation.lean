module

public import Tag10.Spec

@[expose] public section

namespace Tag10

/-- A complete register layout, in the order in which registers are printed. -/
structure Enum (α : Type) where
  items : List α
  unique : items.Nodup
  complete : ∀ i, i ∈ items

variable {α : Type}

def pos [DecidableEq α] (i : α) : List α → Nat
  | [] => 0
  | j :: js => if i = j then 0 else Nat.succ (pos i js)

theorem pos_eq [DecidableEq α] {i : α} {l : List α} (h : i ∈ l) :
    l[pos i l]? = some i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : i = a
    · simp [pos,e]
    · simp [pos,e,ih ((List.mem_cons.mp h).resolve_left e)]

theorem pos_lt [DecidableEq α] {i : α} {l : List α} (h : i ∈ l) :
    pos i l < l.length := by
  have hh := pos_eq h
  by_cases bad : l.length ≤ pos i l
  · rw [List.getElem?_eq_none bad] at hh; contradiction
  omega

theorem pos_inj [DecidableEq α] {i j : α} {l : List α}
    (h : i ∈ l) (g : j ∈ l) (e : pos i l = pos j l) : i=j := by
  have hh := pos_eq h
  rw [e, pos_eq g] at hh
  exact (Option.some.inj hh).symm

def adjust (v : Nat) (decrease : Bool) := if decrease then v-1 else v+1

/-- A simultaneous unit update under a zero test. The tested register is read-only. -/
structure Gate (α : Type) where
  test : α
  changes : α → Change

def Gate.valid (g : Gate α) (x : File α) : Prop :=
  ∀ j, x g.test = 0 → g.changes j = .down → 0 < x j

def Gate.update [DecidableEq α] (g : Gate α) (x : File α) : File α :=
  fun j => if j = g.test then x j else if x g.test = 0 then applyChange (g.changes j) (x j) else x j

abbrev Code (α : Type) := List (Option (Gate α))

/-- Successful execution of a gate list. Empty slots consume one scheduling round. -/
inductive Executes [DecidableEq α] : Code α → File α → File α → Prop where
  | nil (x) : Executes [] x x
  | idle {gs x z} : Executes gs x z → Executes (none :: gs) x z
  | gate {g : Gate α} {x gs z} : g.valid x → Executes gs (g.update x) z → Executes (some g :: gs) x z

abbrev Mask := Int → Bool
def delta (g : Mask) : Mask := fun i => g i ^^ g (i-1)

def differences : Nat → Mask → Mask
  | 0 => id
  | n+1 => fun g => differences n (delta g)

/-- Squaring a binary difference cancels its two middle terms. -/
theorem differences_pow (k : Nat) (g : Mask) (t : Int) :
    differences (2^k) g t = (g t ^^ g (t-↑((2:Nat)^k))) := by
  have twice (a b : Nat) (f : Mask) :
      differences (a+b) f = differences a (differences b f) := by
    induction b generalizing f with
    | zero => rfl
    | succ b ih => exact ih (delta f)
  induction k generalizing g t with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, twice, ih, ih, ih, Int.natCast_add,
      ← Int.sub_sub]
    cases g t <;> cases g (t-↑((2:Nat)^k)) <;> cases g (t-↑((2:Nat)^k)-↑((2:Nat)^k)) <;> rfl

def past (f : Mask) (t : Int) : Nat → List Bool
  | 0 => []
  | n+1 => f t :: past f (t-1) n

def adjacent : List Bool → List Bool
  | a :: b :: r => (a ^^ b) :: adjacent (b :: r)
  | _ => []
end Tag10
