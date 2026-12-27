module

public import Tag8.Checks

@[expose] public section

/-!
# The active rows

Both approaches have length twelve. Short tests have eight neutral pairs
before and after their four-pair approach. Four more neutral pairs at
the end fix the previous beta bit at zero. This puts every hit at offset
12 or 14, independent of the register and its current value.
-/
namespace Tag8
open Tag9 (Change)

def zeros (n : Nat) := List.replicate n false
def alternating (n : Nat) := (List.replicate n [false,true]).flatten
def comp (l : List Bool) := l.map (!·)
def xor (a b : List Bool) := List.zipWith Bool.xor a b
def arch (l c : List Bool) := l ++ c ++ comp l.reverse ++ alternating 2
def ticks (a b : List Bool) : List Tick := List.zip a b
def dual (a : List Bool) := ticks a (comp a)

def center (prep : Bool) := if prep then [true,true,false,false] else [true,false,false,true]

def lead (long : Bool) (l : List Bool) :=
  if long then l ++ l ++ l else alternating 4 ++ l

def approach (long second : Bool) :=
  lead long (if second then [true,true,true,true] else [false,true,false,true])

def alpha (long prep second : Bool) := arch (approach long second) (center prep)

def action : Change → List Bool
  | .down => [true,false,false,true]
  | .stay => [false,false,true,true]
  | .up => [false,true,true,false]

def firstBits (long second : Bool) (row : Option Bool) (c : Change) :=
  let l := match row with
    | some false => [true,false,true,false]
    | some true => [false,false,false,false]
    | none => [false,false,true,true]
  let a := if second then [true,true,true,true] else [false,true,false,true]
  arch (lead long (xor a l)) (if row.isSome then [true,true,false,false] else action c)

def marks (fire : Bool) := zeros 12 ++ [fire,false,fire] ++ zeros 17

def base (long : Bool) := if long then 14 else 6

def change (fire : Bool) (c : Change) (n : Nat) :=
  if fire then match c with
    | .down => n-4
    | .stay => n
    | .up => n+4
  else n

theorem marks_length (fire : Bool) : (marks fire).length = 32 := rfl

theorem marks_at (fire : Bool) (t : Nat) (h : t < 32) :
    (marks fire)[t]? = some (decide (t = 12 ∨ t = 14) && fire) := by
  have aux : ∀ i : Fin 32, (marks fire)[i.val]? =
      some (decide (i.val=12 ∨ i.val=14) && fire) := by cases fire <;> decide
  exact aux ⟨t,h⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem guard (long prep second copy : Bool) (v : Nat) :
    let n := base long + 8*v
    Track (decide (copy=second)) false (marks (decide (v=0)))
      (dual (alpha long prep second)) (firstBits long second (some copy) .stay) n n := by
  intro n
  cases v with
  | zero =>
    apply checked
    cases long <;> cases prep <;> cases second <;> cases copy <;> rfl
  | succ v =>
    have h : Track (decide (copy=second)) false (marks false)
        (dual (alpha long prep second)) (firstBits long second (some copy) .stay)
        (base long+8) (base long+8) := by
      apply checked
      cases long <;> cases prep <;> cases second <;> cases copy <;> rfl
    have off : ∀ b ∈ marks false, (decide (copy=second) && b) = false := by
      intro b hb
      have : b = false := by simpa [marks,zeros] using hb
      simp [this]
    rw [show n = base long+8+8*v by unfold n;omega]
    exact h.add off (8*v)

theorem passive (long prep second fire : Bool) (c : Change) (n : Nat)
    (hn : 6 ≤ n) (ok : fire = true → c = .down → 10 ≤ n) :
    Track false false (marks fire) (dual (alpha long prep second))
      (firstBits long second none c) n (change fire c n) := by
  let k := if fire ∧ c = .down then 10 else 6
  have small : Track false false (marks fire) (dual (alpha long prep second))
      (firstBits long second none c) k (change fire c k) := by
    apply checked
    cases long <;> cases prep <;> cases second <;> cases fire <;> cases c <;> rfl
  have e : k + (n-k) = n ∧ change fire c k + (n-k) = change fire c n := by
    cases fire <;> cases c <;> simp [k,change] at ok ⊢ <;> omega
  have h := small.add (fun _ _ => rfl) (n-k)
  rwa [e.1,e.2] at h

theorem trigger (long prep second fire : Bool) :
    let k := if prep && second && fire then 9 else 13
    Front false false (marks fire) (dual (alpha long prep second)) k
      (if prep && fire then k-4 else k) := by
  intro k
  apply front_checked
  cases long <;> cases prep <;> cases second <;> cases fire <;> rfl

end Tag8
