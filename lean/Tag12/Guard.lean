import Tag12.Rows
namespace Tag12
open Idx
open SixSymbol (adjust applyChange Change Gate File)
variable {α : Type} [DecidableEq α]

-- A zero register uses one tile. Only T stores its exponent directly.
def exponent (x : Nat) := 4*x

-- A zero test underflows in the first four rows exactly when b holds.
def ctr (b : Bool) : Control :=
  [(b,b),(true,b),(b,b),(true,b),(false,false),(true,false)]
def ones := [true,true,true,true,true,true]
def testBits := [false,false,false,false,true,true]
def first : Change → Bool | .down => false | _ => true
def secondBit : Change → Bool | .up => true | _ => false
def passive (c : Change) := [true,first c,first c,secondBit c,secondBit c,true]

theorem tested (x : Nat) (ok : Nat → Prop) (any : ∀ n, ok n) :
    track ok true false true (ctr (x == 0)) testBits (exponent x) (exponent x) := by
  cases x <;> simp [track,any,testBits,ctr,adjust,exponent,Nat.mul_succ]

theorem terminal (b : Bool) (n : Nat) (ok : Nat → Prop) (any : ∀ n, ok n) :
    track ok false true true (ctr b) ones n (n + if b then 4 else 0) := by
  cases b <;> simp [track,any,ones,ctr,adjust]

theorem other (b : Bool) (c : Change) (n : Nat) (ok : Nat → Prop)
    (valid : b = true → c = .down → n > 0)
    (any : ∀ j, (b = true ∧ c ≠ .stay) ∨ (exponent n ≤ j+3 ∧ j ≤ exponent n+3) → ok j) :
    track ok false false true (ctr b) (passive c) (exponent n)
      (exponent (if b then applyChange c n else n)) := by
  cases b <;> cases c <;> simp [track,passive,first,secondBit,ones,ctr,adjust,
    exponent,applyChange] at *
  all_goals repeat' apply And.intro
  all_goals first | omega | apply any <;> omega

def prep (x : Values α) : Values α
 | fin => x fin
 | a => exponent (x a)

def rows (j : Idx α) (ch : Idx α → Change) : Frames α :=
  let bit (test : Bool) (f : Change → Bool) : Row α := fun i =>
    if i=j then test else if i=fin then true else f (ch i)
  [bit false (fun _ => true), bit false first, bit false first,
   bit false secondBit, bit true secondBit, fun _ => true]

def upd (j : Idx α) (ch : Idx α → Change) (x : Values α) (i : Idx α) :=
  if i=fin then x fin + if x j == 0 then 4 else 0
  else if i=j then x i else if x j == 0 then applyChange (ch i) (x i) else x i

theorem guard_prog (j : Idx α) (ch : Idx α → Change) (x : Values α) (ok : Watch α)
    (jne : j ≠ fin) (ht : ∀ n, ok fin n) (hj : ∀ n, ok j n)
    (valid : ∀ i, i ≠ j → i ≠ fin → x j = 0 → ch i = .down → x i > 0)
    (safe : ∀ i, i ≠ j → i ≠ fin → ∀ n, (x j = 0 ∧ ch i ≠ .stay) ∨
      (exponent (x i) ≤ n+3 ∧ n ≤ exponent (x i)+3) → ok i n) :
    Program ok (rows j ch) (prep x) (prep (upd j ch x)) := by
  refine ⟨j,jne,ctr (x j == 0),?_⟩
  intro i
  have pe (z : Values α) (ne : i ≠ fin) : prep z i = exponent (z i) := by
    cases i <;> first | rfl | contradiction
  by_cases it : i = fin
  · subst i
    simpa [rows,ones,Ne.symm jne,prep,upd] using terminal (x j == 0) (x fin) (ok fin) ht
  rw [pe _ it,pe _ it]
  by_cases ij : i = j
  · subst i
    simpa [rows,jne,testBits,upd] using tested (x j) (ok j) hj
  · have h := other (x j == 0) (ch i) (x i) (ok i)
      (by simpa using valid i ij it) (by simpa using safe i ij it)
    simpa [rows,ij,it,passive,ones,upd] using h

end Tag12
