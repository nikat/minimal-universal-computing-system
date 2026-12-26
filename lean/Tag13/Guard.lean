import Tag13.Rows
namespace Tag13
open Idx
open SixSymbol (adjust biased applyChange Change Gate File)
variable {α : Type} [DecidableEq α]

def biasCtrl : Control := [(false,false),(true,false),(false,false),(true,false)]
def ctr (b : Bool) : Control := biasCtrl ++ [(b,b),(true,b),(b,b),(true,b)] ++ biasCtrl
def one : List Bool := [true,true,true,true]
def testBits := [false,true,false,true,false,false,false,false,true,false,true,false]
def first : Change → Bool | .down => false | _ => true
def secondBit : Change → Bool | .up => true | _ => false
def passive (c : Change) := one ++ [first c,first c,secondBit c,secondBit c] ++ one

theorem tested (x : Nat) (ok : Nat → Prop) (any : ∀ n, ok n) :
    track ok true false true (ctr (x == 0)) testBits (biased x) (biased x) := by
  cases x <;> simp [track,any,testBits,ctr,biasCtrl,adjust,biased,Nat.mul_succ]

theorem terminal (b : Bool) (n : Nat) (ok : Nat → Prop) (any : ∀ n, ok n) :
    track ok false true true (ctr b) (one ++ one ++ one) n (n + if b then 4 else 0) := by
  cases b <;> simp [track,any,one,ctr,biasCtrl,adjust]

theorem other (b : Bool) (c : Change) (n : Nat) (ok : Nat → Prop)
    (valid : b = true → c = .down → n > 0)
    (any : ∀ j, (b = true ∧ c ≠ .stay) ∨ (biased n ≤ j+2 ∧ j ≤ biased n+2) → ok j) :
    track ok false false true (ctr b) (passive c) (biased n)
      (biased (if b then applyChange c n else n)) := by
  cases b <;> cases c <;> simp [track,passive,first,secondBit,one,ctr,biasCtrl,adjust,
    biased,applyChange] at *
  all_goals repeat' apply And.intro
  all_goals first | omega | apply any <;> omega

def prep (x : Values α) : Values α
 | fin => x fin
 | a => biased (x a)

def rows (j : Idx α) (ch : Idx α → Change) : Frames α :=
  let bias (s : Bool) : Frames α :=
    let a : Row α := fun i => if i=j then !s else true
    let b : Row α := fun i => if i=j then s else true
    [a,b,a,b]
  let bit (f : Change → Bool) : Row α := fun i =>
    if i=j then false else if i=fin then true else f (ch i)
  bias true ++ [bit first,bit first,bit secondBit,bit secondBit] ++ bias false

def upd (j : Idx α) (ch : Idx α → Change) (x : Values α) (i : Idx α) :=
  if i=fin then x fin + if x j == 0 then 4 else 0
  else if i=j then x i else if x j == 0 then applyChange (ch i) (x i) else x i

theorem guard_prog (j : Idx α) (ch : Idx α → Change) (x : Values α) (ok : Watch α)
    (jne : j ≠ fin) (ht : ∀ n, ok fin n) (hj : ∀ n, ok j n)
    (valid : ∀ i, i ≠ j → i ≠ fin → x j = 0 → ch i = .down → x i > 0)
    (safe : ∀ i, i ≠ j → i ≠ fin → ∀ n, (x j = 0 ∧ ch i ≠ .stay) ∨
      (biased (x i) ≤ n+2 ∧ n ≤ biased (x i)+2) → ok i n) :
    Program ok (rows j ch) (prep x) (prep (upd j ch x)) := by
  refine ⟨j,jne,ctr (x j == 0),?_⟩
  intro i
  have pe (z : Values α) (ne : i ≠ fin) : prep z i = biased (z i) := by
    cases i <;> first | rfl | contradiction
  by_cases it : i = fin
  · subst i
    simpa [rows,one,Ne.symm jne,prep,upd] using terminal (x j == 0) (x fin) (ok fin) ht
  rw [pe _ it,pe _ it]
  by_cases ij : i = j
  · subst i
    simpa [rows,jne,testBits,upd] using tested (x j) (ok j) hj
  · have h := other (x j == 0) (ch i) (x i) (ok i)
      (by simpa using valid i ij it) (by simpa using safe i ij it)
    simpa [rows,ij,it,passive,one,upd] using h

end Tag13
