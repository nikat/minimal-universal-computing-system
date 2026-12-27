module

public import Tag9.Seed

@[expose] public section

namespace Tag9
open Nine (Word bit)

-- At initialization each logical counter is either fixed or reads exactly
-- one register of the source. The wiring is independent of the input.
inductive Wire (R : Type) where
  | fixed (value : Nat)
  | input (index : R)

variable {R α : Type}

def Wire.load (x : File R) : Wire R → Nat
  | .fixed v => v
  | .input i => x i

def Wire.piece (base : Nat) : Wire R → Piece R
  | .fixed n => .literal (block (base+4*n))
  | .input i => .counter i base

def fill (x : File R) : Piece R → Word
  | .literal w => w
  | .counter i base => block (base+4*x i)

theorem Wire.fill_piece (x : File R) (base : Nat) (u : Wire R) :
    fill x (u.piece base) = block (base+4*u.load x) := by
  cases u <;> rfl

namespace Program
variable [DecidableEq α] (P : Program α) (wiring : α → Wire R)

def pieces (bits : List Bool) (i : Nat) : List α → List (Piece R)
  | [] => [.literal (strip bits i (P.len-i))]
  | j::js => .literal (strip bits i (P.gap j-i)) ::
      (wiring j).piece (6+bit (P.bank.long j)) :: pieces bits (P.gap j) js

def format : Template R :=
  ⟨P.stream (-1), P.pieces wiring P.bits 0 P.bank.keys.items⟩

theorem pieces_fill (x : File R) (bits : List Bool) (i : Nat) (xs : List α) :
    (P.pieces wiring bits i xs).flatMap (fill x) =
      emit P.board bits (P.bank.normal (fun j => (wiring j).load x)) i xs := by
  induction xs generalizing i with
  | nil => simp [pieces,fill,emit,board]
  | cons j js ih =>
    rw [pieces,List.flatMap_cons,List.flatMap_cons,Wire.fill_piece,ih]
    rfl

theorem render (x : File R) :
    (P.format wiring).render x = P.seed (fun j => (wiring j).load x) := by
  change cut (P.stream (-1)) ((P.pieces wiring P.bits 0 P.bank.keys.items).flatMap (fill x)) = _
  rw [P.pieces_fill]; rfl

theorem begin_run (x : File R) :
    P.Here (fun j => (wiring j).load x) ((P.format wiring).render x) := by
  rw [P.render]
  exact P.start _

end Program
end Tag9
