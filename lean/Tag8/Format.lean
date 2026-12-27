module

public import Tag8.Period
public import Tag8.Seed

@[expose] public section

namespace Tag8
open Tag9 (File Wire)
open Eight (Word)

def alphabet : Word := [.D,.d,.G,.a,.b,.y,.z,.e]

theorem alphabet_size :
    alphabet.length = 8 ∧ alphabet.Nodup ∧ ∀ x : Eight.Letter, x ∈ alphabet :=
  ⟨rfl,by decide,by intro x;cases x <;> decide⟩

variable {α R I : Type}

/-- Connect a data terminal to a constant or to one source input. -/
def piece (e : Nat) : Wire R → Piece R
  | .fixed n => .literal (block (e+8*n))
  | .input i => .counter i e

def fill (x : File R) : Piece R → Word
  | .literal w => w
  | .counter i e => block (e+8*x i)

theorem fill_piece (x : File R) (e : Nat) (w : Wire R) :
    fill x (piece e w) = block (e+8*w.load x) := by cases w <;> rfl

def Piece.connect (w : R → Wire I) : Piece R → Piece I
  | .literal word => .literal word
  | .counter i e => piece e (w i)

def Template.connect (t : Template R) (w : R → Wire I) : Template I :=
  ⟨t.skip,t.pieces.map (Piece.connect w)⟩

theorem Template.render_connect (t : Template R) (w : R → Wire I) (x : File I) :
    (t.connect w).render x = t.render (fun i => (w i).load x) := by
  have sub : (t.pieces.map (Piece.connect w)).flatMap (fill x) =
      t.pieces.flatMap (fill (fun i => (w i).load x)) := by
    induction t.pieces with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
      cases a with
      | literal => rfl
      | counter => rw [Piece.connect,fill_piece]; rfl
  exact congrArg (cut t.skip) sub

namespace Program
variable [DecidableEq α] (P : Program α) (w : α → Wire R)

-- A finite clock with data blocks inserted at the gaps. The trigger
-- always starts with exponent 13. Only the original inputs are variable.
def pieces (l : Line) (i : Nat) : List (Copy α) → List (Piece R)
  | [] => [.literal (band l i P.len)]
  | j::js => .literal (band l i (P.gap j)) ::
      piece (base (P.bank.long j.1)) (w j.1) :: pieces l (P.gap j) js

def format : Template R :=
  ⟨false,.literal (block 13) :: P.pieces w (fromBits (initialBits P.g P.len)) 0 P.bank.keys⟩

theorem pieces_fill (x : File R) (l : Line) (i : Nat) (xs : List (Copy α)) :
    (P.pieces w l i xs).flatMap (fill x) =
      body P.len P.gap l
        (input (P.bank.normal (fun j => (w j).load x))) i xs := by
  induction xs generalizing i with
  | nil => simp [pieces,body,fill]
  | cons a xs ih =>
    rw [pieces,List.flatMap_cons,List.flatMap_cons,fill_piece,ih]
    rfl

theorem render (x : File R) :
    (P.format w).render x = P.here (fun j => (w j).load x) := by
  change ([Piece.literal (block 13)] ++ P.pieces w (fromBits (initialBits P.g P.len)) 0 P.bank.keys).flatMap (fill x) = _
  rw [List.singleton_append,List.flatMap_cons,P.pieces_fill,
    body_same (initialLine_eq P.g P.len) P.ordered (Nat.zero_le _)]
  have pre : P.clock.pre (origin 0) = false := P.pre_slot 0
  unfold here state Clock.Motion.boundary Clock.Motion.word
  rw [pre]
  rfl

end Program
end Tag8
