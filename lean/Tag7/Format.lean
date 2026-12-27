module
public import Tag7.Release

@[expose] public section
namespace Tag7
open Tag9 (File Wire)
open Seven (Word)

def alphabet : Word := [.D,.d,.G,.a,.b,.z,.e]

theorem alphabet_size :
    alphabet.length=7 ∧ alphabet.Nodup ∧ ∀ x : Seven.Letter, x∈alphabet :=
  ⟨rfl,by decide,by intro x;cases x <;> decide⟩

variable {α R I : Type}

def piece (a : Nat) : Wire R → Piece R
  | .fixed n => .literal (block (a+4*n))
  | .input i => .counter i a

def fill (x : File R) : Piece R → Word
  | .literal w => w
  | .counter i a => block (a+4*x i)

theorem fill_piece (x : File R) (a : Nat) (w : Wire R) :
    fill x (piece a w)=block (a+4*w.load x) := by cases w <;> rfl

def Piece.connect (w : R → Wire I) : Piece R → Piece I
  | .literal t => .literal t
  | .counter r a => piece a (w r)

def Template.connect (t : Template R) (w : R → Wire I) : Template I :=
  ⟨t.skip,t.pieces.map (Piece.connect w)⟩

theorem Template.render_connect (t : Template R) (w : R → Wire I) (x : File I) :
    (t.connect w).render x=t.render (fun r => (w r).load x) := by
  have h : (t.pieces.map (Piece.connect w)).flatMap (fill x) =
      t.pieces.flatMap (fill (fun r => (w r).load x)) := by
    induction t.pieces with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
      cases p with
      | literal => rfl
      | counter => rw [Piece.connect,fill_piece];rfl
  exact congrArg (cut t.skip) h

def pieces (L : Nat) (l : Padding) (v : Nat → Piece R) (i j : Nat) : Nat → List (Piece R)
  | 0 => [.literal (band l i L)]
  | n+1 => .literal (band l i (gap j)) :: v j :: pieces L l v (gap j) (j+1) n

theorem inst (x : File R) (L : Nat) (l : Padding) (v : Nat → Piece R) (i j n : Nat) :
    (pieces L l v i j n).flatMap (fill x) = rack L l (fun j => fill x (v j)) i j n := by
  induction n generalizing i j with
  | zero => simp [pieces,rack,fill]
  | succ n ih => rw [pieces,rack,List.flatMap_cons,List.flatMap_cons,ih];rfl

namespace Program
variable [DecidableEq α] (M : Program α) (T : M.book.block.Tuning) (w : α → Wire R)

def feed (prev : Bool) (j : Nat) : Piece R :=
  if j=0 then .literal (mid prev 20) else
  piece 16 (match M.name j with | some i => w i | none => .fixed 0)

theorem insert (x : File R) (prev : Bool) :
    (fun j => fill x (M.feed w prev j)) =
      rows false prev (level (M.array (fun i => (w i).load x) 20)) := by
  funext j
  by_cases h : j=0
  · subst j;rfl
  have hp : 0<j := by omega
  rw [feed,ite_eq_right h,fill_piece,rows,phase,decide_eq_true hp,ite_eq_right (by decide)]
  simp only [level,array,ite_eq_right h,get]
  cases M.name j with
  | some i => apply congrArg block;dsimp;omega
  | none => rfl

def format : Template R :=
  let D := (M.book.setup T).device
  let t := M.book.time 0 4
  let p := D.g (t-1)
  ⟨p,pieces D.L (D.idle.pad t) (M.feed w p) 0 0 D.N⟩

theorem render (x : File R) :
    (M.format T w).render x=M.here T (fun i => (w i).load x) := by
  let D := (M.book.setup T).device
  let t := M.book.time 0 4
  let p := D.g (t-1)
  have ht : par t=false := by
    unfold t par Book.time slotTime place;rw [decide_eq_false (by omega)]
  change cut p ((pieces D.L (D.idle.pad t) (M.feed w p) 0 0 D.N).flatMap (fill x)) =
    D.idle.view t _
  rw [inst,M.insert,Device.Motion.view,Device.Motion.word,ht]
  rfl

end Program
end Tag7
