module
public import Tag7.Replay
public import Tag7.Rows

@[expose] public section
namespace Tag7.Compact
open Seven Seven.Letter
open Tag9 (File)

/-- Twenty clock cells and four gaps. This short example is a separate
input family for the same rules. It does not materialize the general compiler. -/
def pads : List Nat := [1,1,1,0,2,0,2,0,1,1,1,0,2,1,1,0,2,1,2,1]

def cells (i j : Nat) := ((pads.drop i).take (j-i)).flatMap cell

def template (n : Nat) : Template (Fin 1) :=
  ⟨false,[.literal (cells 0 3 ++ mid false (2+4*n) ++ cells 3 13),
    .counter 0 6,
    .literal (cells 13 15 ++ block (2+4*n) ++ cells 15 17 ++ block (2+4*n) ++ cells 17 20)]⟩

def word (n h : Nat) := (template n).render (fun _ => h)

theorem size : (word 0 0).length=1030 ∧ (word 1 0).length=2380 := by decide +kernel

theorem one : observe (word 0 0) 1906=some 1 ∧ run 6498 (word 0 0)=some [.b] ∧
    FirstReport (word 0 0) 1 := Replay.sound (by decide +kernel)

end Tag7.Compact
