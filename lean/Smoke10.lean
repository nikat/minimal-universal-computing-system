import Tag10.All

open Tag10 Ten
open SixSymbol (Gate Change Code Enum)
def char : Letter → Char
 | .A => 'A' | .d => 'd' | .G => 'G'
 | .a => 'a' | .b => 'b' | .t => 't'
 | .v => 'v' | .y => 'y' | .z => 'z' | .e => 'e'

def two : Enum Bool := ⟨[false,true], by decide, by intro i; cases i <;> decide⟩

def sample (x q : Nat) (gs : Code Bool) :=
  initWord two false gs true (fun j => if j then q else x)

def inc : Gate Bool := ⟨true,fun i => if i then .stay else .up⟩
def dec : Gate Bool := ⟨true,fun i => if i then .stay else .down⟩
def clearFlag : Gate Bool := ⟨false,fun i => if i then .down else .stay⟩

def three : Enum (Fin 3) := ⟨[0,1,2], by decide, by decide⟩
def branch : Word := initWord three 0
    [some ⟨2,fun i => if i=0 then .up else .stay⟩] 1 (fun i => if i=2 then 1 else 0)

def emitWord (w : Word) := IO.println (String.mk (w.map char))

def main : IO Unit := do
  emitWord (sample 1 0 [])
  emitWord (sample 0 0 [some inc])
  emitWord (sample 1 0 [some dec])
  emitWord (sample 0 1 [some clearFlag])
  emitWord (sample 0 2 [some clearFlag])
  emitWord (sample 0 1 [])
  emitWord branch
