module

import Tag9.Seed
import Tag9.Replay
meta import Tag9.Seed
meta import Tag9.Replay

/-! Generate the nine physical queues used in the paper's executable tests. -/

open Tag9

private def four : Bank (Fin 4) :=
  ⟨⟨[0,1,2,3], by decide, by decide⟩, 0, 1, [2,3], rfl, by decide, rfl⟩

private def six : Bank (Fin 6) :=
  ⟨⟨[0,1,2,3,4,5], by decide, by decide⟩, 0, 1, [2,3,4,5], rfl, by decide, rfl⟩

private def symbol : Nine.Letter → Char
  | .A => 'A' | .d => 'd' | .G => 'G' | .a => 'a' | .b => 'b'
  | .v => 'v' | .y => 'y' | .z => 'z' | .e => 'e'

private def emitSeed {n} (name : String) (p : Program (Fin n)) (x : File (Fin n))
    (trace : Option (Nat × Nat × Nat) := none) : IO Unit := do
  let w := p.seed x
  if let some (report, halt, value) := trace then
    unless Replay.replay w report halt value do
      throw (IO.userError s!"incorrect trace for {name}")
    IO.eprintln s!"{name} reported {value} at {report} and halted at {halt} on b"
  IO.println (name ++ " " ++ String.ofList (w.map symbol))

private def input (flag out spare : Nat) : File (Fin 4) :=
  fun i => [flag,out,spare,0][i.val]?.getD 0

-- The report time, halt time and value are from experiments/tag9/checks.txt.
public def main (args : List String) : IO Unit := do
  let extra (t : Nat × Nat × Nat) := if args.contains "--extended" then some t else none
  let inc : Gate (Fin 4) := ⟨2, fun j => if j = 1 then .up else .stay⟩
  let dec : Gate (Fin 4) := ⟨2, fun j => if j = 0 then .down else .stay⟩
  let clear : Gate (Fin 4) := ⟨3, fun j => if j = 2 then .down else .stay⟩
  emitSeed "one"   ⟨four, []⟩ (input 0 0 0) (some (570491,608048,1))
  emitSeed "zero"  ⟨four, []⟩ (input 0 1 0) (some (1041131,1090358,0))
  emitSeed "inc"   ⟨four, [inc]⟩ (input 0 0 0) (extra (2707807,2793772,0))
  emitSeed "dec"   ⟨four, [dec]⟩ (input 1 0 0) (extra (2250512,2324684,1))
  emitSeed "skip"  ⟨four, [inc,clear]⟩ (input 0 0 1) (extra (3590323,3664542,1))
  emitSeed "six"   ⟨six, []⟩ (fun _ => 0) (extra (2089233,2233722,1))
  emitSeed "two"   ⟨four, []⟩ (input 0 2 0) (extra (8571371,8807318,2))
  emitSeed "twice" ⟨four, [dec]⟩ (input 2 0 0)
  emitSeed "loop"  ⟨four, []⟩ (input 1 0 0)
