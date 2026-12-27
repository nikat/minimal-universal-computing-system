module

import Tag8.Seed
import Tag8.Replay
import Examples.Compact
meta import Tag8.Seed
meta import Tag8.Replay
meta import Examples.Compact

/-!
The example schedules are shorter than the general construction. Given the
control bits, half distances and initial exponents, rebuild each word using
the Lean encoder and check the entire trace of the smallest example.
-/

open Tag8

private def symbol : Eight.Letter → Char
  | .D => 'D' | .d => 'd' | .G => 'G' | .a => 'a'
  | .b => 'b' | .y => 'y' | .z => 'z' | .e => 'e'

private def emit (name : String) (w : Eight.Word) : IO Unit :=
  IO.println (name ++ " " ++ String.ofList (w.map symbol))

private def numbers (s : String) := (s.splitOn ",").mapM String.toNat?

private def word (s : String) (r : List Nat) (K : Nat) (exps : List Nat) : Eight.Word :=
  let bits := s.toList.toArray.map (· == '1')
  let g : Tag9.Mask := fun t => bits[(t % bits.size).toNat]?.getD false
  let L := bits.size-1
  let gap (p : Nat × Nat) := L-2*p.1
  cut (g (-1)) (block K ++ body L gap (fromBits (initialBits g L)) (input Prod.snd) 0 (r.zip exps))

public def main (args : List String) : IO Unit := do
  if args == ["--compact"] then
    let one := Compact.word .read 0 0
    unless Replay.replay one 6529 10014 1 do
      throw (IO.userError "Incorrect compact trace for one")
    emit "one" one
    emit "zero" (Compact.word .read 0 1)
    emit "inc" (Compact.word .inc 0 0)
    emit "dec" (Compact.word .dec 1 0)
    emit "skip" (Compact.word .skip 0 1)
    emit "loop" (Compact.word .read 1 0)
    emit "late" (Compact.checkpoint .dec 1 0)
    return
  let [path] := args | throw (IO.userError "Expected a schedule file")
  for row in (← IO.FS.readFile path).splitOn "\n" do
    if row.isEmpty then continue
    let [name,s,distances,initial] := row.splitOn " "
      | throw (IO.userError "Malformed schedule")
    let some r := numbers distances | throw (IO.userError "Invalid distances")
    let some (K::exps) := numbers initial | throw (IO.userError "Missing exponents")
    unless exps.length = r.length && !s.isEmpty && s.toList.all (fun c => c == '0' || c == '1') do
      throw (IO.userError s!"Invalid schedule for {name}")
    let w := word s r K exps
    if name == "one" then
      unless Replay.replay w 23455651 23614571 1 do
        throw (IO.userError "Incorrect trace for one")
      IO.eprintln "one reported 1 at 23455651 and halted at 23614571 on b"
    emit name w
