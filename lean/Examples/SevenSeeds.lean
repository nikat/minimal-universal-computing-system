module

import Tag7.Compact
meta import Tag7.Compact

/-!
Compare the seven rules and the complete starting words with the Python model.
Each argument describes an expected run as n,h,steps[,report_time,value].
An omitted report requests exact silent return to the starting word.
-/

open Tag7

private def symbol : Seven.Letter → Char
  | .D => 'D' | .d => 'd' | .G => 'G' | .a => 'a'
  | .b => 'b' | .z => 'z' | .e => 'e'

private def text (w : Seven.Word) := String.ofList (w.map symbol)

public def main (args : List String) : IO Unit := do
  for c in [Seven.Letter.D, .d, .G, .a, .b, .z, .e] do
    IO.println (String.singleton (symbol c) ++ "=" ++ text (Seven.prod c))
  for arg in args do
    let some (n :: h :: steps :: rest) := (arg.splitOn ",").mapM String.toNat?
      | throw (IO.userError s!"Invalid example {arg}")
    let w := Compact.word n h
    let ok := match rest with
      | [] => steps > 0 && Replay.silent w steps (Replay.start w)
      | [time, value] => Replay.replay w time steps value
      | _ => false
    unless ok do throw (IO.userError s!"Trace mismatch for {arg}")
    IO.println (text w)
