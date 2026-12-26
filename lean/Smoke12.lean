import Tag12.Examples

open Tag12
namespace Tag12.Smoke

def char : Sym → Char
  | .e => 'e' | .z => 'z' | .y => 'y'
  | .I => 'I' | .D => 'D' | .i => 'i' | .d => 'd'
  | .H => 'H' | .G => 'G' | .a => 'a' | .b => 'b' | .t => 't'
end Tag12.Smoke

def main : IO Unit := do
  for short in [false, true] do
    for word in [Examples.identityWord short, Examples.smallInc short] do
      IO.println (String.mk (word.map Smoke.char))
