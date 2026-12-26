import Lean

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Tag13.All}] {}
  let mut total := 0
  let mut thms := 0
  let mut goal := false
  let mut evaluation := false
  for mod in project.header.moduleNames, info in project.header.moduleData do
    unless mod == `SixSymbol || mod == `ReversibleCounter || mod.getRoot == `Tag13 do continue
    let base ← importModules info.imports {}
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for c in info.constants do
      let n := c.name
      if !c.isUnsafe && !c.isPartial then
        if let .axiomInfo _ := c then throw (IO.userError s!"Unexpected axiom {n}")
        if c.getUsedConstantsAsSet.contains `sorryAx then
          throw (IO.userError s!"Placeholder used by {n}")
        if let .thmInfo _ := c then thms := thms + 1
        fresh := fresh.insert n c
    let checked ← base.replay fresh
    for (n, _) in fresh.toList do
      unless checked.contains n do throw (IO.userError s!"Kernel missed {n}")
    if fresh.contains `Tag13.universal then goal := true
    if fresh.contains `Tag13.evaluation then evaluation := true
    IO.println s!"{mod} {fresh.size}"
    total := total + fresh.size
  unless goal do throw (IO.userError "Main theorem missing")
  unless evaluation do throw (IO.userError "Evaluation theorem missing")
  IO.println s!"Replay OK. {total} safe declarations, including {thms} theorem declarations. No new axioms or placeholders."
