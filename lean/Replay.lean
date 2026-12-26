import Lean

open Lean

-- Keep each temporary import environment only for its own replay. The
-- callback returns Unit and retains no references to the freed imports.
-- Only the standalone IO driver uses this memory-management API.
unsafe def replayModule (imports : Array Import) (fresh : Std.HashMap Name ConstantInfo) : IO Unit :=
  withImportModules imports {} fun base => do
    let checked ← base.replay fresh
    for (n, _) in fresh.toList do
      unless checked.contains n do throw (IO.userError s!"Kernel missed {n}")

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Tag13.All}, {module := `Tag12.All}, {module := `Tag10.All}] {}
  let mut total := 0
  let mut thms := 0
  let mut required := [`Tag13.universal, `Tag13.evaluation, `Tag12.universal, `Tag12.evaluation, `Tag10.universal, `Tag10.evaluation]
  for mod in project.header.moduleNames, info in project.header.moduleData do
    unless mod == `SixSymbol || mod == `ReversibleCounter ||
        mod.getRoot == `Tag13 || mod.getRoot == `Tag12 || mod.getRoot == `Tag10 || mod.getRoot == `Ten do continue
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for c in info.constants do
      let n := c.name
      if !c.isUnsafe && !c.isPartial then
        if let .axiomInfo _ := c then throw (IO.userError s!"Unexpected axiom {n}")
        if c.getUsedConstantsAsSet.contains `sorryAx then
          throw (IO.userError s!"Placeholder used by {n}")
        if let .thmInfo _ := c then
          thms := thms + 1
          required := required.erase n
        fresh := fresh.insert n c
    replayModule info.imports fresh
    IO.println s!"{mod} {fresh.size}"
    total := total + fresh.size
  unless required.isEmpty do throw (IO.userError s!"Missing theorems {required}")
  IO.println s!"Replay OK. {total} safe declarations, including {thms} theorem declarations. No new axioms or placeholders."
