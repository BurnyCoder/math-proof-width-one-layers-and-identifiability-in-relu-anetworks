import Lean

/-!
Run after building the project. This script uses the Lean kernel again,
starting with an environment containing only the external imports.
It rejects extra axioms and checks that every named result was replayed.
-/
open Lean

def replayOne (env : Environment) (name : Name) (data : ModuleData) : IO Environment := do
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    -- The compiler produces unsafe code-generation helpers. The kernel
    -- uses only the safe declarations, exactly as in Environment.replay.
    if c.isPartial || c.isUnsafe then continue
    if c.isAxiom then throw <| IO.userError s!"unexpected axiom {c.name}"
    if c.getUsedConstantsAsSet.contains ``sorryAx then
      throw <| IO.userError s!"incomplete proof in {c.name}"
    if env.contains c.name then throw <| IO.userError s!"duplicate declaration {c.name}"
    decls := decls.insert c.name c
  let res ← Environment.replay decls env
  for (decl, _) in decls do
    if !res.contains decl then throw <| IO.userError s!"missing declaration {decl}"
  IO.println s!"{name}: replayed {decls.size} declarations"
  return res

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (base, _) ← readModuleData (← findOLean `WidthOne)
  let initial ← importModules base.imports {}
  let env ← replayOne initial `WidthOne base
  for name in [`WidthOne.real_family_in_fiber, `WidthOne.conjecture_one_part_one,
               `WidthOne.neg_conjecture_one_part_two, `WidthOne.pair_no_identifiable,
               `WidthOne.Ramp.exactly_two, `WidthOne.Ramp.two_can_be_finite] do
    let some (.thmInfo _) := env.find? name
      | throw <| IO.userError s!"missing theorem {name}"
    IO.println s!"confirmed {name}"
