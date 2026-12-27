import Lean

/- Standalone audit executable. No proof module imports this file. -/
open Lean

private def audit (env : Kernel.Environment) (origins : Std.HashMap Name String)
    (target : Name) : IO Unit := do
  unless origins.contains target do
    throw <| IO.userError s!"missing local target {target}"
  let some (.thmInfo _) := env.find? target |
    throw <| IO.userError s!"expected theorem {target}"
  let mut seen : NameSet := {}
  let mut pending := #[target]
  let mut dependencies : NameSet := {}
  let mut files : Std.HashSet String := {}
  let mut localCount := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"unresolved {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"nonlogical dependency {n}"
    if let some file := origins[n]? then
      files := files.insert file
      localCount := localCount + 1
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
      dependencies := dependencies.insert n
    for used in ci.getUsedConstantsAsSet do
      unless seen.contains used do pending := pending.push used
  IO.println s!"Closure {target} local={localCount} modules={files.size} axioms={dependencies.toList}"
  IO.println s!"Sources {target} {String.intercalate " " files.toList.mergeSort}"

/-- Check the extension in the already verified base environment. -/
def main (args : List String) : IO Unit := do
  let dir :: rest := args | throw <| IO.userError "expected build directory"
  let files := rest.takeWhile (· != "targets")
  let "targets" :: checks := rest.drop files.length |
    throw <| IO.userError "expected targets separator"
  if files.isEmpty || checks.isEmpty then throw <| IO.userError "empty audit"
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `RealRectangle}] {} 0
  let mut env := base.toKernelEnv
  let mut origins : Std.HashMap Name String := {}
  let mut done : NameSet := {}
  for id in files do
    if id.isEmpty || !id.toList.all Char.isAlphanum || done.contains id.toName then
      throw <| IO.userError s!"bad module id {id}"
    IO.println s!"Replay {id}"
    (← IO.getStdout).flush
    unless id == "Effective" do
      throw <| IO.userError "only the extension belongs in this replay"
    let path := (System.FilePath.mk dir) / (id ++ ".olean")
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"no payload {id}"
    for imp in data.imports do
      unless imp.module == `Init || imp.module == `RealRectangle do
        throw <| IO.userError s!"dependency out of order {imp.module} in {id}"
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError s!"misaligned constants in {id}"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut logical := 0
    let mut generated := 0
    for name in data.constNames, ci in data.constants do
      if name != ci.name || cs.contains name then
        throw <| IO.userError s!"constant identity mismatch in {id} at {name}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"axiom declaration {name}"
      if ci.isUnsafe || ci.isPartial then
        generated := generated + 1
        IO.println s!"Nonlogical {id} {name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
      else
        logical := logical + 1
        if ci.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"incomplete proof at {name}"
      cs := cs.insert name ci
    env ← env.replay cs
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then continue
      let some actual := env.find? ci.name |
        throw <| IO.userError s!"missing replay result {ci.name}"
      if actual.type != ci.type then
        throw <| IO.userError s!"type changed at {ci.name}"
      origins := origins.insert ci.name id
    done := done.insert id.toName
    IO.println s!"KernelChecked {id} declarations={logical} skipped={generated}"
  for n in checks do
    audit env origins n.toName
  IO.println s!"ReplayOK files={files.length} goals={checks.length}"
