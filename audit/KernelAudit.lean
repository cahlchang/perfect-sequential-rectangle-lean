import Std
import Lean.Environment
import Lean.Replay
import Lean.Data.Json

/- Load the project as data. Only fresh copies of Init and Std supply the
   initial proof environment. Executable drivers are checked separately. -/
open Lean

namespace CrossCheck

abbrev Origins := Std.HashMap Name String

def guardIO (b : Bool) (msg : String) : IO Unit := do
  unless b do throw <| IO.userError msg

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def forbidden (n : Name) : Bool :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n

def nameList (ns : NameSet) : List String :=
  (ns.toList.map toString).mergeSort

def record (out : IO.FS.Handle) (fields : List (String × Json)) : IO Unit :=
  out.putStrLn (Json.mkObj fields).compress

def visit (env : Kernel.Environment) (owners : Origins)
    (goal : Name) (output : System.FilePath) : IO Unit := do
  let some (.thmInfo t) := env.find? goal | throw <| IO.userError s!"missing theorem {goal}"
  guardIO (t.levelParams.isEmpty && t.type.isAppOf `Exists) s!"not a closed existential: {goal}"
  let graph ← IO.FS.Handle.mk output .write
  let mut queue := #[goal]
  let mut done : NameSet := {}
  let mut deps : NameSet := {}
  let mut groups : Std.HashSet String := {}
  let mut localCount := 0
  let mut edges := 0
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if done.contains n then continue
    done := done.insert n
    let some decl := env.find? n | throw <| IO.userError s!"missing dependency {n}"
    guardIO (!decl.isUnsafe && !decl.isPartial && !forbidden n) s!"nonlogical reference {n}"
    if decl.isAxiom then
      guardIO (allowed.contains n) s!"axiom outside allowlist: {n}"
      deps := deps.insert n
    let owner := owners[n]?.getD "@stdlib"
    if owner != "@stdlib" then
      localCount := localCount + 1
      groups := groups.insert owner
    let refs := decl.getUsedConstantsAsSet
    edges := edges + refs.size
    record graph [("name",toJson n.toString),("module",toJson owner),
      ("axiom",toJson decl.isAxiom),("unsafe",toJson decl.isUnsafe),
      ("partial",toJson decl.isPartial),("refs",toJson (nameList refs))]
    for m in refs do
      if !done.contains m then queue := queue.push m
  graph.flush
  guardIO (done.contains `PSR.rectangle_with_effective_transfers) "transfer theorem not reached"
  IO.println s!"Reach {goal} all={done.size} project={localCount} modules={groups.size} edges={edges} axioms={String.intercalate "," (nameList deps)}"

def checkSignature (env : Kernel.Environment) : IO Unit := do
  let some (.thmInfo a) := env.find? `PSR.rectangle_with_effective_transfers
    | throw <| IO.userError "absent final theorem"
  let some (.thmInfo b) := env.find? `PSR.auditSignature
    | throw <| IO.userError "absent type witness"
  guardIO (a.levelParams.isEmpty && b.levelParams.isEmpty && a.type == b.type)
    "final theorem type mismatch"
  guardIO (b.value.getUsedConstantsAsSet.contains a.name) "type witness does not use final proof"
  IO.println "Signature checked by expression equality."

def replayFiles (dir out : System.FilePath) (units : List String) (tool : Bool) : IO Unit := do
  let libs : Array Import := if tool then
    #[{module := `Init}, {module := `Std}, {module := `Lean.Environment},
      {module := `Lean.Replay}, {module := `Lean.Data.Json}]
    else #[{module := `Init}, {module := `Std}]
  let base ← importModules libs {} 0
  let mut env := base.toKernelEnv
  let mut owners : Origins := {}
  let mut done : NameSet := {}
  let mut excluded : NameSet := {}
  let mut total := 0
  for unit in units do
    guardIO (!unit.isEmpty && unit.toList.all Char.isAlphanum && !done.contains unit.toName)
      s!"invalid or repeated module: {unit}"
    let parts ← readModuleDataParts #[dir / (unit ++ ".olean")]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"no data: {unit}"
    for imp in data.imports do
      guardIO ((tool && imp.module == `Lean) || libs.any (fun x => x.module == imp.module) ||
        done.contains imp.module)
        s!"undeclared or late import: {unit} {imp.module}"
    guardIO (data.constNames.size == data.constants.size) s!"misaligned: {unit}"
    let mut table : Std.HashMap Name ConstantInfo := {}
    let mut others := 0
    for n in data.constNames, d in data.constants do
      guardIO (n == d.name && !table.contains n && !excluded.contains n)
        s!"bad declaration identity: {unit} {n}"
      guardIO (!d.isAxiom && !forbidden n) s!"untrusted declaration: {unit} {n}"
      if d.isUnsafe || d.isPartial then
        excluded := excluded.insert n
        others := others + 1
        IO.println s!"Excluded {unit} {n} unsafe={d.isUnsafe} partial={d.isPartial}"
      else
        for ref in d.getUsedConstantsAsSet do
          guardIO (!forbidden ref) s!"unverified reference: {unit} {n} {ref}"
        table := table.insert n d
    env ← env.replay table
    for (n, d) in table do
      let some got := env.find? n | throw <| IO.userError s!"not replayed: {n}"
      guardIO (got.type == d.type && got.levelParams == d.levelParams &&
        got.value? true == d.value? true && !got.isUnsafe && !got.isPartial && !got.isAxiom)
        s!"replay mismatch: {unit} {n}"
      owners := owners.insert n unit
    total := total + table.size
    done := done.insert unit.toName
    IO.println s!"Replayed {unit} logical={table.size} runtime={others}"
    (← IO.getStdout).flush
  unless tool do
    checkSignature env
    visit env owners `PSR.rectangle_with_effective_transfers (out / "original.jsonl")
    visit env owners `Independent.prize (out / "prize.jsonl")
  IO.println s!"ReplayComplete units={done.size} logical={total} runtime={excluded.size}"

end CrossCheck

def main (args : List String) : IO Unit := do
  let mode :: dir :: out :: units := args | throw <| IO.userError "mode, input, output and modules required"
  CrossCheck.guardIO ((mode == "proof" && !units.isEmpty) || (mode == "driver" && units.length == 1))
    "expected a proof sequence or one isolated driver"
  initSearchPath (← findSysroot)
  CrossCheck.replayFiles dir out units (mode == "driver")
