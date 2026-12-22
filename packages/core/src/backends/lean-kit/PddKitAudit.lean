/-
pdd-kit's Lean audit. Run it in a built Lake project with
`lake env lean --run PddKitAudit.lean [--build-root <dir>... | --all-packages] <modules...>`.
It loads the compiled modules as data with `importModules`, without elaborating any project command and without
running project initializers, so project macros and notation can't change what it reports. For every constant of
every loaded module whose .olean lies under the project's `.lake/build`, or under one of the `--build-root`
directories when any are given, or anywhere but Lean's own toolchain with `--all-packages` (every Lake package the
modules load, path and git dependencies at any depth included), it prints one JSON line: the name, its kind,
its type and (for everything but theorems) its value printed with `pp.all`, the project constants those use, whether
it carries `@[extern]` or `@[implemented_by]`, and the axioms Lean's `collectAxioms` finds, `sorryAx` included. After
a theorem `<f>.spec` whose type Lean's kernel finds definitionally equal to the value of the project's def
`<f>.spec_triple`, as `example : <f>.spec_triple := <f>.spec` would check it, one more line names the two. The last
line counts the constants printed.

A compiled .olean is whatever wrote it, so loading one proves nothing: a declaration added with `debug.skipKernelTC`
was never kernel-checked. So, as lean4checker does, every printed constant and every constant outside Lean's own
toolchain it reaches is then replayed through Lean's kernel with its default options, on top of the toolchain's own
modules alone. If the kernel rejects any of them, the audit says why on standard error and exits 3.

With `--request <modules...>` for each of several requests, one run audits each request's modules as a run on them
alone would, in an environment of their own, and frames what it prints: a line naming the request and its modules,
the lines that run would print, then `{"replayed":<request>}` once the kernel accepts its constants, and after the
last request `{"requests":<count>}`. The imports the requests' first modules start with are imported once for all of
them, and each request's environment is made from them, used only when it is the one its own import makes; the
toolchain's modules are imported once for each list of them the requests reach. A run whose requests start with no
import in common but `Init`, which Lean adds to every header, or a request whose environment isn't the one its own
import makes, exits 4 before printing its frame, so that each request is audited in a run of its own instead, which
frees what it imported when it ends. It stops at the first request the kernel rejects, exiting 3, so a reader credits
the frames only after the run exits 0 with its last line.
-/
import Lean
open Lean Meta

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- Lean's toolchain modules `toolchain` alone, imported afresh, as the kernel's base for checking a project again. -/
def toolchainBase (toolchain : Array Name) : IO Kernel.Environment :=
  return (← importModules (toolchain.map fun module => { module := module }) {}).toKernelEnv

/--
Replays `names`, and every constant they reach that isn't in `base`, Lean's toolchain modules alone
(`toolchainBase`), through Lean's kernel with its default options on top of those modules. Returns why the kernel
rejects one, or none when it accepts them all.
-/
def kernelRecheck (env : Environment) (base : Kernel.Environment) (names : Array Name) : IO (Option String) := do
  let mut pending := names
  let mut seen : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let next := pending.back!
    pending := pending.pop
    if seen.contains next then continue
    seen := seen.insert next
    if (base.find? next).isSome then continue
    let some info := env.find? next
      | return some s!"Lean's kernel can't check the project again: {next} isn't in the environment"
    constants := constants.insert next info
    let related : Array Name := match info with
      | .inductInfo family => family.all.toArray ++ family.ctors.toArray
      | .ctorInfo ctor => #[ctor.induct]
      | .recInfo recursor => recursor.all.toArray
      | _ => #[]
    for used in info.getUsedConstantsAsSet.toArray ++ related do
      if !seen.contains used then pending := pending.push used
  try
    discard <| base.replay constants
    return none
  catch error =>
    return some s!"Lean's kernel rejects a project declaration when it checks it again with its default options: {String.join ((toString error).toList.take 300 |>.map toString)}"

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

def printOptions : Options :=
  ({} : Options)
    |>.setBool `pp.all true
    |>.setBool `pp.fullNames true
    |>.setBool `pp.deepTerms true
    |>.setBool `pp.proofs true
    |>.set `pp.maxSteps (1000000000 : Nat)

def pretty (env : Environment) (expr : Expr) : IO String := do
  let context : Core.Context := { fileName := "<pdd-kit-audit>", fileMap := default, options := printOptions, maxHeartbeats := 0 }
  let (format, _) ← ((ppExpr expr).run' {} {}).toIO context { env }
  return format.pretty 1000000000

/--
The def `<f>.spec_triple` that the theorem `<f>.spec` states, when both are `project` constants, share their universe
parameters, and Lean's kernel finds the theorem's type definitionally equal to the def's value: the check
`example : <f>.spec_triple := <f>.spec` makes. Printed types can differ where the two are equal, as in the names of
the matchers each declaration generates for itself.
-/
def statedTriple (env : Environment) (project : NameSet) (name : Name) (info : ConstantInfo) : Option Name :=
  match info, name with
  | .thmInfo thm, .str parent "spec" =>
    let triple := Name.str parent "spec_triple"
    match env.find? triple with
    | some (.defnInfo defn) =>
      if project.contains triple && defn.levelParams == thm.levelParams
          && Kernel.isDefEqGuarded env {} thm.type defn.value then some triple else none
    | _ => none
  | _, _ => none

/-- What the arguments ask for: the `--build-root` directories, whether `--all-packages` was given, and the modules of each request. -/
structure Args where
  roots : Array String := #[]
  allPackages : Bool := false
  /-- One request, the modules the arguments name, or one for each `--request` and the modules after it. -/
  requests : Array (Array String) := #[]
  batch : Bool := false

/-- The arguments read, or none when they don't read. -/
def parseArgs : List String → Args → Option Args
  | [], args => some args
  | "--build-root" :: dir :: rest, args => parseArgs rest { args with roots := args.roots.push dir }
  | "--build-root" :: [], _ => none
  | "--all-packages" :: rest, args => parseArgs rest { args with allPackages := true }
  | "--request" :: rest, args =>
    if !args.batch && !args.requests.isEmpty then none
    else parseArgs rest { args with batch := true, requests := args.requests.push #[] }
  | module :: rest, args =>
    if args.batch then parseArgs rest { args with requests := args.requests.modify (args.requests.size - 1) (·.push module) }
    else parseArgs rest { args with requests := if args.requests.isEmpty then #[#[module]] else args.requests.modify 0 (·.push module) }

/--
Prints what the audit reads in `env`, the modules `imports` load: a line for each project module and each project
constant, a `states` line after each theorem that states its triple, and the closing count. Returns the project's
constants and the toolchain's modules, in the order `env` loads them, for the kernel to check again.
-/
def printAudit (env : Environment) (roots : Array String) (allPackages : Bool) : IO (Array Name × Array Name) := do
  let defaultRoot := (← IO.currentDir) / ".lake" / "build"
  let rootDirs := if roots.isEmpty then #[defaultRoot] else roots.map System.FilePath.mk
  let separator := System.FilePath.pathSeparator.toString
  let buildRoots ← rootDirs.mapM fun dir => return (← IO.FS.realPath dir).normalize.toString ++ separator
  let toolchain := (← IO.FS.realPath ((← findSysroot) / "lib" / "lean")).normalize.toString ++ separator
  let audited (olean : System.FilePath) :=
    if allPackages then !olean.toString.startsWith toolchain else buildRoots.any (olean.toString.startsWith ·)
  let mut project : NameSet := {}
  let mut owned : Array (Name × Name) := #[]
  let mut toolchainModules : Array Name := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[index]
    let olean := (← IO.FS.realPath (← findOLean module)).normalize
    if olean.toString.startsWith toolchain then toolchainModules := toolchainModules.push module
    if audited olean then
      IO.println (Json.compress (Json.mkObj [("module", toJson module)]))
      for name in env.header.moduleData[index]!.constNames do
        project := project.insert name
        owned := owned.push (name, module)
  let uses (expr : Expr) : Array Name := (expr.getUsedConstants.filter project.contains).qsort Name.lt
  let mut printed := 0
  for (name, module) in owned.qsort (fun a b => Name.lt a.1 b.1) do
    let some info := env.find? name | continue
    let (value, valueUses) ← match info with
      | .thmInfo _ => pure (Json.null, #[])
      | .inductInfo family =>
        pure (Json.str s!"inductive {family.numParams} {family.numIndices} {family.ctors}", family.ctors.toArray.qsort Name.lt)
      | _ => match info.value? (allowOpaque := true) with
        | some expr => pure (Json.str (← pretty env expr), uses expr)
        | none => pure (Json.null, #[])
    let axioms : Array Name := Id.run ((collectAxioms (m := StateM Environment) name).run' env)
    IO.println (Json.compress (Json.mkObj [
      ("name", toJson name),
      ("user_name", toJson ((privateToUserName? name).getD name)),
      ("module", toJson module),
      ("kind", kindOf info),
      ("declared", toJson (declRangeExt.find? (level := .server) env name).isSome),
      ("levels", toJson info.levelParams),
      ("type", ← pretty env info.type),
      ("value", value),
      ("type_uses", toJson (uses info.type)),
      ("value_uses", toJson valueUses),
      ("extern", toJson (isExtern env name)),
      ("implemented_by", toJson ((Compiler.getImplementedBy? env name).map toString)),
      ("axioms", toJson axioms)]))
    if let some triple := statedTriple env project name info then
      IO.println (Json.compress (Json.mkObj [("states", Json.mkObj [("theorem", toJson name), ("def", toJson triple)])]))
    printed := printed + 1
  IO.println (Json.compress (Json.mkObj [("constants", toJson printed)]))
  return (owned.map (·.1), toolchainModules)

/-- The imports the .olean of `module` names, as the import reads them to load what it needs. -/
def headerImports (module : Name) : IO (Array Import) := do
  let (data, _) ← readModuleData (← findOLean module)
  return data.imports

/-- The longest run of imports both `first` and `second` start with, flags and all. -/
def commonStart (first second : Array Import) : Array Import := Id.run do
  let mut common := #[]
  for index in [0:min first.size second.size] do
    if first[index]! == second[index]! then common := common.push first[index]! else break
  return common

/--
The modules `importModules imports {}` loads, in its order, each with the import that first reaches it: Lean's
`importModulesCore` at its default level (`private`) visits each import in turn, the imports of a module it hasn't
loaded yet before that module, and loads each module once. `dataOf` gives each module's data; none when an import
reaches a module it doesn't hold.
-/
partial def isolatedOrder (dataOf : Std.HashMap Name ModuleData) (imports : Array Import) : Option (Array Import) :=
  (visit imports ({}, #[])).map (·.2)
where
  visit (imports : Array Import) : NameSet × Array Import → Option (NameSet × Array Import)
    | (seen, order) => do
      let mut seen := seen
      let mut order := order
      for i in imports do
        if seen.contains i.module then continue
        seen := seen.insert i.module
        let data ← dataOf[i.module]?
        (seen, order) ← visit data.imports (seen, order)
        order := order.push i
      return (seen, order)

/--
Whether `env`, which the import of `imports` went on to make from a state another import left, is the environment
`importModules imports {}` makes from nothing: the same modules, in the same order, each reached by the same import
and loaded at the level that one loads it at (everything, with its IR, as `private` loads every module).
-/
def importedAlone (env : Environment) (imports : Array Import) : Bool := Id.run do
  let mut dataOf : Std.HashMap Name ModuleData := {}
  for h : index in [0:env.header.moduleNames.size] do
    dataOf := dataOf.insert env.header.moduleNames[index] env.header.moduleData[index]!
  let some expected := isolatedOrder dataOf imports | return false
  let modules := env.header.modules
  if env.header.imports != imports || expected.size != modules.size || env.header.moduleNames.size != modules.size then return false
  for h : index in [0:modules.size] do
    let loaded := modules[index]
    let wanted := expected[index]!
    unless loaded.module == wanted.module && env.header.moduleNames[index]! == wanted.module && loaded.isMeta == wanted.isMeta
        && loaded.importAll && !loaded.isExported && loaded.irPhases == .all && loaded.hasData do
      return false
  return true

/--
Audits each request's modules in turn, each framed by its own lines. The imports every request's first module starts
with are imported once, and each request's environment is made on top of them, used only when it is the one an import
of its modules alone makes (`importedAlone`). Lean's toolchain modules, the kernel's base, are imported once for each
distinct list of them. Exits 4 when the requests start with no import in common but `Init`, or a request's environment
isn't the one its own import makes: each request is then audited in a run of its own, which frees what it imported when
it ends, where this run would keep every request's imports until its end. Lean adds `Init` to every header but a
`prelude` module's, so sharing it alone saves little, and requests that each go on to import much would add up. Stops at
the first request the kernel rejects, exiting 3.
-/
def auditBatch (args : Args) : IO UInt32 := do
  let requests := args.requests.map (·.map String.toName)
  for request in requests do
    for module in request do
      if module matches .anonymous then
        throw <| IO.userError "import failed, trying to import module with anonymous name"
  let starts ← requests.mapM fun request => headerImports request[0]!
  let common := starts.foldl (init := starts[0]!) commonStart
  if common.all (·.module == `Init) then
    IO.eprintln "the requests' first modules start with no import in common but Init: audit each in a run of its own"
    return 4
  let (_, shared) ← withImporting (importModulesCore common).run
  let mut bases : Array (Array Name × Kernel.Environment) := #[]
  for h : index in [0:requests.size] do
    let imports := requests[index].map fun module => { module := module }
    let env ← withImporting do
      let (_, s) ← (importModulesCore imports).run shared
      finalizeImport s imports {} 0 (leakEnv := false) (loadExts := false)
    unless importedAlone env imports do
      IO.eprintln s!"request {index}'s environment isn't the one an import of its modules alone makes: audit each in a run of its own"
      return 4
    IO.println (Json.compress (Json.mkObj [("request", toJson index), ("modules", toJson requests[index])]))
    let (owned, toolchainModules) ← printAudit env args.roots args.allPackages
    let base ← match bases.find? (·.1 == toolchainModules) with
      | some (_, base) => pure base
      | none => do
        let base ← toolchainBase toolchainModules
        bases := bases.push (toolchainModules, base)
        pure base
    if let some problem ← kernelRecheck env base owned then
      IO.eprintln problem
      return 3
    IO.println (Json.compress (Json.mkObj [("replayed", toJson index)]))
  IO.println (Json.compress (Json.mkObj [("requests", toJson requests.size)]))
  return 0

def main (args : List String) : IO UInt32 := do
  let usage := "usage: lake env lean --run PddKitAudit.lean [--build-root <dir>... | --all-packages] (<modules...> | --request <modules...>...)"
  let some parsed := parseArgs args {}
    | IO.eprintln usage; return 2
  if parsed.requests.isEmpty || parsed.requests.any (·.isEmpty) || (parsed.allPackages && !parsed.roots.isEmpty) then
    IO.eprintln usage
    return 2
  initSearchPath (← findSysroot)
  if parsed.batch then return ← auditBatch parsed
  let env ← importModules (parsed.requests[0]!.map fun module => { module := module.toName }) {}
  let (owned, toolchainModules) ← printAudit env parsed.roots parsed.allPackages
  match ← kernelRecheck env (← toolchainBase toolchainModules) owned with
  | none => return 0
  | some problem =>
    IO.eprintln problem
    return 3
