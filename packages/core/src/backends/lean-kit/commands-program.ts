/**
 * The Lean program the refuted-SPOT check reads a proof file's commands with (see refuteCheck in
 * ../lemmascript/trust.ts), as `lake env lean --run <program> <kind> <file> <module> [<import>=<module>...]`, or as the
 * native program pdd-kit builds from it (helpers.ts), `lake env <program> <kind> <file> <module> [<import>=<module>...]`.
 * It sets Lean's search path from the toolchain's sysroot, which `lake env` names, and the `LEAN_PATH` it sets, as
 * `lean --run` does before it runs a program, so both read the same modules. It imports what the file's header does,
 * each `<import>` as its `<module>`, and `<module>` too when the header doesn't. It then parses the file one command at a
 * time, as Lean's frontend does: each with the environment and scope the commands before it left. It elaborates every
 * command but those of syntax kind `<kind>`, so the commands after one parse with the syntax, notation and `open`s it
 * declares. Its first JSON line gives the byte after the header's last token (0 when it has none), the range of each
 * import it read as another module, with that module, and whether it added `<module>`, which it imports after the
 * header's own. Each next line is a command: the commands its `in`s chain (`a in b in c` as `a`, `b` and `c`), each with
 * its syntax kind and the UTF-8 byte range of its source, and for a command of `<kind>` the ranges of its arguments too.
 * The last line counts the commands. The first error Lean reports reading the file, or elaborating a command it
 * elaborates, is printed in their place, with its line, and the program exits 1.
 *
 * It imports nothing, since the committed trust gate carries it.
 */
export const leanCommandsProgram = [
  "import Lean",
  "open Lean Elab",
  "",
  "/-- `stx`'s source, as the UTF-8 byte offsets of its first token's first byte and of the byte after its last token. -/",
  "def range (stx : Syntax) : Json :=",
  "  match stx.getPos?, stx.getTailPos? with",
  "  | some start, some stop => toJson [start.byteIdx, stop.byteIdx]",
  "  | _, _ => Json.null",
  "",
  "/-- The commands `a in b in c` chains, in order: `a`, `b` and `c`. Any other command alone. -/",
  "partial def chained (stx : Syntax) : Array Syntax :=",
  "  if stx.isOfKind ``Parser.Command.in then chained stx[0] ++ chained stx[2] else #[stx]",
  "",
  "/-- An error Lean reports, as the line it prints. -/",
  "def failed (message : Message) : IO Json := do",
  "  return Json.mkObj [(\"error\", Json.mkObj [(\"line\", toJson message.pos.line), (\"column\", toJson message.pos.column), (\"text\", toJson (← message.data.toString))])]",
  "",
  "def main (args : List String) : IO UInt32 := do",
  "  let proof :: path :: required :: renames := args",
  "    | IO.eprintln \"usage: lean --run PddKitCommands.lean <the syntax kind of the commands to leave out> <file> <a module it imports> [<module>=<the module to import for it>...]\"; return 2",
  "  initSearchPath (← findSysroot)",
  "  unsafe enableInitializersExecution",
  "  let input ← IO.FS.readFile path",
  "  let inputCtx := Parser.mkInputContext input path",
  "  let (header, start, messages) ← Parser.parseHeader inputCtx",
  "  let mapping := renames.filterMap fun rename => match rename.splitOn \"=\" with",
  "    | [source, target] => some (Name.mkSimple source, target)",
  "    | _ => none",
  "  let renamed := header.raw[2].getArgs.filterMap fun stx => do",
  "    let name ← (stx.getArgs.filter (·.isIdent)).back?",
  "    (mapping.lookup name.getId).map fun target => Json.mkObj [(\"range\", range name), (\"module\", toJson target)]",
  "  let imports := (headerToImports header).map fun i => { i with module := ((mapping.lookup i.module).map Name.mkSimple).getD i.module }",
  "  let added := !imports.any (·.module == Name.mkSimple required)",
  "  let (env, messages) ← processHeaderCore (HeaderSyntax.startPos header) (if added then imports.push { module := Name.mkSimple required } else imports) (HeaderSyntax.isModule header) {} messages inputCtx",
  "  if let some message := messages.toList.find? (·.severity == .error) then",
  "    IO.println (← failed message).compress",
  "    return 1",
  "  IO.println (Json.mkObj [(\"header\", toJson ((header.raw.getTailPos?.map (·.byteIdx)).getD 0)), (\"renamed\", toJson renamed), (\"added\", toJson added)]).compress",
  "  let mut state := Command.mkState env {} {}",
  "  let mut parser := start",
  "  let mut count := 0",
  "  repeat",
  "    let scope := state.scopes.head!",
  "    let context : Parser.ParserModuleContext := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }",
  "    let (command, next, parsed) := Parser.parseCommand inputCtx context parser {}",
  "    if let some message := parsed.toList.find? (·.severity == .error) then",
  "      IO.println (← failed message).compress",
  "      return 1",
  "    if Parser.isTerminalCommand command then break",
  "    let parts := chained command",
  "    let last := parts.back!",
  "    let shown := parts.map fun part => Json.mkObj [(\"kind\", toJson part.getKind.toString), (\"range\", range part)]",
  "    count := count + 1",
  "    if last.getKind.toString == proof then",
  "      IO.println (Json.mkObj [(\"parts\", toJson shown), (\"args\", toJson (last.getArgs.map range))]).compress",
  "    else",
  "      IO.println (Json.mkObj [(\"parts\", toJson shown)]).compress",
  "      let context : Command.Context := { fileName := path, fileMap := inputCtx.fileMap, cmdPos := parser.pos, snap? := none, cancelTk? := none }",
  "      match ← EIO.toIO' (((Command.elabCommandTopLevel command : Command.CommandElabM Unit) context).run state) with",
  "      | .ok ((), after) =>",
  "        if let some message := after.messages.reportedPlusUnreported.toList.find? (·.severity == .error) then",
  "          IO.println (← failed message).compress",
  "          return 1",
  "        state := after",
  "      | .error (error : Exception) =>",
  "        IO.println (Json.mkObj [(\"error\", Json.mkObj [(\"text\", toJson (← error.toMessageData.toString))])]).compress",
  "        return 1",
  "    parser := next",
  "  IO.println (Json.mkObj [(\"commands\", toJson count)]).compress",
  "  return 0",
];
