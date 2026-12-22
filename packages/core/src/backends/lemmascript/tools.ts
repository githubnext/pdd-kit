import { lstat, readFile } from "node:fs/promises";
import { basename, isAbsolute, relative, resolve, sep } from "node:path";

import { defaultMaxStdoutBytes, runProcess, tail } from "../../workflows/lib/processes.ts";
import { sh } from "../../shell-lines.ts";
import { leanAuditsFrom, runLeanAudits, type LeanAudit } from "../lean-kit/audit.ts";
import { auditGroups } from "../lean-kit/audit-batch.ts";
import { describeAxioms } from "../lean-kit/axioms.ts";
import { pinnedLeanEnvironment, pinnedLeanInstalled } from "../lean-kit/elan.ts";
import { leanMarkers } from "../lean-kit/markers.ts";
import { leanBase, leanFile, leanModule } from "./lean-modules.ts";
import { programOnPath } from "../path-program.ts";
import { UsageError, type ToolHelp } from "../tool-help.ts";
import type { BackendGate, BackendTool, GateResult } from "../types.ts";
import { justifiedLine } from "../../trust/ledger.ts";
import { trustGateTool, trustTool } from "../trust-kit/tools.ts";
import { accessorProblemsIn, plainDataAssumption } from "./accessors.ts";
import { closureProblems } from "./closures.ts";
import { defaultProblems } from "./defaults.ts";
import { faithfulAssumptionsIn, faithfulClauseProblemsIn, faithfulProblemsIn } from "./faithful.ts";
import { changeProblems, withSharedLscPrograms } from "./mutations.ts";
import type { ExtractedFunction } from "./mutations.mjs";
import { declaresUnion, unionFieldProblems } from "./union-fields.ts";
import { driftOf, generateLean, lscExtract, lscPin, pinnedLsc, runLsc, type LscRun } from "./lsc.ts";
import type { LscRunner } from "./lsc-gen.ts";
import { hasProveCorrect } from "./prove-correct-rules.ts";
import { tsMarkers } from "./markers.ts";
import { lakePackage, type GateAudit } from "./trust.ts";
import { gateReportAudit, gateReportShown } from "./gate-report-rules.ts";
import { fromRelative } from "../../path-rules.ts";
import { inFingerprint, worktreeState } from "../../progress/receipts.ts";
import { printedPath, printedTail } from "../../workflows/lib/printed-path.ts";
import { realPathAsStored } from "../../workflows/lib/repository-paths.ts";

const read = (path: string) => readFile(path, "utf8").catch(() => undefined);

/** The project's root as the build's lake_package finds it: git's top level, asked of the git PATH's absolute folders name, else `cwd`. */
async function projectRoot(cwd: string, signal: AbortSignal): Promise<string> {
  const git = programOnPath("git");
  const top = git === undefined ? undefined : await runProcess([git, "-C", cwd, "rev-parse", "--show-toplevel"], { cwd, timeoutMs: 60_000, signal });
  return top?.exit_code === 0 && top.stdout.trim() ? top.stdout.trim() : cwd;
}

const reportHelp: ToolHelp = {
  summary: "Runs lsc on a unit's TypeScript files and reports specs, warnings, drift, and soundness checks.",
  usage: "pdd-kit tool lemmascript report [--axioms] <file.ts>...",
  details: [
    "Prints lsc extract functions and clauses, lsc warnings, non-literal default parameters, claimcheck gaps, generated-file drift against committed Lean, //@ trust markers, mutable closure captures, module-scope state, union reads and bindings outside the allowlist lsc translates soundly, hand-written Lean markers, and which functions have prove_correct.",
    "The files named make one unit, as the backend's check and `trust` read them: a function one of them imports from another is checked in that file, not reported as module-scope state. A SPOT file's code file beside it is in the unit too. With more than one file, each file's report starts with `== <file.ts>`.",
  ],
  arguments: [
    { term: "<file.ts>...", description: "The TypeScript files of one unit to inspect." },
  ],
  options: [
    { term: "--axioms", description: "If set, also runs Lean's axiom audit on the built modules beside the file." },
  ],
  exitCodes: [
    { term: "0", description: "Ran lsc checks and printed the report." },
    { term: "1", description: "lsc isn't installed, or running lsc or reading the project failed." },
    { term: "2", description: "An argument or option was missing, or wasn't recognized." },
  ],
  example: "pdd-kit tool lemmascript report src/clamp.ts --axioms",
  expectedOutput: "lsc <version>\nLean (version ...)\nlsc extract reads 1 function(s) into its model:\n  src/clamp.ts:4 clamp(x: number, lo: number, hi: number): number ...\nThe generated files are what the project holds.\nclaimcheck --claims-only reports no gap.\nclamp: has a prove_correct",
};

const report: BackendTool = {
  describe: reportHelp.summary,
  help: reportHelp,
  run: (args, signal) => withSharedLscPrograms(() => reportUnit(args, signal)),
};

/**
 * The report on the files `args` name, with Lean's axiom audits when `--axioms` is among them or `gate` is given: then
 * `gate` holds Lean's audit of each file the trust gate audited in this process, by the file as the gate read it, which
 * the report reads in place of its own audit of a file where gate-report-rules.ts says it may.
 */
async function reportUnit(args: readonly string[], signal: AbortSignal, gate?: ReadonlyMap<string, GateAudit>): Promise<string> {
  const cwd = process.cwd();
  const names = args.filter(argument => !argument.startsWith("--"));
  if (!names.length) throw new UsageError("Name the TypeScript files of one unit: pdd-kit tool lemmascript report [--axioms] <file.ts>...");
  // The unit the files make together, as the backend's check reads it: each file named, and a SPOT file's code file
  // beside it. An import from a file of the unit is checked there, not taken as state this file depends on.
  const named = names.map(name => resolve(cwd, name));
  const besides = await Promise.all(named.map(async file => {
    const code = file.replace(/\.test(\.[cm]?[jt]sx?)$/, "$1");
    return code !== file && await read(code) !== undefined ? [code] : [];
  }));
  const unit = [...new Set([...named, ...besides.flat()])];
  const lines: string[] = [];
  // The pinned lsc in pdd-kit's tools folder, installed there first when it isn't, as resolution does.
  await pinnedLsc(signal);
  const version = await runLsc(["version"], cwd, signal, 60_000);
  if (!version.ok && version.why.includes("could not start")) throw new Error(`The pinned lsc didn't start: ${version.why}.`);
  lines.push(version.ok ? `lsc ${printedTail(version.stdout.trim())}${version.stdout.trim() === lscPin.version ? "" : `, not the pinned ${lscPin.version}: a different translator is a different claim`}` : `PROBLEM lsc isn't available: ${version.why}`);
  const extracts = new Map<string, Awaited<ReturnType<typeof lscExtract>>>();
  const extractOf = async (file: string) => {
    if (!extracts.has(file)) extracts.set(file, await lscExtract(file, cwd, signal));
    return extracts.get(file)!;
  };
  // The functions lsc extracts from each file of the unit, which the check reads, once for the whole report: one lsc
  // run at a time, each file once, however many files the unit holds.
  const translated = new Map<string, readonly ExtractedFunction[]>();
  for (const file of unit) {
    const extracted = await extractOf(file);
    translated.set(file, "problem" in extracted ? [] : extracted.report.functions);
  }
  const lsc = typedInfoOnce(cwd, signal);
  const axioms = gate !== undefined || args.includes("--axioms");
  const audits = axioms ? await auditsTogether(named, cwd, signal, gate) : new Map<string, LeanAudit>();
  for (const [index, shown] of names.entries()) {
    if (names.length > 1) lines.push(`== ${shown}`);
    lines.push(...await reportFile(named[index]!, shown, unit, translated, extractOf, lsc, axioms, audits, cwd, signal));
  }
  return lines.join("\n");
}

/**
 * The pinned lsc in `cwd`, running `info --typed` of each file at most once, with its function bodies: `--bodies` adds
 * them to the functions and leaves the rest of the report as it is, so the union check and the faithful clause check
 * read one run. Any other command runs each time it is asked.
 */
function typedInfoOnce(cwd: string, signal: AbortSignal): LscRunner {
  const runs = new Map<string, Promise<LscRun>>();
  return (args, options) => {
    const [command, flag, ...rest] = args;
    const files = rest.filter(argument => argument !== "--bodies");
    if (command !== "info" || flag !== "--typed" || files.length !== 1 || options !== undefined) return runLsc(args, cwd, signal, undefined, options);
    const path = resolve(cwd, files[0]!);
    const run = runs.get(path) ?? runLsc(["info", "--typed", "--bodies", path], cwd, signal);
    runs.set(path, run);
    return run;
  };
}

/**
 * The report on one file of `unit`, the files the backend's check reads together, after the lsc version line, with
 * `translated` the functions lsc extracts from each of them.
 */
/** The Lean modules written for `file`, named as lsc names its modules, that are there: its types, def, spec and proof. */
async function leanModulesPresent(file: string): Promise<string[]> {
  const base = leanBase(file, await read(file) ?? "");
  return (await Promise.all((["types", "def", "spec", "proof"] as const).map(async part => await read(leanFile(base, part)) === undefined ? undefined : leanModule(base, part)))).filter((module): module is string => module !== undefined);
}

/** Which file `path` names: its real path, or the path itself where that can't be read. */
const identity = (path: string) => {
  try {
    return realPathAsStored(path);
  } catch {
    return resolve(path);
  }
};

/**
 * Lean's audit of each of `files` whose Lake package holds another of them, by file: the files of one package audited in
 * one run, each in an environment of its own, as each would be alone (runLeanAudits). With `gate`, the audits the trust
 * gate ran in this process, a file's audit is the gate's where gate-report-rules.ts says so: the gate credited it, in the
 * package the report finds for the file, of exactly the modules the report would audit, its output no longer than
 * runProcess keeps of the report's own audit, which would cut a longer one and say so. Every other file is audited
 * as without `gate`.
 */
async function auditsTogether(files: readonly string[], cwd: string, signal: AbortSignal, gate?: ReadonlyMap<string, GateAudit>): Promise<Map<string, LeanAudit>> {
  const root = await projectRoot(cwd, signal);
  const found = await Promise.all(files.map(async file => ({ file, pkg: await lakePackage(file, root) ?? "", modules: await leanModulesPresent(file) })));
  const audits = new Map<string, LeanAudit>();
  const gateAudits = new Map([...gate ?? []].map(([file, audit]) => [identity(file), audit]));
  const fromGate = new Map<string, { file: string; modules: string[]; stdout: string }[]>();
  const own: typeof found = [];
  for (const entry of found) {
    const audit = gateAudits.get(identity(entry.file));
    const sameModules = audit !== undefined && audit.modules.length === entry.modules.length && audit.modules.every((module, at) => module === entry.modules[at]);
    const kept = audit !== undefined && Buffer.byteLength(audit.stdout, "utf8") <= defaultMaxStdoutBytes;
    if (gateReportAudit(audit?.credited === true, kept, audit?.pkg === entry.pkg, sameModules) !== "gate") own.push(entry);
    else fromGate.set(entry.pkg, [...fromGate.get(entry.pkg) ?? [], { file: entry.file, modules: entry.modules, stdout: audit!.stdout }]);
  }
  for (const [pkg, entries] of fromGate) {
    const read = await leanAuditsFrom(pkg, entries);
    if (read === undefined) own.push(...entries.map(entry => ({ file: entry.file, pkg, modules: entry.modules })));
    else for (const [at, entry] of entries.entries()) audits.set(entry.file, read[at]!);
  }
  for (const group of auditGroups(own, entry => entry.pkg, entry => entry.modules)) {
    if (group.length < 2) continue;
    const run = await runLeanAudits(group[0]!.pkg, { signal, requests: group.map(entry => entry.modules) });
    for (const [at, entry] of group.entries()) audits.set(entry.file, run[at]!);
  }
  return audits;
}

async function reportFile(file: string, shown: string, unit: readonly string[], translated: ReadonlyMap<string, readonly ExtractedFunction[]>, extractOf: (file: string) => ReturnType<typeof lscExtract>, lsc: LscRunner, axioms: boolean, audits: ReadonlyMap<string, LeanAudit>, cwd: string, signal: AbortSignal): Promise<string[]> {
  const lines: string[] = [];
  // The pinned toolchain's own lake, run in the unit's own Lake package as its build is: the package the build finds from
  // the project's root, whose lean-toolchain must name that toolchain (see pinnedLeanEnvironment). Never a lake on PATH.
  const pkg = await lakePackage(file, await projectRoot(cwd, signal));
  const lean = pkg === undefined ? await pinnedLeanInstalled() : await pinnedLeanEnvironment(pkg);
  const lakeVersion = "problem" in lean ? undefined : await runProcess([lean.lake, "--version"], { cwd: pkg ?? cwd, timeoutMs: 60_000, signal, env: lean.env });
  lines.push(lakeVersion?.exit_code === 0 ? printedTail(lakeVersion.stdout.trim().split("\n")[0]!)
    : "problem" in lean ? `PROBLEM lake didn't run: ${lean.problem}`
    : "PROBLEM lake isn't available: lsc check would print \"Running lake build...\" and exit 1 with no message");

  const extracted = await extractOf(file);
  if ("problem" in extracted) lines.push(`PROBLEM ${extracted.problem}`);
  else {
    lines.push(`lsc extract reads ${extracted.report.functions.length} function(s) into its model:`);
    for (const entry of extracted.report.functions) lines.push(`  ${shown}:${entry.line} ${entry.name}(${entry.params.map(param => `${param.name}: ${param.tsType}`).join(", ")}): ${entry.returnType}  requires ${JSON.stringify(entry.requires)}  ensures ${JSON.stringify(entry.ensures)}`);
    if (extracted.report.externs.length) lines.push(`externs (bodies not verified): ${extracted.report.externs.map(entry => entry.qualified).join(", ")}`);
    for (const problem of defaultProblems(extracted.report)) lines.push(`DEFAULT ${shown}:${problem.line}: ${problem.detail}`);
    for (const warning of extracted.warnings) lines.push(`WARNING from lsc extract: ${warning}`);
  }
  const generated = await generateLean(file, cwd, signal);
  lines.push(generated.refused !== undefined ? `lsc gen --backend=lean REFUSES it: ${generated.refused}` : `lsc gen --backend=lean wrote ${[...generated.files.keys()].map(path => basename(path)).join(", ") || "nothing"}`);
  for (const warning of new Set(generated.warnings)) lines.push(`WARNING from lsc gen: ${warning}`);
  if (!("problem" in extracted) && generated.refused === undefined && await declaresUnion(lsc, shown)) {
    for (const problem of await unionFieldProblems(shown, cwd, extracted.report, generated.files)) lines.push(`UNION ${shown}${problem.line === undefined ? "" : `:${problem.line}`}: ${problem.detail}`);
  }
  const drift = driftOf(generated);
  lines.push(drift.length ? `DIFFERS from the committed files: ${drift.join(", ")} (a generated file was edited, or the source changed since it was generated)` : "The generated files are what the project holds.");
  const claims = await runLsc(["claimcheck", file, "--claims-only"], cwd, signal);
  if (claims.ok) {
    try {
      const gaps = (JSON.parse(claims.stdout) as { gaps?: { specId: string; reason: string }[] }).gaps ?? [];
      lines.push(gaps.length ? `claimcheck gaps: a //@ contract with no formal clause behind it:\n${gaps.map(gap => `  ${gap.specId}: ${gap.reason}`).join("\n")}` : "claimcheck --claims-only reports no gap.");
    } catch { lines.push(`claimcheck --claims-only printed no JSON: ${printedTail(tail(claims.stdout, 300))}`); }
    for (const warning of claims.warnings) lines.push(`WARNING from lsc claimcheck: ${warning}`);
  } else lines.push(`PROBLEM ${claims.command} failed: ${claims.why}`);

  const source = await read(file);
  if (source === undefined) lines.push(`PROBLEM ${shown} can't be read`);
  else for (const marker of tsMarkers(source)) lines.push(`TS ${shown}:${marker.line}: ${marker.marker}: ${marker.text}`);
  for (const problem of accessorProblemsIn(file, unit)) lines.push(`ACCESSOR ${shown}${problem.line === undefined ? "" : `:${problem.line}`}: ${problem.detail}`);
  lines.push(`ASSUMES ${plainDataAssumption}.`);
  for (const problem of await closureProblems(file, signal, { root: cwd, unit })) lines.push(problem.kind === "unreadable" ? `CLOSURE ${shown}: ${problem.detail}` : `${problem.kind === "closure" ? "CLOSURE" : problem.kind === "scope" ? "SCOPE" : "MODULE STATE"} ${shown}:${problem.line}: ${problem.detail}`);
  for (const problem of faithfulProblemsIn(file)) lines.push(`UNFAITHFUL ${shown}${problem.line === undefined ? "" : `:${problem.line}`}: ${problem.detail}`);
  for (const problem of await faithfulClauseProblemsIn(file, cwd, extracted, lsc)) lines.push(`UNFAITHFUL ${shown}${problem.line === undefined ? "" : `:${problem.line}`}: ${problem.detail}`);
  for (const assumption of faithfulAssumptionsIn(file)) lines.push(`ASSUMES ${shown}:${assumption.line}: ${assumption.detail}`);
  // A call to a function lsc leaves out of a file of the unit is refused.
  for (const problem of changeProblems(file, translated, new Set("problem" in extracted ? [] : extracted.report.externs.map(entry => entry.qualified)), undefined, cwd)) lines.push(`MUTATION ${shown}${problem.line === undefined ? "" : `:${problem.line}`}: ${problem.detail}`);

  // The Lean files written for the file, named as lsc names its modules (after its //@ lean-module when it has one).
  const base = leanBase(file, source ?? "");
  const proof = await read(leanFile(base, "proof"));
  for (const part of ["spec", "proof"] as const) {
    const text = part === "proof" ? proof : await read(leanFile(base, part));
    if (text === undefined) lines.push(`${printedPath(base.name)}.${part}.lean: not there`);
    else for (const marker of leanMarkers(text)) lines.push(`Lean ${printedPath(base.name)}.${part}.lean:${marker.line}: ${marker.marker}: ${marker.text}`);
  }
  if (!("problem" in extracted)) {
    for (const entry of extracted.report.functions) lines.push(proof !== undefined && hasProveCorrect(proof, entry.name) ? `${entry.name}: has a prove_correct` : `NO PROOF ${entry.name}: ${printedPath(base.name)}.proof.lean has no prove_correct ${entry.name}`);
  }
  if (axioms) {
    const present = await leanModulesPresent(file);
    lines.push(...pkg === undefined ? [`No Lake package for ${shown}: no lakefile beside its package.json, so no axiom audit.`]
      : !present.length ? [`No Lean modules beside ${shown}, so no axiom audit.`]
      : "problem" in lean ? [`PROBLEM no axiom audit: ${lean.problem}`]
      : await describeAxioms(pkg, present, signal, { audit: audits.get(file) }));
  }
  return lines;
}

const trustHelp: ToolHelp = {
  summary: "Runs the LemmaScript trust gate over TypeScript files and their Lean proofs, which it builds first.",
  usage: "pdd-kit tool lemmascript trust [--audit <PddKitAudit.lean>] [--root <dir>] <file.ts>…",
  details: [
    "Builds each file's Lean modules with the pinned lake in its Lake package first, and fails when that build fails or a declaration uses `sorry`, so Lean's audit never reads the `.olean` files an earlier build left. Then checks that every function lsc extracts has a proven `<f>.spec` theorem in Lean's kernel audit, rejects unapproved `//@ skip`/`//@ verify`, `sorryAx`, `native_decide`, `@[extern]`, `@[implemented_by]`, and non-standard axioms, requires `// TRUSTED: <why>` directly above every extern or opaque import (with no stray TRUSTED comments), blocks non-test imports of refuted SPOT files, and fails a refuted SPOT that Lean proves with its `//@ skip` off (`NOT REFUTED`). Prints `trust account: justified` only when every check passes.",
  ],
  arguments: [
    { term: "<file.ts>…", description: "One or more verified TypeScript files to audit." },
  ],
  options: [
    { term: "--audit <file>", description: "Path to PddKitAudit.lean run under Lake. Default: the bundled PddKitAudit.lean." },
    { term: "--root <dir>", description: "Repository root used to resolve relative paths. Default: Git top level, else the current directory." },
    { term: "--report", description: "If set, prints after the account, once the run is recorded, the report `pdd-kit tool lemmascript report --axioms` prints of the same files, reading Lean's audits the gate credited instead of running them again. The gate's account, exit code and receipt are the same as without it. When the project's files change while the gate or the report reads them, it prints a line saying so instead." },
  ],
  exitCodes: [
    { term: "0", description: "Trust gate passed (`trust account: justified`)." },
    { term: "1", description: "One or more trust checks failed." },
    { term: "2", description: "An argument or option was missing or invalid." },
  ],
  example: "pdd-kit tool lemmascript trust src/clamp.ts",
  expectedOutput: `assumptions: 0\n${justifiedLine}`,
};

/** The trust gate as `pdd-kit tool lemmascript trust` runs it, without `--report`. */
const trustAlone = trustTool("lemmascript", trustHelp);

/**
 * `pdd-kit tool lemmascript trust`: the trust gate. With `--report`, the gate runs on the other words exactly as without
 * it, its account, exit code and receipt the same; once its run is recorded, it prints the report `report --axioms`
 * prints of the files it was given (gateReport).
 */
const trust: BackendGate = {
  ...trustAlone,
  run: async (args, signal, context) => {
    if (!args.includes("--report")) return trustAlone.run(args, signal, context);
    const words = args.filter(word => word !== "--report");
    const names = fileWords(words);
    // The project as it is before the gate reads any of it, which the report must find it still to be.
    const cwd = process.cwd();
    const root = await projectRoot(cwd, signal);
    const files = names.map(name => resolve(cwd, name));
    const before = await snapshot(root, files, signal);
    const result = await trustAlone.run(words, signal, context) as GateResult & { audits?: Map<string, GateAudit> };
    const audits = result.audits ?? new Map<string, GateAudit>();
    return { text: result.text, exitCode: result.exitCode, after: async signal => gateReport(names, files, root, before, audits, signal) };
  },
};

/** The files a call of the trust gate names: its words but its options and their values. */
function fileWords(words: readonly string[]): string[] {
  const valued = new Set(["--audit", "--root"]);
  return words.filter((word, at) => !word.startsWith("--") && !valued.has(words[at - 1] ?? ""));
}

/**
 * The files of the unit `files` make that the report reads and Lean's audit reads the build of, whether or not each is
 * there: each file, the code file beside a SPOT file, as the report adds it, and the `.types`, `.def`, `.spec` and
 * `.proof` Lean files of each, named as lsc names them.
 */
async function unitInputs(files: readonly string[]): Promise<string[]> {
  const sources = [...new Set(files.flatMap(file => {
    const code = file.replace(/\.test(\.[cm]?[jt]sx?)$/, "$1");
    return code === file ? [file] : [file, code];
  }))];
  const lean = await Promise.all(sources.map(async file => {
    const base = leanBase(file, await read(file) ?? "");
    return (["types", "def", "spec", "proof"] as const).map(part => leanFile(base, part));
  }));
  return [...new Set([...sources, ...lean.flat()])];
}

/**
 * The project at `root` as the report must find it unchanged, with the unit `files` make: the files' fingerprint
 * (worktreeState, as receipts read it), which tells their content, then each of the unit's files (unitInputs, read from
 * the files as they are now, so a `//@ lean-module` that names other Lean files names other ones here) with its device,
 * inode, size, and modification and change times, or that it isn't there, so a file written while the gate or the report
 * ran reads as changed even when it was put back as it was. Its `text` is "" when the fingerprint can't be read.
 */
async function snapshot(root: string, files: readonly string[], signal: AbortSignal): Promise<{ text: string; inputs: string[] }> {
  const tree = await worktreeState(root, signal);
  const inputs = await unitInputs(files);
  if (tree === undefined) return { text: "", inputs };
  const stats = await Promise.all(inputs.map(path => lstat(path, { bigint: true }).then(stat => `${stat.dev}:${stat.ino}:${stat.size}:${stat.mtimeNs}:${stat.ctimeNs}`, () => "not there")));
  return { text: [tree, ...inputs.map((path, at) => `${path}\0${stats[at]}`)].join("\n"), inputs };
}

/**
 * What `pdd-kit tool lemmascript trust --report` prints after the gate's account: the report `report --axioms` prints of
 * `names`, the files the gate was given, with Lean's audit of each file the gate credited read from `audits`, the gate's
 * own run in this process, where gate-report-rules.ts says it may be, and every other file audited again as the
 * standalone report audits it. The report is printed only when the project at `root` and the unit `files` make read
 * as `before`, their snapshot taken before the gate began, both once the gate has ended and once the report is written,
 * and the snapshot's fingerprint reads each of the unit's files that is there (gate-report-rules.ts); otherwise a line
 * says why there is none.
 */
async function gateReport(names: readonly string[], files: readonly string[], root: string, before: { text: string; inputs: string[] }, audits: ReadonlyMap<string, GateAudit>, signal: AbortSignal): Promise<string> {
  // The command as a shell runs it, each file one word whatever it holds.
  const standalone = sh`pdd-kit tool lemmascript report --axioms ${names.map(name => sh.path(name))}`.text;
  const present = (await Promise.all(before.inputs.map(async path => await lstat(path).then(() => true, () => false) ? [path] : []))).flat();
  const paths = present.map(path => {
    const from = relative(root, path);
    return fromRelative(from, isAbsolute(from), sep);
  });
  const covered = paths.every(path => path !== undefined && path !== ".") && await inFingerprint(root, paths as string[], signal);
  const refusal = (after: string) => {
    const why = before.text === "" || after === "" ? "the project's files' fingerprint, which reads git's index and the files it lists as changed, can't be read, so whether they changed while the gate and the report read them can't be told"
      : !covered ? `the project's files' fingerprint doesn't read every file of the unit, its TypeScript files and their Lean files (one is outside the project at ${printedPath(root)}, git doesn't list it, or it is reached through a link), so whether one changed while the gate and the report read them can't be told`
      : "the project's files changed, or a file of the unit was written, while the gate and the report read them, so its lines could describe files the gate didn't audit";
    return `No report: ${why}. ${standalone} reports on the files as they are now.`;
  };
  const ended = (await snapshot(root, files, signal)).text;
  if (!gateReportShown(before.text, ended, covered)) return refusal(ended);
  const text = await withSharedLscPrograms(() => reportUnit(names, signal, audits));
  const after = (await snapshot(root, files, signal)).text;
  if (!gateReportShown(before.text, after, covered)) return refusal(after);
  return `The report of these files, as ${standalone} prints it, read from the files the gate read and the audits it credited; it decides nothing:\n${text}`;
}

/** Optional commands for the LemmaScript backend: each prints what it finds, never a verdict, except trust and trust-gate, the prove command's gate and the writer of CI's. */

/** Whether `proof` holds a `prove_correct` of exactly the function `name`, not of one whose name merely matches it as a pattern or starts with it: prove-correct-rules.ts's proved rule. */
export { hasProveCorrect };

export const lemmascriptTools = { report, trust, "trust-gate": trustGateTool("lemmascript") } satisfies Record<string, BackendTool | BackendGate>;
