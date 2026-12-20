import { existsSync } from "node:fs";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { homedir, tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";

import { commandProgram, notOnPath, spawnProgram } from "../../program-launch.ts";
import { readGobraOutput } from "../../readers/gobra.ts";
import { readGoArchitecture, readGoList } from "../../readers/go-list.ts";
import { TrustLedger } from "../../trust/ledger.ts";
import { printedTail, printedText } from "../../workflows/lib/printed-path.ts";
import { pathFrom, shownPath } from "../../workflows/lib/repository-paths.ts";
import { gobraJavaPin, gobraPin, gobraZ3Pin } from "../gobra-kit/pin-data.ts";
import { gobraCode, scanGoSource } from "../../workflows/lib/go-lex.ts";
import { matchTrusted, readSourceText, type Site, type SourceText } from "../trust-kit/sites.ts";
import { goPackageName, scanGoTopLevelFuncs, type DeclaredGoFunc } from "./declarations.ts";
import { gobraSoundnessProblems } from "./soundness.ts";
import { gobraMemberStatus, hasGobraEvidence, parseGobraStats, type GobraMemberStat } from "./stats.ts";
import { cleanGobraEnv, gobraArgv, goModuleRoot, goPackages, isGoRefuteFile, isGoSpotFile } from "./unit.ts";

export type GobraGateRunResult = { code: number | null; stdout: string; stderr: string };
export type GobraGateRun = (argv: readonly string[], cwd: string, env?: NodeJS.ProcessEnv) => Promise<GobraGateRunResult>;

const spawnRun: GobraGateRun = (argv, cwd, env) => new Promise(done => {
  const file = commandProgram(argv[0]!, cwd, env ?? process.env);
  if (file === undefined) return done({ code: null, stdout: "", stderr: notOnPath(argv[0]!) });
  const child = spawnProgram(file, argv.slice(1), { cwd, env: env ?? process.env, stdio: ["ignore", "pipe", "pipe"] });
  let stdout = "";
  let stderr = "";
  child.stdout.setEncoding("utf8").on("data", chunk => { stdout += String(chunk); });
  child.stderr.setEncoding("utf8").on("data", chunk => { stderr += String(chunk); });
  child.on("error", error => done({ code: null, stdout, stderr: `${stderr}${error.message}` }));
  child.on("close", code => done({ code, stdout, stderr }));
});

export interface GobraToolPaths {
  java: string;
  jar: string;
  z3: string;
}

export interface GobraTrustOptions {
  files: readonly string[];
  root: string;
  run?: GobraGateRun;
  tools?: GobraToolPaths;
}

export function resolvePinnedGobraTools(env: NodeJS.ProcessEnv = process.env): GobraToolPaths | string {
  const toolsHome = resolve(env.PDD_KIT_TOOLS_HOME?.trim() || join(homedir(), ".pdd-kit", "tools"));
  const jreDir = join(toolsHome, gobraJavaPin.tool, gobraJavaPin.version);
  const java = existsSync(join(jreDir, "bin", "java"))
    ? join(jreDir, "bin", "java")
    : existsSync(join(jreDir, "bin", "java.exe"))
      ? join(jreDir, "bin", "java.exe")
      : undefined;
  if (!java) return `pinned Temurin JRE ${gobraJavaPin.version} is missing in ${jreDir}: run the Gobra backend's install command first`;

  const jar = join(toolsHome, gobraPin.tool, gobraPin.version, "gobra.jar");
  if (!existsSync(jar)) return `pinned gobra.jar (${gobraPin.version}) is missing at ${jar}: run the Gobra backend's install command first`;

  const z3Dir = join(toolsHome, gobraZ3Pin.tool, gobraZ3Pin.version, "bin");
  const z3 = existsSync(join(z3Dir, "z3"))
    ? join(z3Dir, "z3")
    : existsSync(join(z3Dir, "z3.exe"))
      ? join(z3Dir, "z3.exe")
      : undefined;
  if (!z3) return `pinned gobra-z3 ${gobraZ3Pin.version} is missing in ${z3Dir}: run the Gobra backend's install command first`;

  return { java, jar, z3 };
}

function nextCodeLine(source: SourceText, fromLine: number): number | undefined {
  for (let line = fromLine; line <= source.code.length; line++) {
    const code = source.code[line - 1] ?? "";
    if (code.trim().length > 0) return line;
    if (!source.inBlock[line - 1]) return undefined;
  }
  return undefined;
}

function declarationKey(fn: DeclaredGoFunc): string {
  return `${fn.pkg}.${fn.receiver ? `${fn.receiver}.` : ""}${fn.name}`;
}

function declarationType(fn: DeclaredGoFunc): string {
  return `${fn.receiver ? "Method" : "Function"}${fn.predicate ? "Predicate" : ""}Declaration`;
}

function sameDeclaration(go: DeclaredGoFunc, gobra: DeclaredGoFunc): boolean {
  return go.line === gobra.line && go.bodyless === gobra.bodyless && go.receiver === gobra.receiver
    && go.name === gobra.name && go.pkg === gobra.pkg && go.predicate === gobra.predicate;
}

function trustSites(source: SourceText, code: readonly string[], funcs: readonly DeclaredGoFunc[]): Site[] {
  const sites: Site[] = [];
  for (const [i, line] of code.entries()) {
    for (const token of line.match(/[\p{L}_][\p{L}\p{Nd}_]*/gu) ?? []) {
      if (token === "trusted") {
        const fn = funcs.find(fn => fn.trustedLine === i + 1);
        sites.push({ label: "Gobra trusted modifier", source, anchors: fn ? [fn.line, i + 1] : [i + 1] });
      }
      if (token === "axiom") sites.push({ label: "Gobra domain axiom", source, anchors: [i + 1] });
    }
  }
  for (const fn of funcs) {
    if (fn.bodyless && !fn.trustedLine) sites.push({ label: `bodyless declaration ${fn.name}`, source, anchors: [fn.line] });
  }
  return sites;
}

type GoInput = { shown: string; source: SourceText; funcs: DeclaredGoFunc[]; spots: Set<DeclaredGoFunc> };
type Obligation = { fn: DeclaredGoFunc; key: string; where: string; spot: boolean };

export function gobraObligations(ledger: TrustLedger, inputs: readonly GoInput[], lines: string[]) {
  const obligations = new Map<string, Obligation>();
  for (const { shown, funcs, spots } of inputs) {
    const packageError = ledger.obligation(shown, "package-init", shown, shown);
    if (packageError) lines.push(packageError);
    for (const fn of funcs) {
      if (fn.name === "init" && !fn.receiver && !fn.predicate && !fn.trustedLine && !fn.bodyless && !spots.has(fn)) continue;
      const name = declarationKey(fn);
      const where = `${shown}:${fn.line}`;
      const key = `${where}:${name}`;
      const error = ledger.obligation(shown, "gobra-member", key, where);
      if (error) lines.push(error);
      if (obligations.has(name)) lines.push(ledger.refusal(`AMBIGUOUS  ${where}  duplicate declaration ${name}`));
      obligations.set(name, { fn, key, where, spot: spots.has(fn) });
      if (spots.has(fn)) {
        const spotError = ledger.obligation(shown, "positive-spot", key, where);
        if (spotError) lines.push(spotError);
      }
    }
  }
  return obligations;
}

export function gobraRefuteObligations(ledger: TrustLedger, refuteShown: string): string | undefined {
  return ledger.obligation(refuteShown, "refuted-spot", refuteShown, refuteShown);
}

function packageVerified(stats: readonly GobraMemberStat[], pkg: string, count: number): boolean {
  const packages = stats.filter(member => member.nodeType === "Package");
  const init = packages[0];
  if (!init || packages.length !== 1 || init.id !== `.. - ${pkg}... - ${pkg}_package_init` || gobraMemberStatus(init) !== "VERIFIED") return false;
  const methods = init.viperMembers.filter(vm => vm.name.startsWith("$INIT_"));
  return methods.length === count && methods.every(vm => vm.nodeType === "Method" && hasGobraEvidence(init, vm, false));
}

function accountMembers(ledger: TrustLedger, lines: string[], pkg: string, obligations: ReadonlyMap<string, Obligation>, stats: readonly GobraMemberStat[]) {
  const seen = new Set<string>();
  for (const member of stats) {
    const status = gobraMemberStatus(member);
    const description = `${printedText(member.id)}  (${member.nodeType})`;
    if (status === "FAILED" || status === "IMPORTED" || status === "UNVERIFIED") {
      lines.push(ledger.refusal(`${status.padEnd(10)} ${description}`));
      continue;
    }
    if (member.pkgId !== `.. - ${pkg}`) {
      lines.push(ledger.refusal(`MISMATCH   ${description} is not from package ${printedText(pkg)}`));
      continue;
    }
    const name = member.name;
    const obligation = obligations.get(name);
    if (!obligation || declarationType(obligation.fn) !== member.nodeType) {
      if (member.trusted || member.abstract || member.nodeType.endsWith("Declaration")) {
        lines.push(ledger.refusal(`MISSING    ${description} has no matching declaration in this package`));
      } else {
        lines.push(`${status.toLowerCase().padEnd(10)} ${description}`);
      }
      continue;
    }
    const { fn, key, where, spot } = obligation;
    if (seen.has(name) || member.trusted !== Boolean(fn.trustedLine) || (!member.trusted && member.abstract !== fn.bodyless)) {
      lines.push(ledger.refusal(`MISMATCH   ${where}  ${description} does not match a unique declaration and its trust sites`));
      continue;
    }
    seen.add(name);
    lines.push(`${status.toLowerCase().padEnd(10)} ${description}`);
    ledger.evidence("gobra-member", key, `${where} (${status})`);
    if (spot && status === "VERIFIED") {
      lines.push(`spot       ${where}  ${fn.name} verified`);
      ledger.evidence("positive-spot", key, where);
    }
  }
}

async function verify(run: GobraGateRun, tools: GobraToolPaths, files: readonly string[], root: string, ledger: TrustLedger, lines: string[], subject: string) {
  const statsDir = await mkdtemp(join(tmpdir(), "pdd-kit-gobra-trust-"));
  try {
    let moduleRoot: string;
    let argv: string[];
    try {
      moduleRoot = goModuleRoot(files[0]!, root);
      argv = gobraArgv(tools, files, moduleRoot, { checkConsistency: true, statsDir });
    } catch (error) {
      lines.push(ledger.incomplete(`${subject}  ${printedText(error instanceof Error ? error.message : String(error))}`));
      return;
    }
    const result = await run(argv, moduleRoot, { ...cleanGobraEnv(), LC_ALL: "C.UTF-8" });
    const report = ledger.readWhole(readGobraOutput(result.stdout, result.stderr, gobraPin.commit), subject, lines);
    const output = `${result.stdout}\n${result.stderr}`;
    const raw = await readFile(join(statsDir, "stats.json"), "utf8").catch(() => undefined);
    let stats: GobraMemberStat[] | undefined;
    if (raw === undefined) lines.push(ledger.incomplete(`${subject}  Gobra wrote no stats.json`));
    else {
      try {
        stats = parseGobraStats(raw);
      } catch (error) {
        lines.push(ledger.unread(`UNREAD     ${subject} stats.json: ${printedText(error instanceof Error ? error.message : String(error))}`));
      }
    }
    return { code: result.code, output, stats, moduleRoot, ...report };
  } finally {
    await rm(statsDir, { recursive: true, force: true });
  }
}

async function checkGoBuild(run: GobraGateRun, files: readonly string[], pkg: string, show: (path: string) => string, ledger: TrustLedger, lines: string[]) {
  const dir = dirname(files[0]!);
  const shown = show(dir);
  const go = async (args: string[]) => {
    const result = await run(["go", ...args], dir, { ...cleanGobraEnv(), LC_ALL: "C", GOENV: "off", GOFLAGS: "", GOTOOLCHAIN: "local" });
    if (result.code === 0) return result;
    const detail = printedTail((result.stderr || result.stdout).trim().slice(0, 400));
    lines.push(ledger.refusal(`DRIFT      go ${args[0]} failed in ${shown}: ${detail || `exit ${result.code}`}`));
    return undefined;
  };
  const arch = await go(["env", "GOARCH"]);
  if (!arch) return;
  const [target] = ledger.records(readGoArchitecture(arch.stdout), `go env GOARCH in ${shown}`, lines);
  if (!target) return;
  if (!/^(?:amd64|arm64|loong64|mips64(?:le)?|ppc64(?:le)?|riscv64|s390x|wasm)$/.test(target)) {
    lines.push(ledger.refusal(`DRIFT      ${shown} needs a 64-bit Go target to match Gobra (GOARCH=${target})`));
    return;
  }
  const listed = await go(["list", "-json", "."]);
  if (!listed) return;
  const [stock] = ledger.records(readGoList(listed.stdout), `go list -json in ${shown}`, lines);
  if (!stock) return;
  if (stock.Name !== pkg || show(stock.Dir) !== shown || stock.Incomplete || stock.Error || stock.InvalidGoFiles?.length) {
    lines.push(ledger.refusal(`DRIFT      go list did not resolve ${shown} as package ${pkg}: ${printedText(stock.Error?.Err ?? stock.Name)}`));
    return;
  }
  if (stock.CgoFiles?.length || stock.Imports?.includes("unsafe") || stock.TestImports?.includes("unsafe")) {
    lines.push(ledger.refusal(`UNSOUND    ${shown} compiles CgoFiles or imports "unsafe"`));
    return;
  }
  const expected = new Set(files.filter(file => file.endsWith(".go")).map(file => basename(file)));
  const production = new Set(stock.GoFiles);
  const spots = new Set(stock.TestGoFiles?.filter(isGoSpotFile));
  for (const name of expected) {
    const isSpot = isGoSpotFile(name);
    if (!(isSpot ? spots : production).delete(name)) {
      lines.push(ledger.refusal(`DRIFT      ${show(join(dir, name))} is not in go list ${isSpot ? "TestGoFiles" : "GoFiles"} for ${shown}`));
      return;
    }
  }
  if (production.size || spots.size) {
    lines.push(ledger.refusal(`DRIFT      ${shown} compiles files absent from Gobra's inputs: ${printedText([...production, ...spots].join(", "))}`));
    return;
  }
  const out = await mkdtemp(join(tmpdir(), "pdd-kit-go-build-"));
  try {
    if (!await go(["build", "-o", join(out, "package"), "."])) return;
    if (files.some(isGoSpotFile) && !await go(["test", "-c", "-o", join(out, "spots.test"), "."])) return;
  } finally {
    await rm(out, { recursive: true, force: true });
  }
  lines.push(`built      ${shown}  go list and go build match the verified Go files`);
  return stock;
}

function refutationDiagnostic(result: NonNullable<Awaited<ReturnType<typeof verify>>>, file: string, code: readonly string[], fn: DeclaredGoFunc): boolean {
  const [error] = result.diagnostics;
  if (!result.complete || result.errors !== 1 || result.diagnostics.length !== 1 || !error || resolve(result.moduleRoot, error.file) !== file) return false;
  const line = code[error.line - 1];
  if (!line) return false;
  if (error.kind === "assert") return error.line >= fn.line && /\bassert\b/.test(line);
  return fn.contractLine !== undefined && error.line >= fn.contractLine && error.line <= fn.line;
}

function refutationStats(stats: readonly GobraMemberStat[], main: readonly GobraMemberStat[], fn: DeclaredGoFunc): boolean {
  const other = new Map(main.map(member => [member.id, gobraMemberStatus(member)]));
  const targets = stats.filter(member => member.name === declarationKey(fn));
  const target = targets[0];
  if (!target || targets.length !== 1 || target.nodeType !== declarationType(fn) || target.pkgId !== `.. - ${fn.pkg}`) return false;
  for (const member of stats) {
    if (member === target) continue;
    if (gobraMemberStatus(member) !== other.get(member.id)) return false;
    other.delete(member.id);
  }
  const failures = target.viperMembers.filter(vm => !vm.success);
  return other.size === 0 && failures.length === 1 && hasGobraEvidence(target, failures[0]!, true)
    && target.viperMembers.every(vm => !vm.fromImport && vm.taskName === target.pkgId && (!vm.hasBody || vm.verified));
}

export async function gobraTrust(options: GobraTrustOptions): Promise<{ text: string; ok: boolean }> {
  const root = resolve(options.root);
  const show = (file: string) => shownPath(root, file);
  const run = options.run ?? spawnRun;
  const ledger = new TrustLedger();
  const lines: string[] = [];
  const fail = (line: string) => { lines.push(ledger.refusal(line)); };
  const tools = options.tools ?? resolvePinnedGobraTools();
  let checkedSolver = false;
  const dependencies = new Set<string>();
  let packages: string[][] = [];
  try {
    packages = await goPackages(options.files, root, dependencies);
  } catch (error) {
    lines.push(ledger.incomplete(`PROBLEM    ${printedText(error instanceof Error ? error.message : String(error))}`));
  }
  for (const files of packages) {
    const dir = dirname(files[0]!);
    const inputs: GoInput[] = [];
    const sites: Site[] = [];
    let invalid = false;
    for (const file of files) {
      const shown = show(file);
      ledger.source(shown);
      if (isGoRefuteFile(file) || (file.endsWith("_test.go") && !isGoSpotFile(file))) {
        fail(`PROBLEM    ${shown} is not a main proof input; name the package source instead`);
        invalid = true;
        continue;
      }
      const text = await readFile(file, "utf8").catch(() => undefined);
      if (text === undefined) {
        lines.push(ledger.incomplete(`PROBLEM    ${shown} can't be read`));
        invalid = true;
        continue;
      }
      const scanned = scanGoSource(text);
      for (const problem of gobraSoundnessProblems(pathFrom(root, file), text, scanned)) {
        fail(`UNSOUND    ${problem.message}`);
        invalid = true;
      }
      const source = readSourceText(file, text, "go");
      const code = gobraCode(file, scanned).split("\n");
      const funcs = scanGoTopLevelFuncs(code);
      const goFuncs = file.endsWith(".go") ? scanGoTopLevelFuncs(source.code) : [];
      for (const go of goFuncs) {
        if (!funcs.some(fn => sameDeclaration(go, fn))) {
          fail(`DRIFT      ${shown}:${go.line}  Gobra does not see the Go declaration ${go.name}`);
          invalid = true;
        }
      }
      sites.push(...trustSites(source, code, funcs));
      const spots = new Set<DeclaredGoFunc>();
      const markers = source.comments.filter(comment => /^\/\/\s*pdd_spot\b/.test(comment.text));
      if (isGoSpotFile(file) && !markers.length) fail(`SPOT       ${shown} has no // pdd_spot marker`);
      for (const comment of markers) {
        const line = nextCodeLine(source, comment.line + 1);
        const matches = funcs.filter(fn => fn.line === line);
        const fn = matches[0];
        if (!isGoSpotFile(file) || !source.inBlock[comment.line - 1] || matches.length !== 1 || !fn || fn.trustedLine
            || fn.bodyless || fn.precondition || !fn.checked || spots.has(fn) || !goFuncs.some(go => sameDeclaration(go, fn))) {
          fail(`SPOT       ${shown}:${comment.line}  // pdd_spot must mark one concrete checked Go function without preconditions in *_spots_test.go`);
        } else {
          spots.add(fn);
        }
      }
      inputs.push({ shown, source, funcs, spots });
    }
    const trust = matchTrusted(sites, inputs.map(input => input.source), () => true, root);
    for (const line of trust.lines) {
      if (/^(?:MISSING|STRAY) /.test(line)) fail(line);
      else lines.push(line);
    }
    const obligations = gobraObligations(ledger, inputs, lines);
    if (invalid || trust.problems) continue;
    const pkg = goPackageName(inputs[0]!.source.code);
    if (!pkg || inputs.some(input => goPackageName(input.source.code) !== pkg)) {
      fail(`MISMATCH   ${show(dir)} does not have one Go package name`);
      continue;
    }
    if (typeof tools === "string") {
      lines.push(ledger.incomplete(`GOBRA      ${tools}`));
      continue;
    }
    if (!files.some(file => file.endsWith(".go") && !file.endsWith("_test.go"))) {
      fail(`DRIFT      ${show(dir)} has no production .go files for stock Go to compile`);
      continue;
    }
    if (!checkedSolver) {
      const version = await run([tools.z3, "--version"], root, { ...cleanGobraEnv(), LC_ALL: "C" });
      if (version.code !== 0 || version.stdout.trim() !== `Z3 version ${gobraZ3Pin.version} - 64 bit`) {
        fail(`GOBRA      expected Z3 ${gobraZ3Pin.version} at ${printedText(tools.z3)}`);
        break;
      }
      checkedSolver = true;
    }
    const result = await verify(run, tools, files, root, ledger, lines, `GOBRA      ${show(dir)}`);
    if (!result) continue;
    if (result.code !== 0 || !result.complete || result.errors !== 0 || result.diagnostics.length) {
      fail(`GOBRA      ${show(dir)}  no clean verification (exit ${result.code}): ${printedTail(result.output.trim().slice(-400))}`);
      continue;
    }
    if (!result.stats) continue;
    if (!packageVerified(result.stats, pkg, files.length)) {
      fail(`UNVERIFIED ${show(dir)}  expected a verified package initialization for each of the ${files.length} inputs`);
      continue;
    }
    for (const { shown } of inputs) ledger.evidence("package-init", shown, `Gobra initialization of ${pkg}`);
    accountMembers(ledger, lines, pkg, obligations, result.stats);

    const listedPackage = await checkGoBuild(run, files, pkg, show, ledger, lines);
    if (!listedPackage) continue;
    const refutes = [...dependencies].filter(file => dirname(file) === dir && isGoRefuteFile(file)).sort();
    for (const refuteFile of refutes) {
      const name = basename(refuteFile);
      const refuteShown = show(refuteFile);
      ledger.source(refuteShown);
      const error = gobraRefuteObligations(ledger, refuteShown);
      if (error) lines.push(error);
      const refuteText = await readFile(refuteFile, "utf8").catch(() => undefined);
      if (refuteText === undefined) {
        lines.push(ledger.incomplete(`REFUTE     ${refuteShown} can't be read`));
        continue;
      }
      const refuteScanned = scanGoSource(refuteText);
      const problems = gobraSoundnessProblems(pathFrom(root, refuteFile), refuteText, refuteScanned);
      for (const problem of problems) fail(`REFUTE     ${problem.message}`);
      if (problems.length) continue;
      const tag = /^.+_refute_([A-Za-z0-9_]+)\.go$/.exec(name)?.[1];
      const tags = refuteScanned.comments.filter(comment => /^\/\/go:build\b/.test(comment.raw));
      if (!tag || tags.length !== 1 || tags[0]!.raw.trimEnd() !== `//go:build pdd_refute_${tag}`
          || refuteScanned.code.slice(0, tags[0]!.start).trim() || !listedPackage.IgnoredGoFiles?.includes(name)) {
        fail(`REFUTE     ${refuteShown} must be excluded by its own //go:build pdd_refute_<name> tag`);
        continue;
      }
      const source = readSourceText(refuteFile, refuteText, "go");
      const code = gobraCode(refuteFile, refuteScanned).split("\n");
      const goFuncs = scanGoTopLevelFuncs(source.code);
      const funcs = scanGoTopLevelFuncs(code);
      const fn = funcs[0];
      if (funcs.length !== 1 || !fn || fn.bodyless || fn.precondition || !fn.checked || fn.pkg !== pkg || obligations.has(declarationKey(fn))
          || goFuncs.length !== 1 || !sameDeclaration(goFuncs[0]!, fn)
          || trustSites(source, code, funcs).length || source.comments.some(comment => /^\/\/\s*(?:pdd_spot\b|TRUSTED:)/.test(comment.text))) {
        fail(`REFUTE     ${refuteShown} must declare one distinct concrete checked Go function with no trust sites`);
        continue;
      }
      const rejected = await verify(run, tools, [...files, refuteFile], root, ledger, lines, `REFUTE     ${refuteShown}`);
      if (!rejected) continue;
      if (rejected.code !== 1 || !rejected.stats || !packageVerified(rejected.stats, pkg, files.length + 1)
          || !refutationStats(rejected.stats, result.stats, fn)
          || !refutationDiagnostic(rejected, refuteFile, code, fn)) {
        fail(`REFUTE     ${refuteShown} did not produce an isolated failed assertion or postcondition for ${fn.name} (exit ${rejected.code}): ${printedTail(rejected.output.trim().slice(-400))}`);
      } else {
        lines.push(`refuted    ${refuteShown}  Gobra rejected it during verification as required`);
        ledger.evidence("refuted-spot", refuteShown, "rejected by Gobra verification");
      }
    }
  }
  const verdict = ledger.verdict();
  lines.push(...verdict.lines);
  return { text: lines.join("\n"), ok: verdict.justified };
}