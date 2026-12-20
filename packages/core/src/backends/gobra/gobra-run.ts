import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

import { sh } from "../../shell-lines.ts";
import { runProcess, shellQuote } from "../../workflows/lib/processes.ts";
import { repositoryTop } from "../contained.ts";
import { ensureGobra, gobraPin, gobraZ3Pin, javaRuntimePin } from "../gobra-kit/pins.ts";
import { javaBinary } from "../java-kit/pins.ts";
import { absolutePathLines } from "../path-program.ts";
import { posixSh } from "../sh.ts";
import { trustGateFile, trustGateFolder } from "../trust-kit/file.ts";
import type { Command } from "../types.ts";
import { readGobraStatsFile } from "./runner.ts";
import { parseGobraStats, type GobraMemberStat } from "./stats.ts";
import { cleanGobraEnv, gobraArgv, gobraOverrides, goModuleRoot } from "./unit.ts";

export { gobraErrorLines } from "./stats.ts";

interface GobraRunOptions {
  cwd: string;
  noVerify?: boolean;
  checkConsistency?: boolean;
  collectStats?: boolean;
}

interface GobraRunResult {
  command: string;
  exitCode: number | null;
  output: string;
  error?: string;
  stats?: GobraMemberStat[];
  statsError?: string;
}

export async function runGobra(files: readonly string[], options: GobraRunOptions, signal: AbortSignal): Promise<GobraRunResult> {
  const resolved = files.map(file => resolve(options.cwd, file));
  const root = goModuleRoot(resolved[0]!, await repositoryTop(options.cwd) ?? options.cwd);
  const { jar, z3, env } = await ensureGobra(signal);
  const tools = { java: javaBinary(env.JAVA_HOME!), jar, z3 };
  const verify = async (statsDir?: string): Promise<GobraRunResult> => {
    const argv = gobraArgv(tools, resolved, root, { ...options, statsDir });
    const run = await runProcess(argv, { cwd: root, env: cleanGobraEnv(env), signal });
    return {
      command: argv.map(shellQuote).join(" "),
      exitCode: run.exit_code,
      output: `${run.stdout}${run.stderr}`,
      error: run.error,
    };
  };
  if (!options.collectStats) return verify();
  const statsDir = await mkdtemp(join(tmpdir(), "pdd-kit-gobra-stats-"));
  try {
    const result = await verify(statsDir);
    try {
      result.stats = parseGobraStats(await readGobraStatsFile(join(statsDir, "stats.json"), signal));
    } catch (error) {
      result.statsError = (error as NodeJS.ErrnoException).code === "ENOENT" ? "Gobra wrote no stats.json" : String(error);
    }
    return result;
  } finally {
    await rm(statsDir, { recursive: true, force: true });
  }
}

const smokeGo = [
  "package smoke",
  "",
  "//@ requires 0 <= lo && lo <= hi",
  "//@ ensures lo <= res && res <= hi",
  "func SafeMidpoint(lo, hi int) (res int) {",
  "\treturn lo + (hi-lo)/2",
  "}",
  "",
].join("\n");

const smokeStats = `const stats = JSON.parse(require("node:fs").readFileSync(process.argv[1], "utf8"));
if (!stats.some(m => m.name === "smoke.SafeMidpoint" && !m.trusted && !m.abstract && m.viperMembers.some(v => !v.fromImport && v.hasBody && v.verified && v.success))) throw new Error("Gobra did not verify SafeMidpoint");`;

export const gobraReady: Command = {
  argv: [posixSh, "-c", [
    "set -eu",
    ...absolutePathLines,
    sh`unset ${gobraOverrides}`.text,
    'go_version="$(GOENV=off GOTOOLCHAIN=local go env GOVERSION)" || { echo "Gobra needs Go on PATH for the build check" >&2; exit 1; }',
    'printf "%s\\n" "$go_version" | grep -Eq "^go(1\\.(2[4-9]|[3-9][0-9]|[0-9]{3,})|[2-9][0-9]*\\.)" || { echo "Gobra needs Go 1.24 or later for os.OpenRoot" >&2; exit 1; }',
    'home="${PDD_KIT_TOOLS_HOME:-$HOME/.pdd-kit/tools}"',
    sh`java="$home/"${javaRuntimePin.tool}/${javaRuntimePin.version}/bin/java`.text,
    sh`jar="$home/"${gobraPin.tool}/${gobraPin.version}/gobra.jar`.text,
    sh`z3="$home/"${gobraZ3Pin.tool}/${gobraZ3Pin.version}/bin/z3`.text,
    'if [ -f "$java.exe" ]; then java="$java.exe"; fi',
    'if [ -f "$z3.exe" ]; then z3="$z3.exe"; fi',
    '[ -x "$java" ] && [ -f "$jar" ] && [ -x "$z3" ] || { echo "Pinned Temurin JRE, Gobra or Z3 missing: run pdd-kit tool gobra install" >&2; exit 1; }',
    'jre_version="$("$java" -version 2>&1)"',
    'z3_version="$("$z3" --version)"',
    'z3_version="$(printf "%s" "$z3_version" | tr -d "\\r")"',
    sh`case "$jre_version" in *${javaRuntimePin.version}*) ;; *) echo "Unexpected Temurin JRE version: $jre_version" >&2; exit 1 ;; esac`.text,
    sh`[ "$z3_version" = ${`Z3 version ${gobraZ3Pin.version} - 64 bit`} ] || { echo "Unexpected Z3 version: $z3_version" >&2; exit 1; }`.text,
    'w="$(mktemp -d)"',
    "trap 'rm -rf \"$w\"' EXIT",
    sh`printf '%s' ${smokeGo} > "$w/smoke.go"`.text,
    '"$java" -Xss128m -Dfile.encoding=UTF-8 -jar "$jar" --backend SILICON --z3Exe "$z3" --overflow --noassumeInjectivityOnInhale --checkConsistency --gobraDirectory "$w" -i "$w/smoke.go" > "$w/log" 2>&1 || { cat "$w/log" >&2; exit 1; }',
    'cat "$w/log"',
    sh`grep -Fq ${gobraPin.commit} "$w/log" || { echo "Gobra did not report its pinned commit" >&2; exit 1; }`.text,
    sh`node -e ${smokeStats} "$w/stats.json"`.text,
  ].join("\n")],
};

export function gobraCommand(files: readonly string[], strict: boolean): Command {
  const paths = files.map(file => sh.path(file));
  return {
    argv: [posixSh, "-c", [
      "set -eu",
      ...absolutePathLines,
      sh`set -- ${paths}`.text,
      ...strict ? [
        'if [ -n "${PDD_KIT_MUTANT:-}" ]; then pdd-kit tool gobra check "$@"; fi',
        'unjudged() {',
        '  if [ -n "${PDD_KIT_MUTANT:-}" ] && [ "$1" -lt 128 ]; then exit 125; fi',
        '  exit "$1"',
        '}',
        'pdd-kit tool gobra trust "$@" || unjudged "$?"',
        'case "${CI:-}" in "" | 0 | false) ;; *) pdd-kit tool gobra trust-gate --check || unjudged "$?" ;; esac',
      ] : ['pdd-kit tool gobra check "$@"'],
    ].join("\n")],
  };
}

const trackedPaths = String.raw`const fs = require("node:fs"), path = require("node:path").posix;
const list = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(fs.readFileSync(0));
if (/[\r\n]/.test(list) || (list && !list.endsWith("\0"))) throw new Error("Cannot read each tracked Go path on one line");
const packages = new Map();
for (const file of list.split("\0")) {
  if (!file) continue;
  const dir = path.dirname(file), name = path.basename(file);
  const refute = /_refute_.*\.go$/.test(name), spot = name.endsWith("_spots_test.go");
  if (!spot && !refute && name.endsWith("_test.go")) continue;
  if (!fs.lstatSync(file).isFile()) throw new Error(file + " is not a regular file");
  const pkg = packages.get(dir) || { files: [], selected: false };
  if (!refute) pkg.files.push(file);
  pkg.selected ||= spot || refute || name.endsWith(".gobra") || /\/[/*]\s?@|\/\/\s*pdd_spot\b/.test(fs.readFileSync(file, "utf8"));
  packages.set(dir, pkg);
}
for (const [dir, pkg] of packages) {
  if (!pkg.selected) continue;
  if (!pkg.files.length) throw new Error(dir + " has a refutation but no package source");
  process.stdout.write(pkg.files.join("\n") + "\n");
}`;

export const gobraCi: Command = {
  argv: [posixSh, "-c", [
    "set -eu",
    ...absolutePathLines,
    'w="$(mktemp -d)"',
    "trap 'rm -rf \"$w\"' EXIT",
    'git ls-files -z -- "*.go" "*.gobra" > "$w/tracked"',
    sh`node -e ${trackedPaths} < "$w/tracked" > "$w/paths"`.text,
    "set --",
    "while IFS= read -r file; do",
    '  set -- "$@" "./$file"',
    'done < "$w/paths"',
    '[ "$#" -gt 0 ] || { echo "No tracked Go or Gobra sources opt in to verification" >&2; exit 1; }',
    sh`node ${`${trustGateFolder}/${trustGateFile}`} gobra "$@"`.text,
  ].join("\n")],
};
