// Trace replay for models/tla/SpecQualityJobs: runs the real `pdd-kit tool lemmascript mutate` on a small TypeScript
// file, with check.sh as the check, which logs each start (its tree, its mutant, beside others or alone) and then ends
// as the trace's plan says: killed, survived, unviable, an abnormal end, or slow past --timeout. The replay picks the
// run's --jobs, --max, --sample and --budget, may send the run SIGINT after some starts or some time, and may run a full
// run first in the same --work, so the iteration run after it reuses its cached outcomes. It logs how the run ended, and
// asks TLC whether SpecQualityJobs can start the same checks in the same order and end the same way
// (TraceSpecQualityJobs.tla).
// Prints one line per trace, then the summary {"cases", "edge_cases", "disagreements", "examples"}.
import { spawn } from "node:child_process";
import { appendFileSync, copyFileSync, existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const here = import.meta.dirname;
const root = resolve(here, "../../../..");
const pddKit = join(root, "bin", "pdd-kit.mjs");
const { mutantLanguage, mutantOrder, runMutants } = await import(join(root, "packages", "core", "src", "workflows", "lib", "mutants.ts"));
const { workerCount } = await import(join(root, "packages", "core", "src", "backends", "mutate-job-rules.ts"));
const seed = process.env.PDD_SEED ?? "1";
const cases = Number(process.env.PDD_CASES ?? "100");
const parallel = Number(process.env.PDD_PARALLEL ?? "4");
// PDD_RECORDED names a file of logs an earlier run saved with PDD_SAVE, so a model mutant replays the same runs.
// PDD_RECORD_ONLY records the runs and replays none: coverage.mjs runs it so, with NODE_V8_COVERAGE in its environment.
const recordOnly = process.env.PDD_RECORD_ONLY === "1";
const saved = process.env.PDD_RECORDED && existsSync(process.env.PDD_RECORDED) ? JSON.parse(readFileSync(process.env.PDD_RECORDED, "utf8")) : undefined;

const timeout = 1;
const mutateSeed = "trace";
const file = "m.ts";
const text = [
  "export const a = (x: number) => x + 1;",
  "export const b = (x: number) => x > 2;",
  "export const c = (x: number) => x * 3;",
  "export const d = (x: number) => x - 4;",
  "",
].join("\n");
const all = runMutants([{ file, text, language: mutantLanguage(file) }], "code");
const settled = new Set(["killed", "survived", "unviable"]);

function random(text) {
  let state = 2166136261;
  for (const char of text) state = Math.imul(state ^ char.charCodeAt(0), 16777619) >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const scratch = mkdtempSync(join(tmpdir(), "spec-quality-jobs-replay-"));
const scratchReal = realpathSync(scratch);

/** The ids of the mutants a run with `max` and `sample` tries, in the order it tries them: its positions. */
const triedIds = (max, sample) => mutantOrder(all, mutateSeed).slice(0, max).slice(0, sample ?? max).map(index => all[index].id);

/**
 * Runs mutate once in `world` and returns what it showed: the check starts, SIGINT if sent, and how it ended. The check
 * reads its plan from the trace folder, which keeps one path across a world's runs, since the cache's key holds the
 * environment.
 */
async function mutate(world, run) {
  const trace = world.trace;
  rmSync(trace, { recursive: true, force: true });
  mkdirSync(trace, { recursive: true });
  const ids = triedIds(run.max, run.sample);
  writeFileSync(join(trace, "plan"), ids.map((id, position) => `${id} ${run.plan[position].first} ${run.plan[position].alone} ${run.plan[position].delay}\n`).join(""));
  writeFileSync(join(trace, "log"), "");
  const out = join(world.at, `report-${run.label}.json`);
  const args = [pddKit, "tool", "lemmascript", "mutate", "--kind", "code", "--root", world.project, "--work", world.work, "--out", out,
    "--check", `sh '${join(here, "check.sh")}'`, "--max", String(run.max), "--seed", mutateSeed, "--jobs", String(run.jobs), "--timeout", String(timeout),
    ...run.sample === undefined ? [] : ["--sample", String(run.sample)], ...run.budget === undefined ? [] : ["--budget", String(run.budget)], file];
  const begun = Date.now();
  const child = spawn(process.execPath, args, { cwd: world.project, env: { ...process.env, TRACE_DIR: trace }, stdio: ["ignore", "pipe", "pipe"] });
  let output = "";
  child.stdout.on("data", chunk => (output += chunk));
  child.stderr.on("data", chunk => (output += chunk));
  const closed = new Promise(done => child.on("close", (code, signal) => done({ code, signal })));
  let ended = false;
  closed.then(() => (ended = true));
  if (run.cancel !== undefined) {
    while (!ended) {
      const starts = readFileSync(join(trace, "log"), "utf8").split("\n").filter(line => line.includes(" start ")).length;
      if (run.cancel.afterStarts !== undefined ? starts >= run.cancel.afterStarts : Date.now() - begun >= run.cancel.afterMs) {
        appendFileSync(join(trace, "log"), `${Date.now()} cancel\n`);
        child.kill("SIGINT");
        break;
      }
      await new Promise(wait => setTimeout(wait, 5));
    }
  }
  const { code, signal } = await closed;
  const finished = Date.now();
  const lines = readFileSync(join(trace, "log"), "utf8").split("\n").filter(Boolean);
  const late = at => run.budget !== undefined && at >= begun + run.budget * 1000;
  const log = [];
  for (const line of lines) {
    const [at, kind, tree, id, attempt] = line.split(" ");
    if (kind === "cancel") log.push({ k: "cancel", late: late(Number(at)) });
    else log.push({ k: attempt === "1" ? "start" : "rerun", w: Number(tree.replace("tree-", "")), p: ids.indexOf(id), late: late(Number(at)) });
  }
  const report = existsSync(out) ? JSON.parse(readFileSync(out, "utf8")) : undefined;
  if (report !== undefined && (code === 0 || code === 130)) {
    const placed = report.mutants.map(mutant => ({ position: ids.indexOf(mutant.id.slice(file.length + 1)), outcome: mutant.outcome })).sort((x, y) => x.position - y.position);
    log.push({ k: "report", positions: placed.map(each => each.position), outcomes: placed.map(each => each.outcome), stopped: report.stopped ?? "none", jobs: report.jobs, late: late(finished) });
  } else if (report === undefined && code === 130) log.push({ k: "failed", late: late(finished) });
  else throw new Error(`mutate exited ${code ?? signal}${report === undefined ? " with no report" : ""}: ${output.trim().split("\n").slice(-3).join(" ")}`);
  return { log, report };
}

/** One trace: an optional full run first, whose cached outcomes the traced run reuses, then the traced run. */
async function record(script) {
  const at = join(scratch, script.name);
  const world = { at, project: join(at, "project"), work: join(at, "work"), trace: join(at, "trace") };
  mkdirSync(world.project, { recursive: true });
  writeFileSync(join(world.project, file), text);
  let cached = [];
  if (script.first !== undefined) {
    const first = await mutate(world, { ...script.first, label: "first" });
    if (first.report === undefined || first.report.partial) throw new Error("the full run before the traced one didn't report every mutant");
    const ids = triedIds(script.first.max);
    cached = first.report.mutants.filter(mutant => settled.has(mutant.outcome)).map(mutant => ({ position: ids.indexOf(mutant.id.slice(file.length + 1)), outcome: mutant.outcome }));
  }
  const { log } = await mutate(world, { ...script.run, label: "traced" });
  const n = Math.min(script.run.max, script.run.sample ?? script.run.max);
  const iterating = script.run.sample !== undefined || script.run.budget !== undefined;
  // Only an iteration run reads the cache.
  const reused = iterating ? cached.filter(each => each.position < n) : [];
  return {
    constants: { W: workerCount(script.run.jobs, n, reused.length), N: n, Planned: script.run.max, Iterating: iterating, Budgeted: script.run.budget !== undefined, Cached: reused },
    log,
  };
}

const plan = (first, alone = "killed", delay = 0.1) => ({ first, alone, delay });
const killedAll = count => Array.from({ length: count }, (_, k) => plan("killed", "killed", [0.05, 0.2, 0.1, 0][k % 4]));
const edges = [
  { name: "full-two-killed", run: { jobs: 2, max: 4, plan: killedAll(4) } },
  { name: "timeout-rerun-killed", run: { jobs: 2, max: 3, plan: [plan("slow", "killed"), plan("killed"), plan("killed", "killed", 0.3)] } },
  { name: "error-stays", run: { jobs: 2, max: 3, plan: [plan("error", "error"), plan("killed"), plan("survived")] } },
  { name: "one-worker-timeout-kept", run: { jobs: 1, max: 3, plan: [plan("slow"), plan("killed"), plan("killed")] } },
  { name: "three-workers", run: { jobs: 3, max: 5, plan: [plan("killed", "killed", 0.2), plan("slow", "survived"), plan("unviable"), plan("survived", "killed", 0.3), plan("error", "killed")] } },
  { name: "sample-stops-at-survivor", run: { jobs: 2, max: 5, sample: 4, plan: [plan("killed"), plan("survived", "killed", 0.3), plan("slow"), plan("killed")] } },
  { name: "budget-cuts-checks", run: { jobs: 2, max: 4, budget: 1.2, plan: [plan("slow"), plan("slow"), plan("killed"), plan("killed")] } },
  { name: "budget-cuts-rerun", run: { jobs: 2, max: 3, budget: 2.6, plan: [plan("slow", "slow"), plan("killed"), plan("killed")] } },
  { name: "cancel-while-checking", run: { jobs: 2, max: 4, cancel: { afterStarts: 2 }, plan: [plan("slow"), plan("slow"), plan("killed"), plan("killed")] } },
  { name: "cancel-during-rerun", run: { jobs: 2, max: 3, cancel: { afterStarts: 4 }, plan: [plan("slow", "slow"), plan("killed"), plan("killed")] } },
  { name: "cancel-one-worker", run: { jobs: 1, max: 3, cancel: { afterMs: 700 }, plan: killedAll(3) } },
  { name: "cached-sample", first: { jobs: 2, max: 4, plan: [plan("killed"), plan("survived"), plan("slow", "slow"), plan("unviable")] }, run: { jobs: 2, max: 4, sample: 4, plan: [plan("survived"), plan("killed"), plan("killed"), plan("killed")] } },
  { name: "cached-survivor-stops", first: { jobs: 2, max: 4, plan: [plan("killed"), plan("survived"), plan("killed"), plan("killed")] }, run: { jobs: 2, max: 4, sample: 4, plan: [plan("killed"), plan("killed"), plan("slow"), plan("slow")] } },
];

/** A random trace from the seed: its workers, mutants, plan, and maybe a sample, a budget, a cancel and a full run first. */
function generate(next, name) {
  const pick = items => items[Math.floor(next() * items.length)];
  const weighted = table => {
    let roll = next();
    for (const [value, weight] of table) if ((roll -= weight) < 0) return value;
    return table[table.length - 1][0];
  };
  const firsts = [["killed", 0.45], ["survived", 0.12], ["unviable", 0.08], ["error", 0.1], ["slow", 0.25]];
  const alones = [["killed", 0.55], ["survived", 0.1], ["unviable", 0.05], ["error", 0.15], ["slow", 0.15]];
  const max = 2 + Math.floor(next() * 4);
  const jobs = pick([1, 2, 2, 3]);
  const run = { jobs, max, plan: Array.from({ length: max }, () => plan(weighted(firsts), weighted(alones), pick([0, 0.05, 0.1, 0.2, 0.4]))) };
  if (next() < 0.35) run.sample = 1 + Math.floor(next() * max);
  if (next() < 0.25) run.budget = pick([0.8, 1.2, 1.8, 2.5]);
  if (next() < 0.25) run.cancel = next() < 0.6 ? { afterStarts: 1 + Math.floor(next() * (max + 1)) } : { afterMs: 300 + Math.floor(next() * 2500) };
  const script = { name, run };
  if ((run.sample !== undefined || run.budget !== undefined) && next() < 0.3) {
    script.first = { jobs, max, plan: Array.from({ length: max }, () => plan(pick(["killed", "killed", "survived", "unviable", "slow"]), pick(["killed", "slow"]), pick([0, 0.05, 0.1]))) };
  }
  return script;
}

const tla = value => {
  if (typeof value === "boolean") return value ? "TRUE" : "FALSE";
  if (typeof value === "number") return String(value);
  if (typeof value === "string") return JSON.stringify(value);
  if (Array.isArray(value)) return `<<${value.map(tla).join(", ")}>>`;
  return `[${Object.entries(value).map(([key, field]) => `${key} |-> ${tla(field)}`).join(", ")}]`;
};

/** Asks TLC whether SpecQualityJobs can show the recorded log, through pdd-kit's own TLC wrapper. */
async function replay(name, recorded) {
  const dir = join(scratch, "tlc", name);
  mkdirSync(join(dir, "tmp"), { recursive: true });
  copyFileSync(join(here, "..", "SpecQualityJobs.tla"), join(dir, "SpecQualityJobs.tla"));
  copyFileSync(join(here, "TraceSpecQualityJobs.tla"), join(dir, "TraceSpecQualityJobs.tla"));
  const { constants, log } = recorded;
  const cachedOutcome = constants.Cached.length
    ? `[p \\in {${constants.Cached.map(each => each.position).join(", ")}} |-> CASE ${constants.Cached.map(each => `p = ${each.position} -> ${tla(each.outcome)}`).join(" [] ")}]`
    : `[p \\in {} |-> "killed"]`;
  writeFileSync(join(dir, "MCTrace.tla"), `---- MODULE MCTrace ----\nEXTENDS TraceSpecQualityJobs\nTheCached == ${cachedOutcome}\nTheLog == <<\n  ${log.map(tla).join(",\n  ")}\n>>\n====\n`);
  writeFileSync(join(dir, "MCTrace.cfg"), [
    "CONSTANTS",
    `    W = ${constants.W}`,
    `    N = ${constants.N}`,
    `    Planned = ${constants.Planned}`,
    `    Cached = {${constants.Cached.map(each => each.position).join(", ")}}`,
    "    CachedOutcome <- TheCached",
    `    Iterating = ${tla(constants.Iterating)}`,
    `    Budgeted = ${tla(constants.Budgeted)}`,
    "    Fixed = TRUE",
    "    Log <- TheLog",
    "INIT TraceInit",
    "NEXT TraceNext",
    "INVARIANT TraceUnfinished",
    "CHECK_DEADLOCK FALSE",
    "",
  ].join("\n"));
  const output = await new Promise(done => {
    const env = { ...process.env, JAVA_TOOL_OPTIONS: `-Djava.io.tmpdir=${join(dir, "tmp")}` };
    const child = spawn(process.execPath, [pddKit, "tool", "tla", "tlc", "--config", join(dir, "MCTrace.cfg"), join(dir, "MCTrace.tla"), "-workers", "1"], { cwd: dir, env, stdio: ["ignore", "pipe", "pipe"] });
    let text = "";
    child.stdout.on("data", chunk => (text += chunk));
    child.stderr.on("data", chunk => (text += chunk));
    child.on("close", () => done(text));
  });
  if (/^COUNTEREXAMPLE/m.test(output) && /TraceUnfinished/.test(output)) return "agrees";
  if (/^PASS/m.test(output)) return "disagrees";
  return `error: ${output.split("\n").slice(0, 3).join(" ")}`;
}

async function pool(items, limit, work) {
  let at = 0;
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, async () => {
    while (at < items.length) {
      const index = at++;
      await work(items[index], index);
    }
  }));
}

const next = random(seed);
const generated = Array.from({ length: cases }, (_, n) => generate(next, `generated-${n + 1}`));
const scripts = [...edges, ...generated];
const recordings = {};
let disagreements = 0;
const examples = [];
const errors = [];
try {
  await pool(scripts, parallel, async script => {
    try {
      const recorded = saved?.[script.name] ?? await record(script);
      recordings[script.name] = recorded;
      if (recordOnly) return;
      const verdict = await replay(script.name, recorded);
      const starts = recorded.log.filter(entry => entry.k === "start" || entry.k === "rerun").length;
      console.log(`${script.name}: ${verdict} (${starts} checks, ${recorded.log.at(-1).k}${recorded.log.some(entry => entry.k === "cancel") ? ", SIGINT" : ""})`);
      if (verdict !== "agrees") {
        if (verdict === "disagrees") disagreements++;
        else errors.push(`${script.name}: ${verdict}`);
        if (examples.length < 5) examples.push({ trace: script.name, verdict, script, ...recorded });
      }
    } catch (error) {
      errors.push(`${script.name}: ${error.message}`);
      console.log(`${script.name}: error: ${error.message}`);
    }
  });
  if (process.env.PDD_SAVE) writeFileSync(process.env.PDD_SAVE, JSON.stringify(recordings));
} finally {
  if (!process.env.PDD_KEEP) {
    const found = lstatSync(scratch);
    if (found.isSymbolicLink() || !found.isDirectory() || realpathSync(scratch) !== scratchReal) throw new Error(`${scratch} is no longer this run's scratch folder; nothing was removed`);
    rmSync(scratch, { recursive: true });
  } else console.log(`kept ${scratch}`);
}
if (errors.length) console.log(`errors: ${errors.join("; ")}`);
console.log(JSON.stringify({ cases: generated.length, edge_cases: edges.length, disagreements: disagreements + errors.length, examples }));
if (recordOnly && errors.length) process.exitCode = 1;
