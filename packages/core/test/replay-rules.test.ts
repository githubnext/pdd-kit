import "./support/setup.ts";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { disagreementCount, disagreementsFrom, replayPasses, traceVerdict } from "../src/backends/tla/replay-rules.ts";
import { exitCodeOf, plannedVerdicts, runVerdict, summaryLine, tlcResult, verdictOf, wholeSetting } from "../../../models/tla/McpRoots/crosscheck/verdict.mjs";
import { runTool } from "../src/backends/tool-cli.ts";
import { temporary } from "./support/hermetic.ts";

// The proofs of replay-rules.ts read strings as Unicode characters, and Node reads them as UTF-16 code units. The rules
// only compare whole strings for equality and count array elements, never a length or a position in a string, so the
// two readings agree on every well-formed string. Lean has no character for a lone surrogate; for strings with one,
// these tests run each contract as Node reads it, restated in JavaScript.

const words = ["", "pass", "counterexample", "unchecked", "error", "agrees", "disagrees", "TraceUnfinished", "TypeOK", "\u{1F600}", "\uD83D", "\uDE00", "pass\uD83D", "\uDE00\uD83D", "Trace\u{1F600}"];

test("each verdict keeps its contract in Node on any outcome, invariant and trace-end name, astral characters and lone surrogates included", () => {
  for (const kind of words) {
    for (const violated of words) {
      for (const traceEnd of words) {
        const verdict = traceVerdict(kind, violated, traceEnd);
        const where = JSON.stringify([kind, violated, traceEnd]);
        assert.equal(verdict === "agrees", kind === "counterexample" && traceEnd !== "" && violated === traceEnd, where);
        assert.equal(verdict === "disagrees", kind === "pass", where);
        assert.ok(["agrees", "disagrees", "error"].includes(verdict), where);
      }
    }
  }
});

test("the replay's count and pass keep their contracts in Node on verdict lists of any strings", () => {
  let state = 7;
  const next = (n: number) => (state = (state * 1103515245 + 12345) % 2147483648) % n;
  for (let n = 0; n < 2000; n++) {
    const verdicts = Array.from({ length: next(7) }, () => words[next(words.length)]!);
    const where = JSON.stringify(verdicts);
    assert.equal(disagreementCount(verdicts), disagreementsFrom(verdicts, 0), where);
    assert.equal(disagreementCount(verdicts), verdicts.filter(verdict => verdict !== "agrees").length, where);
    assert.equal(replayPasses(verdicts), verdicts.length > 0 && verdicts.every(verdict => verdict === "agrees"), where);
  }
  assert.equal(disagreementCount(Array.from({ length: 1_000_000 }, () => "error")), 1_000_000, "a long replay needs no stack");
});

/** The McpRoots harness's verdict before it called traceVerdict, from what `pdd-kit tool tla tlc` printed. */
function previousVerdict(output: string): string {
  if (/^COUNTEREXAMPLE/m.test(output) && /TraceUnfinished/.test(output)) return "agrees";
  if (/^PASS/m.test(output)) return "disagrees";
  return "error";
}

const fixtures = join(import.meta.dirname, "fixtures", "tla-replay");
// Each fixture with the outcome, the violated invariant, the verdict, and the verdict of the reading it replaced.
const cases: [string, string, string, string, string][] = [
  ["agrees", "counterexample", "TraceUnfinished", "agrees", "agrees"],
  ["agrees-initial", "counterexample", "TraceUnfinished", "agrees", "agrees"],
  ["disagrees", "pass", "", "disagrees", "disagrees"],
  ["other-invariant", "counterexample", "Small", "error", "error"],
  // The stricter rule: the old reading took any counterexample whose output named TraceUnfinished anywhere, here a module's name.
  ["other-invariant-mentions", "counterexample", "Small", "error", "agrees"],
  ["error", "error", "", "error", "error"],
  ["unchecked", "unchecked", "", "error", "error"],
];

test("the McpRoots harness reads each outcome TLC printed for a trace spec as traceVerdict decides it, as before except for another invariant's counterexample", () => {
  for (const [name, kind, violated, verdict, previous] of cases) {
    const output = readFileSync(join(fixtures, `${name}.txt`), "utf8");
    assert.deepEqual(tlcResult(output), { kind, violated }, name);
    assert.equal(verdictOf(output), verdict, name);
    assert.equal(verdictOf(output), traceVerdict(kind, violated, "TraceUnfinished"), name);
    assert.equal(previousVerdict(output), previous, name);
  }
});

test("the McpRoots harness judges a trace only from a run of pdd-kit tool tla tlc that exited 0 by itself, by the outcome on its first line, and fails when any trace ended in an error", () => {
  const agrees = readFileSync(join(fixtures, "agrees.txt"), "utf8");
  assert.deepEqual(runVerdict({ stdout: agrees, stderr: "a warning", code: 0, signal: null }), { verdict: "agrees", detail: "" }, "standard error is diagnostics, never the outcome");
  assert.equal(runVerdict({ stdout: agrees, stderr: "", code: 1, signal: null }).verdict, "error", "a command that failed judged nothing, whatever it printed");
  assert.match(runVerdict({ stdout: "", stderr: "Java wasn't found", code: 1, signal: null }).detail, /exited 1: Java wasn't found/);
  assert.equal(runVerdict({ stdout: agrees, stderr: "", code: null, signal: "SIGTERM" }).verdict, "error", "a stopped command judged nothing");
  assert.equal(runVerdict({ stdout: `Installing tla2tools.jar\n${agrees}`, stderr: "", code: 0, signal: null }).verdict, "error", "the outcome must be the first line");
  assert.equal(runVerdict({ stdout: "", stderr: "COUNTEREXAMPLE: invariant TraceUnfinished is violated, by this trace:", code: 0, signal: null }).verdict, "error", "an outcome on standard error isn't the command's");
  assert.equal(exitCodeOf({ recordOnly: false, verdicts: ["agrees", "disagrees"], errors: 0 }), 0, "a disagreement is a result, not a failed run");
  assert.equal(exitCodeOf({ recordOnly: false, verdicts: ["agrees", "error"], errors: 1 }), 1);
  assert.equal(exitCodeOf({ recordOnly: true, verdicts: [], errors: 0 }), 0);
  assert.equal(exitCodeOf({ recordOnly: true, verdicts: ["error"], errors: 1 }), 1);
});

test("pdd-kit tool tla differential takes the harness's replay summary, and refuses the line a recording-only run prints", async t => {
  const harness = temporary("pdd-kit-replay-summary-");
  t.after(() => rmSync(harness, { recursive: true, force: true }));
  const run = async (line: string) => {
    writeFileSync(join(harness, "print.mjs"), `console.log(${JSON.stringify(line)});\n`);
    writeFileSync(join(harness, "manifest.json"), JSON.stringify({ replay: ["node", "print.mjs"] }));
    const out = join(harness, `report-${Math.random().toString(36).slice(2)}.json`);
    await runTool("tla", "differential", [harness, "--out", out, "--cases", "3"], { out: () => {}, err: () => {} }, AbortSignal.timeout(60_000));
    return JSON.parse(readFileSync(out, "utf8")) as { cases: number; disagreements: number; errors: string[] };
  };
  const replayed = await run(summaryLine({ recordOnly: false, cases: 3, edgeCases: 1, recorded: 4, verdicts: ["agrees", "agrees", "agrees", "agrees"], errors: 0, examples: [] }));
  assert.deepEqual([replayed.cases, replayed.disagreements, replayed.errors], [3, 0, []]);
  for (const line of [summaryLine({ recordOnly: true, cases: 3, edgeCases: 1, recorded: 4, verdicts: [], errors: 0, examples: [] }), summaryLine({ recordOnly: false, cases: 3, edgeCases: 1, recorded: 0, verdicts: [], errors: 0, examples: [] })]) {
    const refused = await run(line);
    assert.ok(refused.errors.some(error => /names no whole, non-negative cases, edge_cases and disagreements/.test(error)), `${line}: ${JSON.stringify(refused.errors)}`);
  }
});

test("the McpRoots harness counts a planned trace that gave no verdict as an error, and refuses before it runs a worker count, a case count or a recorded-runs file it can't use", () => {
  assert.deepEqual(plannedVerdicts(["agrees"], 3), ["agrees", "error", "error"]);
  assert.deepEqual(plannedVerdicts(["agrees", "disagrees"], 2), ["agrees", "disagrees"]);
  assert.deepEqual(plannedVerdicts([], 0), []);
  assert.equal(exitCodeOf({ recordOnly: false, verdicts: [], errors: 0 }), 1, "a replay that judged no trace vouches for nothing");
  assert.deepEqual([undefined, "", "6", "0", "1", "-1", "1.5", "1e3", " 2", "9007199254740993", "x"].map(text => wholeSetting(text, 6, 1)), [6, 6, 6, undefined, 1, undefined, undefined, undefined, undefined, undefined, undefined]);
  assert.equal(wholeSetting("0", 100, 0), 0);
  const harness = join(import.meta.dirname, "..", "..", "..", "models", "tla", "McpRoots", "crosscheck", "replay.mjs");
  const refuse = (env: Record<string, string>) => spawnSync(process.execPath, [harness], { env: { ...process.env, ...env }, encoding: "utf8", timeout: 60_000 });
  const settings: Record<string, string>[] = [{ PDD_PARALLEL: "0" }, { PDD_CASES: "-1" }, { PDD_PARALLEL: "two" }, { PDD_RECORDED: join(import.meta.dirname, "no-such-recorded-runs.json") }];
  for (const env of settings) {
    const run = refuse(env);
    assert.equal(run.status, 2, `${JSON.stringify(env)}: ${run.stderr}`);
    assert.match(run.stderr, /nothing ran/, JSON.stringify(env));
    assert.equal(run.stdout, "", JSON.stringify(env));
  }
});
