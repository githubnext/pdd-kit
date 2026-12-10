import "./support/setup.ts";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { disagreementCount, disagreementsFrom, replayPasses, traceVerdict } from "../src/backends/tla/replay-rules.ts";
import { exitCodeOf, runVerdict, tlcResult, verdictOf } from "../../../models/tla/McpRoots/crosscheck/verdict.mjs";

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
const cases: [string, string, string, string][] = [
  ["agrees", "counterexample", "TraceUnfinished", "agrees"],
  ["agrees-initial", "counterexample", "TraceUnfinished", "agrees"],
  ["disagrees", "pass", "", "disagrees"],
  ["other-invariant", "counterexample", "Small", "error"],
  ["error", "error", "", "error"],
  ["unchecked", "unchecked", "", "error"],
];

test("the McpRoots harness reads each outcome TLC printed for a trace spec as it did before, and as traceVerdict decides it", () => {
  for (const [name, kind, violated, verdict] of cases) {
    const output = readFileSync(join(fixtures, `${name}.txt`), "utf8");
    assert.deepEqual(tlcResult(output), { kind, violated }, name);
    assert.equal(verdictOf(output), verdict, name);
    assert.equal(verdictOf(output), traceVerdict(kind, violated, "TraceUnfinished"), name);
    assert.equal(previousVerdict(output), verdict, name);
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
  assert.deepEqual([exitCodeOf(0), exitCodeOf(1), exitCodeOf(3)], [0, 1, 1]);
});
