// What one replayed trace says, from how `pdd-kit tool tla tlc` ended its run of the trace spec: this file reads the
// command's exit and TLC's outcome line, and the proved rule in packages/core/src/backends/tla/replay-rules.ts decides
// the verdict from them.
import { disagreementCount, traceVerdict } from "../../../../packages/core/src/backends/tla/replay-rules.ts";

/** The trace spec's invariant that the trace is unfinished: TLC reporting it violated means the model took every step. */
export const traceEnd = "TraceUnfinished";

/**
 * The outcome `pdd-kit tool tla tlc` printed as the first line of its standard output (PASS, COUNTEREXAMPLE, UNCHECKED
 * or ERROR), and the invariant a counterexample names. A first line that is none of these is an error: the command
 * prints its outcome first, so anything else means it didn't judge the run.
 */
export function tlcResult(stdout) {
  const line = stdout.split("\n", 1)[0] ?? "";
  const kind = line.startsWith("PASS:") ? "pass" : line.startsWith("COUNTEREXAMPLE:") ? "counterexample" : line.startsWith("UNCHECKED,") ? "unchecked" : "error";
  const violated = kind === "counterexample" ? /^COUNTEREXAMPLE: invariant (\S+) is violated\b/.exec(line)?.[1] ?? "" : "";
  return { kind, violated };
}

/** The verdict of one trace from what `pdd-kit tool tla tlc` printed: `agrees`, `disagrees` or `error`, as replay-rules.ts's traceVerdict decides it. */
export function verdictOf(stdout) {
  const { kind, violated } = tlcResult(stdout);
  return traceVerdict(kind, violated, traceEnd);
}

const firstLines = text => text.trim().split("\n").slice(0, 3).join(" ");

/**
 * The verdict of one trace from a whole run of `pdd-kit tool tla tlc`: an error unless the command exited 0 by itself,
 * since only then did it print TLC's outcome; otherwise as `verdictOf` reads its standard output. Its standard error is
 * diagnostics, never the outcome. `detail` says why an error is one.
 */
export function runVerdict({ stdout, stderr, code, signal }) {
  if (signal) return { verdict: "error", detail: `pdd-kit tool tla tlc was stopped by ${signal}: ${firstLines(stderr || stdout)}` };
  if (code !== 0) return { verdict: "error", detail: `pdd-kit tool tla tlc exited ${code}: ${firstLines(stderr || stdout)}` };
  const verdict = verdictOf(stdout);
  return verdict === "error" ? { verdict, detail: firstLines(stdout) || firstLines(stderr) || "no output" } : { verdict, detail: "" };
}

/**
 * A whole-number setting from the environment: `fallback` when it is unset or empty, else its decimal digits read as a
 * safe integer of at least `least`, and undefined when it is anything else, which the harness refuses before it runs.
 */
export function wholeSetting(text, fallback, least) {
  if (text === undefined || text === "") return fallback;
  if (!/^[0-9]+$/.test(text)) return undefined;
  const value = Number(text);
  return Number.isSafeInteger(value) && value >= least ? value : undefined;
}

/** The verdicts of a replay of `planned` traces: those given, then an error for each planned trace that gave none, so a trace that never ran is never counted as checked. */
export function plannedVerdicts(verdicts, planned) {
  return [...verdicts, ...Array.from({ length: Math.max(0, planned - verdicts.length) }, () => "error")];
}

/**
 * The harness's exit status: 1 when any trace ended in an error, or a replay judged no trace at all, which the replay
 * can't vouch for; else 0. A disagreement is a result the summary reports, not a failure of the run.
 */
export function exitCodeOf({ recordOnly, verdicts, errors }) {
  return errors > 0 || (!recordOnly && verdicts.length === 0) ? 1 : 0;
}

/**
 * The harness's last line. A replay that judged at least one trace prints the summary `pdd-kit tool tla differential`
 * reads, {"cases", "edge_cases", "disagreements", "examples"}, with the disagreements disagreementCount gives. A run that
 * only recorded (for coverage), or a replay that judged no trace, checked nothing, so it prints a line with no cases and
 * no disagreements, which the differential refuses as a replay's summary.
 */
export function summaryLine({ recordOnly, cases, edgeCases, recorded, verdicts, errors, examples }) {
  if (recordOnly) return JSON.stringify({ recording_only: true, recorded, errors });
  if (verdicts.length === 0) return JSON.stringify({ replayed: 0, errors });
  return JSON.stringify({ cases, edge_cases: edgeCases, disagreements: disagreementCount(verdicts), examples });
}
