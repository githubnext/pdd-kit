// What one replayed trace says, from what `pdd-kit tool tla tlc` printed for its trace spec: this file reads TLC's
// outcome and the invariant a counterexample violates from the printed text, and the proved rule in
// packages/core/src/backends/tla/replay-rules.ts decides the verdict from them.
import { traceVerdict } from "../../../../packages/core/src/backends/tla/replay-rules.ts";

/** The trace spec's invariant that the trace is unfinished: TLC reporting it violated means the model took every step. */
export const traceEnd = "TraceUnfinished";

/** The outcome `pdd-kit tool tla tlc` printed first (PASS, COUNTEREXAMPLE, UNCHECKED or ERROR), and the invariant a counterexample names; any other text is an error. */
export function tlcResult(output) {
  const line = /^(PASS:|COUNTEREXAMPLE:|UNCHECKED,|ERROR:).*$/m.exec(output)?.[0] ?? "";
  const kind = line.startsWith("PASS:") ? "pass" : line.startsWith("COUNTEREXAMPLE:") ? "counterexample" : line.startsWith("UNCHECKED,") ? "unchecked" : "error";
  const violated = kind === "counterexample" ? /^COUNTEREXAMPLE: invariant (\S+) is violated\b/.exec(line)?.[1] ?? "" : "";
  return { kind, violated };
}

/** The verdict of one trace: `agrees`, `disagrees` or `error`, as replay-rules.ts's traceVerdict decides it. */
export function verdictOf(output) {
  const { kind, violated } = tlcResult(output);
  return traceVerdict(kind, violated, traceEnd);
}
