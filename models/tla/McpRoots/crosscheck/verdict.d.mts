/** The trace spec's invariant that the trace is unfinished. */
export const traceEnd: string;
/** The outcome `pdd-kit tool tla tlc` printed as its first line, and the invariant a counterexample names. */
export function tlcResult(stdout: string): { kind: string; violated: string };
/** The verdict of one trace, as replay-rules.ts's traceVerdict decides it. */
export function verdictOf(stdout: string): string;
/** The verdict of one trace from a whole run of `pdd-kit tool tla tlc`, with why an error is one. */
export function runVerdict(run: { stdout: string; stderr: string; code: number | null; signal: string | null }): { verdict: string; detail: string };
/** The harness's exit status from how many traces ended in an error. */
export function exitCodeOf(errors: number): number;
/** The harness's last line: a replay's summary, or a recording-only line the differential refuses. */
export function summaryLine(run: { recordOnly: boolean; cases: number; edgeCases: number; verdicts: string[]; errors: number; examples: unknown[] }): string;
