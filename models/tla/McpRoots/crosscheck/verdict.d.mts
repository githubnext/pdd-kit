/** The trace spec's invariant that the trace is unfinished. */
export const traceEnd: string;
/** The outcome `pdd-kit tool tla tlc` printed first, and the invariant a counterexample names. */
export function tlcResult(output: string): { kind: string; violated: string };
/** The verdict of one trace, as replay-rules.ts's traceVerdict decides it. */
export function verdictOf(output: string): string;
