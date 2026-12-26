/**
 * The `records` of a tool's output that was read whole: with any `unread` part it throws, naming the first few, so what
 * the output lists is never taken for all of it. For a caller with no trust ledger to refuse in; `what` says what the
 * output is.
 */
export function whole<T>(what: string, records: readonly T[], unread: readonly string[]): T[] {
  if (unread.length > 0) throw new Error(`${what} can't be read whole: ${unread.slice(0, 3).join("; ")}`);
  return [...records];
}
