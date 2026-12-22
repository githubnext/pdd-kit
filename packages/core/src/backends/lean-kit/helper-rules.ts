/**
 * How one of Lean's programs pdd-kit runs on a built project, Lean's audit or the refuted-SPOT check's command reader,
 * runs in one run of a gate or report (helpers.ts): the ways it runs, in order. `pin` is the SHA-256 pdd-kit pins for
 * the program's native build on this platform and toolchain, "" when it pins none; `binary` is the SHA-256 of the
 * native build installed, "" when none is there or it can't be read whole; `source` is the SHA-256 of the source the
 * interpreter would run, and `pinnedSource` the one the pinned build is made from.
 *
 * Every input is known before the program starts, and none says how a run went, so nothing a run prints or exits with
 * can choose how it runs: it runs one way, once, and its answer is that run's, a refusal included.
 */
export function helperAttempts(pin: string, binary: string, source: string, pinnedSource: string): string[] {
  // A program runs exactly once, natively only when a native build is pinned and the installed one has its SHA-256 and is built from the source the interpreter would run, else through Lean's interpreter, never one way after the other
  //@ ensures \result.length === 1
  //@ ensures \result[0] === "native" <==> (pin !== "" && binary === pin && source === pinnedSource)
  //@ ensures \result[0] === "interpreted" <==> !(pin !== "" && binary === pin && source === pinnedSource)
  if (pin !== "" && binary === pin && source === pinnedSource) return ["native"];
  return ["interpreted"];
}
