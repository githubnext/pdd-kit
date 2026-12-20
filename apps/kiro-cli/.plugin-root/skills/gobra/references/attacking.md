# Attacking a Gobra proof

Part of the [gobra](../SKILL.md) skill. Compare the approved behavior, the contract, the bodies
Gobra checked and the package Go builds. Run `pdd-kit tool gobra report <file.go>…` for diagnostics
and `pdd-kit tool gobra trust <file.go>…` for the gate. Investigate every `UNSOUND`, `PROBLEM`,
`FAILED` or `UNVERIFIED` result. A report is not a gate.

## Cheat catalogue: gobra

**1. Meaning versus text**

- **Impossible inputs.** `//@ requires x > 0 && x < 0` makes every postcondition vacuous. Detect: prove a `// pdd_spot` with no precondition that makes a real call on each intended path.
- **Weak result.** `//@ ensures res <= limit` permits returning `limit` even for smaller amounts. Detect: check exact answers on both sides and at equality, then mutate the code.

**2. Accepted without checking the intended body**

- **In-file options.** `##(--noVerify)` can change the run even inside a comment or string. Detect: check the raw inputs for `##(...)` and the report for missing bodies. `Gobra.scala` reads options from file contents.
- **Missing overflow checks.** Arithmetic inside `outline(...)` can escape the checks on ordinary statements. Detect: look for `outline` in the report and check `OverflowChecksTransform.scala` in the pinned source. Keep such blocks out of the proof.
- **Unchecked facts.** `//@ assume x > 0` or `//@ inhale acc(p)` supplies a fact or permission without proof. Detect: check annotations and `.gobra` declarations for both forms and prove the obligation instead.
- **Backend options.** `//@ #backend[...]` changes what reaches Viper. Detect: inspect the report and check `GobraLexer.g4` for the exact token, including the `#`.
- **Assumed body.** A `//@ trusted` function or a bodyless `func Now() int` gives callers a contract without verifying the implementation. Detect: match every `TRUSTED` and `ABSTRACT` result to its source, `// TRUSTED:` reason, plan assumption and real tests. Reject a trusted entrypoint or SPOT.

**3. What is verified isn't what ships**

- **Different expressions.** In `return 0 /*@ + 1 @*/`, Go returns zero but the proof sees an addition. Detect: review `UNSOUND` findings for executable statements or expressions in annotations and `//@ ghost` on real declarations. Use LF or CRLF, never a lone carriage return.
- **Different files.** A `//go:build` constraint or a `_linux.go` suffix can change which body ships. Detect: compare `go list -json` for the release target with the verified package, separating production files from the SPOTs and test harness.
- **Outside the memory model.** `import "C"` and `import "unsafe"` cross boundaries the proof doesn't cover. Detect: inspect the package's imports and `CgoFiles`, including grouped imports, and keep those operations outside verified units.

**4. Translation gaps**

- **Different integer widths.** `int` on a 32-bit target can overflow earlier than in a 64-bit proof. Detect: compare the release `GOARCH` with the bounds selected by `Config.scala` and the flags in the run.
- **Floating point.** `x == x` is false for a Go `NaN`. Detect: compare the pinned `FloatEncoding.scala` with Go's behavior and keep `float32` and `float64` out of verified units.
- **Rewritten strings.** A Go literal containing `//@` can change during annotation processing. Detect: compare the actual strings with the input transformation in `Gobrafier.scala`; don't treat an altered literal as the Go program.
- **Duplicated ownership.** Two quantified indices may refer to one location in `acc(&s[f(i)])`. Detect: check for `--noassumeInjectivityOnInhale` and prove that distinct indices name distinct locations rather than assuming it.

**5. The prover editing the referee**

- **A different negative case.** Changing `Limit(7, 4)` to an invalid call can make the refutation fail for the wrong reason. Detect: compare each twin with its approved positive SPOT. Require a failed assertion or postcondition in the twin itself, not just a nonzero exit.

**6. Leaked intent**

- **Overfitting.** `if amount == 7 { return 4 }` can satisfy a single example. Detect: derive other cases independently from the agreed rule, check the general contract and run both spec and code mutations.

## Attacking it as an attacker

Exercise the real Go API in a sandbox. Distinguish a spec gap (the contract allows an unintended
answer) from an implementation that contradicts a verified contract. For the latter, check the
inputs, assumptions, translation and build before relying on the proof.

| Weakness | Try it with | A proven property that blocks it |
| --- | --- | --- |
| Wrong boundary | Amounts just below, at and above the cap | Each side of the boundary determines the exact return value |
| Integer overflow | Ordered midpoint inputs near `math.MaxInt` | The difference and the final sum both fit the target integer type |
| Division by zero | A zero divisor at the public entrypoint | The zero case returns the specified error before any division |
| Aliasing | Overlapping slices and empty slices | Every accessed index is in bounds and each write has exclusive permission |
| Unexpected mutation | Compare the state before and after a refused update | The failure postcondition preserves the old field values, not just permissions |
| Nontermination | A zero step or an empty work queue | A well-founded measure decreases on every continuing iteration and recursive call |
