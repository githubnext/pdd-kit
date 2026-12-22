---
name: gobra
description: >
  Specify, prove and review Go functions and methods in place with Gobra. Use for //@ and /*@ ... @*/
  contracts, gobra_specs.gobra, permissions and loop invariants, // TRUSTED: assumptions, pdd_spot
  tests and their refuted twins, or checking which Go bodies a proof covered. Use pdd-setup for tools.
license: MIT
---

# Go verified in place with Gobra

Prove the function the host calls, in its own Go package. `go build` ignores the proof annotations.
`go test` runs the real implementation. Neither checks the contract.

Run `pdd-kit tool backend <file.go>` on the target and `pdd-kit tool gobra knowledge <file.go>` for
setup, check, prove and CI commands. Use [pdd-setup](../pdd-setup/SKILL.md) if the tools aren't ready.
PDD Kit supplies Gobra, Java and Z3. Put the project's `go` on `PATH` for the build and tests.
A backend choice for a planned path is provisional. Rerun it on the actual files. Selection uses
`--noVerify` to check translation, not to prove the code.

What Gobra supports is checked against the installed tool: run it on a small probe, or read its source;
never docs, memory or a list. `pdd-kit tool gobra source` points to the pinned checkout. Check
`Gobrafier.scala` for how Go comments become Gobra, `GobraParser.g4` for syntax and the translator's
encodings for meaning. Probe the suspect construct with its imports available. Record the diagnostic
or source line, not a missing dependency, as the reason for a refusal.

## Where things go

A module can contain many packages. Check each package with its own sources, specs and SPOTs, as in
[the worked example](references/annotations.md).

- Put `//@` or `/*@ ... @*/` contracts above the real function or method in its `.go` file. Put
  loop invariants and proof steps in that same file.
- Keep shared predicates and ghost lemmas in **one `gobra_specs.gobra` beside the Go files**, with
  the same `package` clause. Write Gobra directly there, without annotation delimiters. Don't put
  a second implementation there or collect unrelated packages' specs at the module root. A check of
  a [standalone spec](../pdd-plan/SKILL.md#standalone-specifications) isn't a proof of an implementation:
  `trust` needs production Go source in the package.
- Put positive `// pdd_spot` functions in `*_spots_test.go` in that package, without importing
  `testing`. Call them and check their answers in ordinary `*_test.go` tests.
- Give each false twin its own sibling `*_refute_<name>.go` with `//go:build pdd_refute_<name>`
  above the package clause. Keep that tag off in normal builds and tests.

## Model

Identify what each caller supplies and what it can observe on success and failure. State exact results,
state changes and what stays unchanged. Model ownership with permissions such as `acc(&c.Value)` and
`acc(&s[i])`. Account for aliases and what each goroutine receives and returns. Show that the initial
state satisfies the invariant and each transition preserves it.

Use a Go toolchain with `os.OpenRoot` for the trust gate. Check integer widths against the release target. Don't carry a proof using 64-bit `int` over to a
32-bit build. Keep the verified package self-contained. Put imports such as `testing` in ordinary tests.
Use built-in integer types, not aliases or named integers. Keep floating point, interfaces, bitwise
complement, parallel assignments and multiple return expressions out of verified units. If the installed tools
can't faithfully check a unit, record why in the plan. Model a protocol or state machine beside its
source with [TLA+](../tla/SKILL.md); otherwise name the unproven boundary and test it.

## Specify

Follow [pdd-plan](../pdd-plan/SKILL.md). State only preconditions the callers can meet. Above each
`ensures` or `preserves` that states an invariant, write its sentence from the plan as a `//` comment,
word for word. For several clauses stating one invariant, put it above the first.

Keep existing bodies. Only where the implementation is missing, use a Go stub such as
`{ panic("not implemented") }`. To check SPOTs against the contract before proving a body, mark
that function temporarily `//@ trusted` for planning. This leaves the body unchecked. Report it as
unfinished, never as a trusted dependency. Don't run the stub or add a `// TRUSTED:` justification
just to get it through the gate.

For each SPOT, make the call with concrete inputs and require the exact answer without assuming it.
Check the same call with a wrong answer in the refuted twin. Run `pdd-kit tool gobra check <file.go>`
on the package, then `pdd-kit tool gobra check <refute-file.go>` on each twin separately. Require a pass for
the positive cases and a verification failure at the wrong postcondition or assertion for each twin.
A parse error, unmet precondition, overflow or tool failure isn't a refutation.

## Prove

After approval, follow [pdd-prove](../pdd-prove/SKILL.md). Implement missing bodies and remove all
temporary `//@ trusted` markers. Add permissions, loop invariants, termination measures and lemmas as
needed. Never weaken an approved contract or SPOT. Return a wrong spec to planning.

- Run the prove command from `knowledge`. `pdd-kit tool gobra trust <file.go>…` runs the pinned
  verifier with `--overflow`, `--noassumeInjectivityOnInhale` and `--checkConsistency`. It checks the
  package against the Go build, accounts for assumptions and checks refuted twins separately. Name
  the plan's `.go` and `.gobra` sources, not the test harness or refuted files.
- Inspect `pdd-kit tool gobra report <file.go>…` for diagnostics and the `stats.json` member results.
  Check every intended function, method and positive SPOT for a successfully verified local body.
  An imported contract, a `TRUSTED` or `ABSTRACT` result, or a report exiting zero isn't such evidence.
- Each outside assumption needs a contract, its own `// TRUSTED: <why>` directly above the `trusted`
  marker, bodyless declaration or domain axiom, and a test of the real behavior. List each in the
  plan's Trusted Computing Base. Never trust the entrypoint or a SPOT, or add an axiom to finish a proof.
- Run `go build ./...` and `go test ./...` in the module. Compiling tests with `go test -c` doesn't
  run them. A passing trust check records a receipt, not a completed review. When shipping, use
  [pdd-ship](../pdd-ship/SKILL.md) and the CI gate `pdd-kit tool gobra trust-gate` writes.

### Search structurally with `ast_grep`

Search `.go` files one pattern at a time. Use text search for annotation comments and `.gobra` declarations.

- Functions and methods with results: `func $NAME($$$) $RET { $$$ }` and `func ($$$) $NAME($$$) $RET { $$$ }`
- Potentially narrowing conversions: `int32($EXPR)`
- Three-clause loops needing invariants: `for $INIT; $COND; $POST { $$$ }`
- Goroutine launches to check for ownership transfers: `go $CALL($$$)`

## Attack

Compare the contracts, SPOTs and build inputs with the approved plan. Rerun the verifier yourself.
Follow the [audit checklist](references/attacking.md), including comparisons with the running code.

While planning, use `pdd-kit tool gobra mutate --kind spec` on the contracts with the SPOTs as
`--input`. After proving, use `--kind code` on the implementation with its proof inputs. Supply
`--work` and `--out` for each run. Investigate survivors and give `pdd-kit tool gobra spec-quality`
the full reports, not a sample. After your last fix, run the full set directly, not a sample first:
every run first checks the unmutated files, which `mutate` times before any mutant. Neither a clean report nor a passing gate replaces independent review.
