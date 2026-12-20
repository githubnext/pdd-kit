# `pdd-kit tool gobra trust`: evidence and limits

[Module](__research__.md) · [Plan](../../../../../../plans/packages/core/backends/gobra/tools/trust.md) · [Invariants](../../../../../../plans/packages/core/backends/gobra/tools/trust.md#invariants)

[Current implementation](../../../../../../packages/core/src/backends/gobra/tools.ts)

## Evidence

The gate holds the repository open with Go’s `os.OpenRoot` and refuses links on the way to an input. It copies each package’s Go files, specifications, tests, refutations and module metadata to a private directory. Gobra and the Go build read that copy. Before accepting the result, the gate compares the input list and bytes with the working tree and the copy. A change, a cancelled subprocess or an incomplete report stops proof credit.

`gobraTrust` records every input file, member obligation, missing declared function, and refuted SPOT in a single `TrustLedger`, checks `go list -json` via `readGoList`, verifies `go build` and `go test -c` parity, and requires Viper verification failures in `stats.json` for sibling `*_refute_*.go` files.

The [body evidence rule](../../../../../../packages/core/src/backends/gobra/evidence-rules.ts) accepts a result only for a concrete, non-trusted body from the current verification task. It must be local and checked. A proof needs success. A refutation needs failure, and the caller also checks the diagnostic and source location. The rule does not establish that the statistics are complete or that compiling two inputs gives them the same meaning.

## Proof strategy

Exercise `gobraTrust` with unit tests covering every soundness hazard, missing or stray `// TRUSTED:` comments, `stats.json` tampering, `go list` drift, positive SPOTs, and refuted SPOTs, plus end-to-end verification against the pinned Gobra jar.

`pdd-kit tool lemmascript trust packages/core/src/backends/gobra/evidence-rules.ts packages/core/src/backends/gobra/evidence-rules.test.ts` checks the decision and its examples, including a false claim that an imported failure counts as a refutation.

**Trust boundary:** Gobra's soundness rests on the pinned Gobra jar, Viper Silicon, Z3, and the stock Go compiler checked by `go list` and `go build`.

[PDD Kit terms](../../../../../../plans/glossary.md)

Related operations: [`pdd-kit tool <backend> <tool>`](../../tool-cli/run-tool.md).
