# `pdd-kit tool gobra check`: evidence and limits

[Module](__research__.md) · [Plan](../../../../../../plans/packages/core/backends/gobra/tools/check.md) · [Invariants](../../../../../../plans/packages/core/backends/gobra/tools/check.md#invariants)

[Current implementation](../../../../../../packages/core/src/backends/gobra/tools.ts)

## Evidence

`goPackages` groups files by directory. `gobraCheck` rejects unsupported inputs, runs Gobra and requires a successful exit and a clean verification summary for every package.

## Proof strategy

Check the [Go example](../../../../../../apps/skills/core/gobra/references/annotations.md) twice. First name the implementation. Then name its refutation and check that the failure points to the false postcondition. A syntax error or failed process does not establish a refutation.

**Trust boundary:** `check` does not compare the package with the Go build or justify assumptions. Use [the trust gate](trust.md) for that.

[PDD Kit terms](../../../../../../plans/glossary.md)
