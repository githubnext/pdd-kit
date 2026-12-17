# `updateNotice`: evidence and limits

[Module](__research__.md) · [Plan](../../../../plans/packages/core/update-check/update-notice.md) · [Invariants](../../../../plans/packages/core/update-check/update-notice.md#invariants)

[Current implementation](../../../../packages/core/src/update-check.ts)

## Evidence

packages/core/test/update.test.ts checks a newer, current, older and prerelease latest release, a notice shown the same day and a day later, a source checkout, both opt-outs, and a stale lookup that two calls start once.

## Proof strategy

Fix the clock and the cached state, and compare the notice and the lookups started for each case.

This is a proposed test strategy. The boundary example is not a proof for other inputs.

**Trust boundary:** GitHub names the latest release; only a stable release tag is kept.

[PDD Kit terms](../../../../plans/glossary.md)

Related operations: [`pdd-kit update`](../update/update.md).
