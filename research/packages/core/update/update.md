# `pdd-kit update`: evidence and limits

[Module](__research__.md) · [Plan](../../../../plans/packages/core/update/update.md) · [Invariants](../../../../plans/packages/core/update/update.md#invariants)

[Current implementation](../../../../packages/core/src/update.ts)

## Evidence

packages/core/test/update.test.ts checks a newer release, with the installer's arguments and the agents from setup's record, and a current, a newer installed, an unreachable and a failing update, and a source checkout.

## Proof strategy

Stand in for the lookup and the installer, and compare what runs and the exit code for each case.

This is a proposed test strategy. The boundary example is not a proof for other inputs.

**Trust boundary:** The installed copy's own installer verifies and installs the release.

[PDD Kit terms](../../../../plans/glossary.md)

Related operations: [`updateNotice`](../update-check/update-notice.md).
