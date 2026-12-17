Status: draft

# `pdd-kit update` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `cli`, `installer`, `security` |

# Summary

- **What it does:** Updates the installer's copy of PDD Kit to the latest stable release with that copy's own installer, then sets up the agents setup last named again.
- **Entrypoints:**
  - `runUpdate`: Updates the installer's copy of PDD Kit to the latest stable release with that copy's own installer, then sets up the agents setup last named again.

[Module](__plan__.md) · [Research](../../../../research/packages/core/update/update.md) · [Proof strategy](../../../../research/packages/core/update/update.md#proof-strategy) · [Source](../../../../packages/core/src/update.ts)

**Conditions and security:** Never installs an older release or a prerelease. Never replaces a source checkout. The installer checks the release's SHA-256 sums and provenance, and replaces the copy only once the new one loads.

**Boundary case:** Given an installed release as new as the latest stable release, the person runs pdd-kit update. The required outcome: it says that PDD Kit is up to date, runs no installer, and exits 0.

**Formal coverage:** The scenarios specify observable behavior. No end-to-end proof is claimed.

Related operations: [`updateNotice`](../update-check/update-notice.md).

## Decisions

This is a proposed acceptance rule, not a reviewed proof claim.

# Entrypoints

## 1. `runUpdate`

- **Description:** Updates the installer's copy of PDD Kit to the latest stable release with that copy's own installer, then sets up the agents setup last named again.

### Invariants

<details>
<summary>An up-to-date install is never reinstalled or downgraded.</summary>

```mermaid
flowchart LR
    before["an installed release as new as the latest stable release"] --> call["the person runs pdd-kit update"] --> result["it says that PDD Kit is up to date, runs no installer, and exits 0"]
```

**Caption:** An up-to-date install is never reinstalled or downgraded.

**Tests**

<details>
<summary>Scenario: it says that PDD Kit is up to date, runs no installer, and exits 0</summary>

```gherkin
@unit
Scenario: it says that PDD Kit is up to date, runs no installer, and exits 0
  Given an installed release as new as the latest stable release
  When the person runs pdd-kit update
  Then it says that PDD Kit is up to date, runs no installer, and exits 0
```

</details>

</details>

# Glossary

[Glossary](../../../glossary.md)
