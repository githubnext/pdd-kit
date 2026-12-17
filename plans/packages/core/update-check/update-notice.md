Status: draft

# `updateNotice` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `cli`, `installer`, `behavior` |

# Summary

- **What it does:** Returns the notice an agent shows when a newer stable PDD Kit release is out, at most once a day, and starts the next daily lookup of the latest release without waiting for it.
- **Entrypoints:**
  - `updateNotice`: Returns the notice an agent shows when a newer stable PDD Kit release is out, at most once a day, and starts the next daily lookup of the latest release without waiting for it.

[Module](__plan__.md) · [Research](../../../../research/packages/core/update-check/update-notice.md) · [Proof strategy](../../../../research/packages/core/update-check/update-notice.md#proof-strategy) · [Source](../../../../packages/core/src/update-check.ts)

**Conditions and security:** Never installs anything. Never shows a notice for a source checkout (0.0.0) or while PDD_KIT_NO_UPDATE_CHECK or PDD_KIT_OFFLINE is set. Writes only its own file in ~/.pdd-kit/state, staged privately and renamed into place.

**Boundary case:** Given a last lookup under a day old that found a newer stable release, and a notice already shown for it today, an agent asks for the notice again. The required outcome: no notice, and no new lookup.

**Formal coverage:** The scenarios specify observable behavior. No end-to-end proof is claimed.

Related operations: [`pdd-kit update`](../update/update.md).

## Decisions

This is a proposed acceptance rule, not a reviewed proof claim.

# Entrypoints

## 1. `updateNotice`

- **Description:** Returns the notice an agent shows when a newer stable PDD Kit release is out, at most once a day, and starts the next daily lookup of the latest release without waiting for it.

### Invariants

<details>
<summary>A newer release is announced at most once a day, and looked up at most once a day.</summary>

```mermaid
flowchart LR
    before["a last lookup under a day old that found a newer stable release, and a notice already shown for it today"] --> call["an agent asks for the notice again"] --> result["no notice, and no new lookup"]
```

**Caption:** A newer release is announced at most once a day, and looked up at most once a day.

**Tests**

<details>
<summary>Scenario: no notice, and no new lookup</summary>

```gherkin
@unit
Scenario: no notice, and no new lookup
  Given a last lookup under a day old that found a newer stable release, and a notice already shown for it today
  When an agent asks for the notice again
  Then no notice, and no new lookup
```

</details>

</details>

# Glossary

[Glossary](../../../glossary.md)
