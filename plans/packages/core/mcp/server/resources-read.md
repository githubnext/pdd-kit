Status: draft

# `resources/read` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `core`, `interface`, `behavior` |

# Summary

- **What it does:** Returns the status footer for the requested resource.
- **Entrypoints:**
  - `resources/read` → `readResource`: Returns the status footer for the requested resource.

[Module](__plan__.md) · [Research](../../../../../research/packages/core/mcp/server/resources-read.md) · [Proof strategy](../../../../../research/packages/core/mcp/server/resources-read.md#proof-strategy) · [Source](../../../../../packages/core/src/mcp/server.ts)

[McpProgress correspondence](../../../../../research/packages/core/mcp/server/status-permissions-model.md)

**Conditions and security:** Use the thread location only under the active project permissions.

**Boundary case:** Given an initialized client, it requests an unlisted URI file:///outside. The required outcome: the server returns an error, not a status line.

**Formal coverage:** The scenarios specify observable behavior. No end-to-end proof is claimed.

Related operations: [`pdd_status`](pdd-status.md).

## Decisions

This is a proposed acceptance rule, not a reviewed proof claim.

# Entrypoints

## 1. `resources/read` → [`readResource`](https://github.com/githubnext/pdd-kit/blob/65714b3bb140feac8076adb4d2b22cd8c48404f5/packages/core/src/mcp/server.ts#L255)

- **Description:** Returns the status footer for the requested resource.

### Invariants

<details>
<summary>A different resource URI does not expose a project footer.</summary>

```mermaid
flowchart LR
    before["an initialized client"] --> call["it requests an unlisted URI file:///outside"] --> result["the server returns an error, not a status line"]
```

**Caption:** A different resource URI does not expose a project footer.

**Tests**

<details>
<summary>Scenario: the server returns an error, not a status line</summary>

```gherkin
@integration @planned
Scenario: the server returns an error, not a status line
  Given an initialized client
  When it requests an unlisted URI file:///outside
  Then the server returns an error, not a status line
```

</details>

</details>

# Glossary

[Glossary](../../../../glossary.md)
