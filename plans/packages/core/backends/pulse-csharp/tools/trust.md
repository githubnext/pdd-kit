Status: draft

# `pdd-kit tool pulse-csharp trust` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `core`, `interface`, `behavior` |

# Summary

- **What it does:** Checks palcs and F* evidence against each required C# member, its trusted assumptions and the project's Release build.
- **Entrypoints:**
  - `pdd-kit tool pulse-csharp trust` → `trust`: Checks palcs and F* evidence against each required C# member, its trusted assumptions and the project's Release build.

[Module](__plan__.md) · [Research](../../../../../../research/packages/core/backends/pulse-csharp/tools/trust.md) · [Proof strategy](../../../../../../research/packages/core/backends/pulse-csharp/tools/trust.md#proof-strategy) · [Source](../../../../../../packages/core/src/backends/pulse-csharp/tools.ts)

**Conditions and security:** The gate relies on the supplied translation artifacts, F* messages and project evaluation. A comment can explain permitted assumptions but cannot turn Pal.Assume into a proof.

**Boundary case:** Given src/Ledger.cs calls Pal.Assume on line 12 below a TRUSTED reason and out/cs/diagnostics.json reports PALCS0902 there as a warning, I run pdd-kit tool pulse-csharp trust --out out/cs --palcs /opt/palcs src/Ledger.cs. The required outcome: the account prints ASSUMPTION PALCS0902 for line 12 and exits 1.

**Formal coverage:** The scenarios specify observable behavior. No end-to-end proof is claimed.

Related operations: [`pdd-kit tool <backend> <tool>`](../../tool-cli/run-tool.md).

## Decisions

This is a proposed acceptance rule, not a reviewed proof claim.

# Entrypoints

## 1. `pdd-kit tool pulse-csharp trust` → [`trust`](https://github.com/githubnext/pdd-kit/blob/65714b3bb140feac8076adb4d2b22cd8c48404f5/packages/core/src/backends/pulse-csharp/tools.ts#L142)

- **Description:** Checks palcs and F* evidence against each required C# member, its trusted assumptions and the project's Release build.

### Invariants

<details>
<summary>A PALCS0902 warning for Pal.Assume fails the gate even with a TRUSTED reason directly above the call.</summary>

```mermaid
flowchart LR
    before["src/Ledger.cs calls Pal.Assume on line 12 below a TRUSTED reason and out/cs/diagnostics.json reports PALCS0902 there as a warning"] --> call["I run pdd-kit tool pulse-csharp trust --out out/cs --palcs /opt/palcs src/Ledger.cs"] --> result["the account prints ASSUMPTION PALCS0902 for line 12 and exits 1"]
```

**Caption:** A PALCS0902 warning for Pal.Assume fails the gate even with a TRUSTED reason directly above the call.

**Tests**

<details>
<summary>Scenario: the account prints ASSUMPTION PALCS0902 for line 12 and exits 1</summary>

```gherkin
@integration @planned
Scenario: the account prints ASSUMPTION PALCS0902 for line 12 and exits 1
  Given src/Ledger.cs calls Pal.Assume on line 12 below a TRUSTED reason and out/cs/diagnostics.json reports PALCS0902 there as a warning
  When I run pdd-kit tool pulse-csharp trust --out out/cs --palcs /opt/palcs src/Ledger.cs
  Then the account prints ASSUMPTION PALCS0902 for line 12 and exits 1
```

</details>

</details>

# Glossary

[Glossary](../../../../../glossary.md)
