Status: draft

# `pdd-kit tool gobra check` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `core`, `interface`, `behavior` |

# Summary

- **What it does:** Checks the Go packages you name with Gobra. A successful check is not a trust verdict.
- **Entrypoints:**
  - `pdd-kit tool gobra check` → `check`: Runs the pinned verifier on the package files and prints its result.

[Module](__plan__.md) · [Research](../../../../../../research/packages/core/backends/gobra/tools/check.md) · [Proof strategy](../../../../../../research/packages/core/backends/gobra/tools/check.md#proof-strategy) · [Source](../../../../../../packages/core/src/backends/gobra/tools.ts)

**Conditions and security:** Refuse unsupported source forms before verification. A missing tool or incomplete verification is not a pass.

**Boundary case:** A refutation file next to a working function must not break the normal check. Naming that file explicitly must check the false claim.

**Formal coverage:** The examples check the command. They do not prove the verifier or the compiler.

## Decisions

Use `trust` for the final verdict, including the build and the reason for each expected failure.

# Entrypoints

## 1. `pdd-kit tool gobra check` → `check`

- **Description:** Check each package separately with its shared specifications and positive proof tests. Include a refutation only when named.

### Invariants

<details>
<summary>An explicitly named refutation is never dropped from the check.</summary>

```mermaid
flowchart LR
    input["False postcondition in the named file"] --> check["Check it with its package"] --> result["Report the failed postcondition"]
```

**Caption:** An explicitly named refutation is never dropped from the check.

**Tests**

<details>
<summary>Scenario: the explicitly named false claim fails</summary>

```gherkin
@integration @planned
Scenario: the explicitly named false claim fails
  Given the verified function caps 7 at 4 and its refutation claims 7
  When I run pdd-kit tool gobra check limit_refute_uncapped.go
  Then Gobra rejects the false postcondition and the command exits nonzero
```

</details>

</details>

# Glossary

[Glossary](../../../../../glossary.md)
