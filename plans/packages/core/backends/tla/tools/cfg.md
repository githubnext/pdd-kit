Status: draft

# `pdd-kit tool tla cfg` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `core`, `interface`, `behavior` |

# Summary

- **What it does:** Validates a JSON model description and prints or writes its TLC configuration.
- **Entrypoints:**
  - `pdd-kit tool tla cfg` → `cfg`: Validates a JSON model description and prints or writes its TLC configuration.

[Module](__plan__.md) · [Research](../../../../../../research/packages/core/backends/tla/tools/cfg.md) · [Proof strategy](../../../../../../research/packages/core/backends/tla/tools/cfg.md#proof-strategy) · [Source](../../../../../../packages/core/src/backends/tla/tools.ts)

**Conditions and security:** Validation checks the model description, not the operators in the TLA+ module. The stated fairness is written as a comment, not added to the specification.

**Boundary case:** Given model.json names specification Spec, property EventuallyDone, fairness none, symmetry Perms and checkDeadlock true, and MC.cfg contains a prior configuration, I run pdd-kit tool tla cfg model.json --out MC.cfg. The required outcome: the command explains that symmetry can hide a liveness violation, exits 1 and leaves MC.cfg unchanged.

**Formal coverage:** The scenarios specify observable behavior. No end-to-end proof is claimed.

Related operations: [`pdd-kit tool <backend> <tool>`](../../tool-cli/run-tool.md).

## Decisions

This is a proposed acceptance rule, not a reviewed proof claim.

# Entrypoints

## 1. `pdd-kit tool tla cfg` → [`cfg`](https://github.com/githubnext/pdd-kit/blob/65714b3bb140feac8076adb4d2b22cd8c48404f5/packages/core/src/backends/tla/tools.ts#L94)

- **Description:** Validates a JSON model description and prints or writes its TLC configuration.

### Invariants

<details>
<summary>A temporal property combined with symmetry causes exit 1 before an existing output configuration is overwritten.</summary>

```mermaid
flowchart LR
    before["model.json names specification Spec, property EventuallyDone, fairness none, symmetry Perms and checkDeadlock true, and MC.cfg contains a prior configuration"] --> call["I run pdd-kit tool tla cfg model.json --out MC.cfg"] --> result["the command explains that symmetry can hide a liveness violation, exits 1 and leaves MC.cfg unchanged"]
```

**Caption:** A temporal property combined with symmetry causes exit 1 before an existing output configuration is overwritten.

**Tests**

<details>
<summary>Scenario: the command explains that symmetry can hide a liveness violation, exits 1 and leaves MC.cfg unchanged</summary>

```gherkin
@integration @planned
Scenario: the command explains that symmetry can hide a liveness violation, exits 1 and leaves MC.cfg unchanged
  Given model.json names specification Spec, property EventuallyDone, fairness none, symmetry Perms and checkDeadlock true, and MC.cfg contains a prior configuration
  When I run pdd-kit tool tla cfg model.json --out MC.cfg
  Then the command explains that symmetry can hide a liveness violation, exits 1 and leaves MC.cfg unchanged
```

</details>

</details>

# Glossary

[Glossary](../../../../../glossary.md)
