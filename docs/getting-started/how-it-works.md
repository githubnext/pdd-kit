# How PDD Kit works

This page is for people who use PDD Kit and want to know what happens between a request and a proof. For the parts of the code, see [Architecture](../agent-guides/architecture.md).

Your agent uses PDD Kit's skills to decide what needs a plan. You approve the rules. The verifier checks the code against them.

## Planning

The `pdd-plan` skill guides your agent through planning. Two reviewers check the spec and its examples before you approve the plan:

```mermaid
flowchart LR
    intent["Settle intent<br/>read code, ask what's open"] --> spec["Choose backends,<br/>write and check<br/>the spec and examples"]
    spec --> revA["Reviewer A"]
    spec --> revB["Reviewer B"]
    revA --> gate{"Both approve<br/>in one round?"}
    revB --> gate
    gate -- "findings" --> spec
    gate -- "yes" --> write["Write the plan and research<br/>plans/ and research/"]
```

For the files that planning writes, see [what you see](demos.md#what-you-see).

## Proving

The `pdd-prove` skill guides your agent through proof and repair. Two other agents try to find counterexamples. If the spec is wrong, you review the change before the proof continues:

```mermaid
flowchart LR
    prove["Implement and prove<br/>against the spec"] --> adv
    subgraph adv["Two adversaries"]
        advA["Adversary A"]
        advB["Adversary B"]
    end
    adv --> gate{"Neither breaks it<br/>in the same round?"}
    gate -- "code or proof broken" --> repair["Fix the code<br/>or the proof"]
    repair --> adv
    gate -- "spec broken" --> respec["Revise the spec for you<br/>to approve, never weaken it"]
    respec --> prove
    gate -- "yes" --> wire["Wire the proof into<br/>build and CI"]
```

## How PDD Kit chooses a proof tool

For native Lean, your agent runs Lean through Lake. For other languages, PDD Kit's registered backends run their pinned tools on your code to decide whether they can prove it.

```mermaid
flowchart TB
    unit["A unit of your code"] --> named{"Does the plan, or a project<br/>setting for its path, name a backend?"}
    named -- "yes" --> explicit["Use that backend,<br/>or stop and say why"]
    named -- "no" --> protocol{"A protocol between<br/>several actors?"}
    protocol -- "yes" --> tla["A TLA+ model"]
    protocol -- "no" --> native{"Written in Lean?"}
    native -- "yes" --> lean["Prove it directly<br/>with Lean"]
    native -- "no" --> inplace{"Does the language's backend<br/>accept the code in place?"}
    inplace -- "yes" --> proved["Prove it in place<br/>Verus, LemmaScript, Pulse, Gobra"]
    inplace -- "no" --> machine{"A state machine?"}
    machine -- "yes" --> tla
    machine -- "no" --> trusted["A trusted boundary<br/>with tests"]
```

For what each tool can check, see [Proof backends](../../packages/core/docs/proof-backends.md).

## How PDD Kit connects to your agent

PDD Kit is one core with a thin integration for each agent:

```mermaid
flowchart TB
    subgraph agents["Your coding agent"]
        native["Extension or plugin<br/>Atomic, Pi, OpenCode, Amp"]
        plugin["Plugin, extension or power<br/>Claude Code, Codex, Copilot CLI,<br/>Droid, Gemini CLI, Kiro CLI"]
    end
    subgraph core["PDD Kit core"]
        skills["Skills"]
        cmd["pdd-kit command"]
        grep["ast_grep"]
        backends["Proof backends<br/>at pinned versions"]
    end
    native --> skills
    native -- "built-in tool" --> grep
    plugin --> skills
    plugin -- "pdd-kit mcp" --> cmd
    skills -- "pdd-kit tool" --> cmd
    cmd --> grep
    cmd --> backends
```

To see what setup adds to each agent, see [What setup does for each agent](installation.md#what-setup-does-for-each-agent).
