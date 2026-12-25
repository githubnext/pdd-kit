<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/hero-dark.png" />
    <source media="(prefers-color-scheme: light)" srcset=".github/assets/hero-light.png" />
    <img src=".github/assets/hero-light.png" alt="PDD Kit: Proof infrastructure to ship code you can trust." width="100%" />
  </picture>
</p>

# Proof-Driven Development Kit

PDD Kit gives your coding agent skills and tools to prove that your code does what you want. You describe the behavior. Your agent writes it as logical rules, proves that the code follows them, and adds the check to your CI.

[Install](#install) · [First verification task](#run-your-first-verification-task) · [Languages](#supported-languages) · [Agents](#supported-agents) · [Example](#example) · [How it works](#how-it-works) · [Docs](#documentation)

## Why prove code?

Suppose your store offers free shipping on orders of \$50 or more. Tests at \$49.99 and \$50.01 both pass, but your code still charges shipping at exactly \$50.

Tests check examples. With [formal verification](https://en.wikipedia.org/wiki/Formal_verification), you can prove mathematically that the fee is correct for **every valid order total**, including the ones you didn't test.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/feature-prove-dark.webp" />
    <img src=".github/assets/feature-prove-light.webp" alt="Tests pass at $49.99 and $50.01, but the proof finds a $5 fee at exactly $50. Changing the comparison from greater than to greater than or equal to fixes the rule." width="600" />
  </picture>
</p>

## Install

You need macOS, Linux or Windows, a current LTS release of [Node.js](https://nodejs.org) with `npm`, and a [supported coding agent](#supported-agents).

On macOS and Linux, run:

```bash
curl -fsSL https://raw.githubusercontent.com/githubnext/pdd-kit/main/scripts/install.sh | bash
```

On Windows, run in PowerShell:

```powershell
irm https://raw.githubusercontent.com/githubnext/pdd-kit/main/scripts/install.ps1 | iex
```

The installer adds PDD Kit to each supported agent it finds, and tells you which ones to restart. You don't need a compiler, a GitHub account or administrator rights.

For the full requirements, or to choose agents, preview the changes, update or uninstall, see [Install PDD Kit](docs/getting-started/installation.md).

> [!NOTE]
> PDD Kit is a research prototype from [Microsoft Research](https://www.microsoft.com/en-us/research/) and [GitHub Next](https://githubnext.com). It can change significantly between [releases](https://github.com/githubnext/pdd-kit/releases).

## Run your first verification task

1. Open your project in your coding agent and ask:

   ```text
   Verify my codebase.
   ```

1. Answer your agent's questions about what the code should do. For anything larger than one small, pure function, it then writes a plan in your project's `plans/` folder.
1. Review the rules in the plan. When they match what you want and the plan says `Status: ready to prove`, tell your agent:

   ```text
   Prove the plan.
   ```

Your agent finishes the code, runs the verifier and tests, and reports what passed or what stopped it.

**A proof covers only the rules you approve.** If a rule is wrong or missing, proven code can still do the wrong thing. Review the rules and assumptions before you rely on the result.

You can also ask for a new project or a migration:

| Task | What to ask |
| --- | --- |
| New project | Build a verified checkout service. Charge \$5 for shipping if the total after discounts is under \$50. Otherwise, shipping is free. |
| Migration | Migrate checkout into this service. Preserve the shipping rules and show me which behaviors you can prove equivalent. |

Your agent follows your project's language. If a new project or migration names no language, your agent uses **Lean**. For more prompts and what to expect, see [Demos](docs/getting-started/demos.md).

## Supported languages

PDD Kit helps you prove code in place, in the same modules you build and ship:

| Language | Proof tool |
| --- | --- |
| **Lean** | Lean |
| **Rust** | Verus |
| **TypeScript** | LemmaScript |
| **C** | Pulse |
| **C#** | Pulse |
| **Go** | Gobra |

One codebase can mix languages, such as a TypeScript frontend and a Rust backend. Not every feature of a language supports a proof on the code itself. See [which tools can check your code](packages/core/docs/proof-backends.md).

For protocols and state machines, your agent can check a TLA+ model and compare it with the implementation through tests. A proof about the model alone doesn't prove the code.

## Supported agents

Choose your agent for setup instructions and examples:

| Integration | Agents |
| --- | --- |
| Extension or package | [Atomic](apps/atomic-extension/README.md), [Pi](apps/pi-extension/README.md), [Gemini CLI](apps/gemini/README.md) |
| Plugin | [Claude Code](apps/claude-code-plugin/README.md), [Codex](apps/codex/README.md), [Copilot CLI](apps/copilot/README.md), [Droid](apps/droid-plugin/README.md), [OpenCode](apps/opencode-plugin/README.md), [Amp](apps/amp-plugin/README.md) |
| Power | [Kiro CLI](apps/kiro-cli/README.md) on macOS and Linux |

To confirm that your agent loaded PDD Kit, see [how to check your integration](docs/reference/verifying-your-install.md#check-your-agents-integration).

## Getting the rules right

A verifier checks that your code meets a set of logical rules called a **specification** (or **spec**). Your job is to make sure the spec captures what you want your code to do. With PDD Kit, that is your **only** job, and PDD Kit helps you with it:

- **It finds what needs a spec.** That is typically a tiny fraction of your code.
- **It asks in plain language.** Your agent reads the code, tests and documentation to work out what you likely intend, then asks about the rest.
- **It writes the spec** in the proof language that matches your programming language.
- **It tests the spec.** The spec must be neither too strict nor too loose, and it must agree with your tests.
- **It names what isn't proven.** External functions with no proof of correctness are the **trusted code base**. PDD Kit suggests specs for them and tests that they behave as those specs say.
- **It works through failed proofs with you.** You refine the spec or change the code until the proof goes through.

## Example

Here's how you and your agent could verify the shipping rule from checkout to the final fee.

### Decide what to prove

You say: “Shipping costs \$5. Make it free at \$50.” Your agent reads the code, tests and history, then asks about the cutoff. You confirm that exactly \$50 qualifies.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/feature-plan-dark.webp" />
    <img src=".github/assets/feature-plan-light.webp" alt="Shipping costs $5. PDD Kit asks whether an order of exactly $50 should ship free. You approve free shipping for orders of $50 or more." width="600" />
  </picture>
</p>

### Prove the code

After you approve the plan, your agent runs the verifier. The proof fails because the code uses `>` instead of `>=`. Your agent fixes the comparison and runs the check again.

### Test the spec

Two independent agents look for cases where the proof passes but the store still charges the wrong fee. They find that checkout ignores a \$10 coupon and sends the original \$50 instead of the discounted \$40.

You confirm that the cutoff applies **after discounts**. Your agent revises the plan for your approval, fixes checkout, and proves that the \$40 order costs \$5 to ship.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/feature-fail-dark.webp" />
    <img src=".github/assets/feature-fail-light.webp" alt="The fee calculation is correct, but checkout passes $50 even after a $10 coupon reduces the order to $40. You confirm the cutoff applies after discounts. The agent passes the discounted total and proves the $40 order costs $5 to ship." width="600" />
  </picture>
</p>

### Ship it

Your agent adds the proof check to your build and CI. If a later change skips the discount, the checkout proof fails in CI even if the shipping function's tests pass.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/feature-ci-dark.webp" />
    <img src=".github/assets/feature-ci-light.webp" alt="A later pull request removes the discount from the shipping fee calculation. Two unit tests still pass because they call the fee function directly. The checkout proof fails on the $10 coupon, blocking the merge." width="600" />
  </picture>
</p>

### Read the report

The specs and proofs sit next to the code they cover, ready for a pull request. The report in `plans/` separates what is proven from what isn't:

| Label | What it means | Shipping example |
| --- | --- | --- |
| **Proven** | The proof passed for every input the spec covers, under its stated assumptions. | Checkout applies the \$50 cutoff after discounts. |
| **Tested** | The tests passed for specific examples. | A browser test checks the displayed fee. |
| **Trusted** | The proof relies on an assumption it doesn't check. | The coupon service returns a valid discount. |
| **Not applicable** | The property is outside this spec. | How fast the page loads. |

## How it works

Your agent uses PDD Kit's skills to decide what needs a plan. You approve the rules. The verifier checks the code against them.

```mermaid
flowchart LR
    ask["You describe<br/>the behavior"] --> scope{"One small,<br/>pure function?"}
    scope -- "Yes" --> inline["Check it directly"]
    scope -- "No" --> plan["Your agent writes<br/>and tests the spec"]
    plan -- "You approve" --> prove["Run the verifier<br/>and review the proof"]
    prove -- "Spec needs revision" --> plan
    prove -- "Checks pass" --> ship["Add checks to<br/>the build and CI"]
    inline --> report["Report results<br/>and assumptions"]
    ship --> report
```

For the planning and proving steps, how PDD Kit chooses a proof tool, and how it connects to your agent, see [How PDD Kit works](docs/getting-started/how-it-works.md).

## Documentation

- [Install PDD Kit](docs/getting-started/installation.md): options, update and uninstall
- [Demos](docs/getting-started/demos.md): prompts and what to expect
- [How PDD Kit works](docs/getting-started/how-it-works.md): planning, proving and proof tools
- [Proof backends](packages/core/docs/proof-backends.md): what each proof tool can check
- [Troubleshooting](docs/getting-started/troubleshooting.md): installer and setup errors
- PDD Kit's own [plans](plans/__plan__.md) and [research](research/__research__.md): PDD Kit is built with PDD Kit

## Contributing

To set up a checkout, run the checks and open a pull request, see [CONTRIBUTING.md](CONTRIBUTING.md). Everyone who takes part agrees to the [Code of Conduct](CODE_OF_CONDUCT.md). [CODEOWNERS](.github/CODEOWNERS) lists the maintainers.

## Support

To report a bug, ask a question or suggest a feature, see [SUPPORT.md](SUPPORT.md). The maintainers try to answer issues, but there is no fixed response time. GitHub Support and GitHub Enterprise Support plans don't cover this project.

To report a vulnerability, see [SECURITY.md](SECURITY.md). Do not report it in an issue or a pull request.

## License

PDD Kit is released under the [MIT License](LICENSE.md). Third-party code and skills keep their own licenses, which [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) lists with the version or commit that PDD Kit uses.

## Acknowledgements

PDD Kit builds on the work of these projects:

- **Proof tools:** [Verus](https://github.com/verus-lang/verus), [LemmaScript](https://github.com/midspiral/lemmascript), [Lean 4](https://github.com/leanprover/lean4), [F\* and Pulse](https://github.com/FStarLang/FStar), [PAL](https://github.com/FStarLang/pal), [pal-csharp](https://github.com/FStarLang/pal-csharp), [KaRaMeL](https://github.com/FStarLang/karamel), [Gobra](https://github.com/viperproject/gobra), the [Z3](https://github.com/Z3Prover/z3) solver, the [TLA+ tools](https://github.com/tlaplus/tlaplus) and [Apalache](https://github.com/apalache-mc/apalache).
- **Spec checking:** [SPOT](https://risemsr.github.io/blog/2026-04-16-spotting-specs/)
