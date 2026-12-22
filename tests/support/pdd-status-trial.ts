import type { ChildProcess } from "node:child_process";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync, statSync, writeFileSync } from "node:fs";
import { constants, loadavg } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { parseArgs } from "node:util";

import { lscPin } from "../../packages/core/src/backends/lemmascript/pins.ts";
import { signalProcessGroup } from "../../packages/core/src/process-group.ts";
import { isReleaseTag } from "../../packages/core/src/release-rules.ts";
import { resolveProgram, spawnProgram, spawnProgramSync, thisNode, type ResolvedProgram } from "../../packages/core/src/program-launch.ts";
import { sessionEnvironment } from "../../packages/core/src/session.ts";
import { eventually } from "../../packages/core/test/support/eventually.ts";
import { benchGroups, benchTable, machine, median, readGroups, temporaryFolder, type BenchGroup, type BenchResult, type Measured, type MutationRun } from "./trial-bench.ts";

const usage = `Builds a small TypeScript project and walks it through every step /pdd-status shows, with the real
pdd-kit tools and a real LemmaScript proof. Each recorded step is one git commit, so
\`git log --stat\` in the project maps each step to the files it wrote.

With --bench it measures verification's fixed costs on that project instead: it builds the project
when <dir> is empty, else reuses it as it is, copies it to a new <dir>.bench-XXXXXX (on the same filesystem), and
runs each command there several times, printing the medians as a Markdown table with the machine,
the filesystems and the load average around each group. <dir> itself is left unchanged, and
that copy is removed at the end.

Usage:
  node tests/support/pdd-status-trial.ts <dir> [--force] [--skip-mutation]
  node tests/support/pdd-status-trial.ts <dir> --bench [--only <groups>] [--runs <n>] [--verification-runs <n>]
      [--json <file>] [--pdd-kit <entry>] [--force] [--skip-mutation]

Arguments:
  <dir>  Where to build the project, such as ~/dev/sandbox/pdd-status-trial.

Options:
  --force                    Delete <dir> first when it already holds files, and build it again.
  --skip-mutation            Skip mutation testing, which runs lake once per mutant (several minutes).
  --bench                    Measure the groups below instead of only building the project.
  --only <groups>            With --bench, only these groups, comma-separated: ${benchGroups.join(", ")}.
  --runs <n>                 With --bench, runs of each hook, progress and plan command. Default: 5.
  --verification-runs <n>    With --bench, runs of each report and trust account. Default: 3.
  --json <file>              With --bench, also write every measurement, as JSON, to <file>.
  --pdd-kit <entry>          The pdd-kit to run: bin/pdd-kit.mjs of a PDD Kit checkout. Default: this
                             checkout's.
  -h, --help                 Prints this help text and exits.

The groups, run on the copy in this order:
  hooks     progress hook gemini and copilot, progress status-line claude and copilot, each with the
            setup the project recorded and with none, and the files each loads
  progress  progress show, progress record of a step with no evidence and of setup.ready, which reads
            its receipt, and the files each loads
  plan      plan check of the plan, and the files it loads
  report    lemmascript report and report --axioms
  trust     the trust account through the command line, which leaves receipts, and through the API
  mutation  spec mutation on the planning snapshot and code mutation on the finished code, once each
            with seed pdd-kit, with each mutant's outcome; left out by --skip-mutation

With --skip-mutation and the default runs it takes about 8 minutes on a quiet 16-core machine;
mutation adds about 3 there, and more on a busy machine, which gives it fewer workers. To compare
two branches, run it on the same <dir> with --pdd-kit naming each checkout's bin/pdd-kit.mjs.`;

function usageError(problem: string): never {
  console.error(`${problem}\n\n${usage}`);
  process.exit(2);
}

const parsed = (() => {
  try {
    return parseArgs({
      args: process.argv.slice(2), allowPositionals: true, strict: true,
      options: {
        force: { type: "boolean" }, "skip-mutation": { type: "boolean" }, bench: { type: "boolean" }, help: { type: "boolean", short: "h" },
        only: { type: "string" }, runs: { type: "string" }, "verification-runs": { type: "string" }, json: { type: "string" }, "pdd-kit": { type: "string" },
      },
    });
  } catch (error) {
    return usageError((error as Error).message);
  }
})();
if (parsed.values.help) {
  console.log(usage);
  process.exit(0);
}
const [target, ...extra] = parsed.positionals;
if (target === undefined) usageError("name the folder to build the project in");
if (extra.length) usageError(`one folder, not ${parsed.positionals.join(" ")}`);
const benchmark = parsed.values.bench === true;
for (const option of ["only", "runs", "verification-runs", "json", "pdd-kit"] as const) {
  if (parsed.values[option] !== undefined && !benchmark) usageError(`--${option} goes with --bench`);
}
const count = (option: "runs" | "verification-runs", fallback: number) => {
  const given = parsed.values[option];
  if (given === undefined) return fallback;
  return /^[1-9]\d*$/.test(given) ? Number(given) : usageError(`--${option} takes a whole number from 1, not ${given}`);
};
const runs = count("runs", 5);
const verificationRuns = count("verification-runs", 3);
const skipMutationGiven = parsed.values["skip-mutation"] === true;
const named = parsed.values.only === undefined ? benchGroups.filter(group => group !== "mutation" || !skipMutationGiven) : readGroups(parsed.values.only);
if ("problem" in named) usageError(named.problem);
if (skipMutationGiven && named.includes("mutation")) usageError("--only mutation and --skip-mutation contradict each other");
const groups: BenchGroup[] = named;
const jsonOut = parsed.values.json === undefined ? undefined : resolve(parsed.values.json);

const pddKitEntry = resolve(parsed.values["pdd-kit"] ?? join(dirname(fileURLToPath(import.meta.url)), "..", "..", "bin", "pdd-kit.mjs"));
if (!existsSync(pddKitEntry)) usageError(`--pdd-kit ${pddKitEntry} doesn't exist: name a checkout's bin/pdd-kit.mjs`);
const key = "refunds/refund_amount";
const unit = ["src/refunds.ts", "src/refunds.test.ts"];

const root = resolve(target);
const scratch = `${root}.scratch`;
const force = parsed.values.force === true;
// The benchmark measures mutation itself, on a copy: building the project for it runs none.
const skipMutation = skipMutationGiven || benchmark;

const agentVariables = /^(ATOMIC_|PI_|CLAUDE|CODEX_|COPILOT_|GEMINI_|OPENCODE|DROID_|FACTORY_|KIRO_|AMP_)/;
const environment: NodeJS.ProcessEnv = {
  ...Object.fromEntries(Object.entries(process.env).filter(([name]) => !agentVariables.test(name))),
  GIT_AUTHOR_NAME: "PDD Status Trial", GIT_AUTHOR_EMAIL: "trial@example.invalid",
  GIT_COMMITTER_NAME: "PDD Status Trial", GIT_COMMITTER_EMAIL: "trial@example.invalid",
};

interface Ran { status: number; out: string }

function stop(problem: string): never {
  console.error(problem);
  process.exit(1);
}

const git: ResolvedProgram = resolveProgram("git") ?? stop("git isn't in any absolute folder of PATH");

function run(program: ResolvedProgram, commandArgs: readonly string[], options: { allowFailure?: boolean; cwd?: string } = {}): Ran {
  const shown = [program === thisNode ? "node" : program === git ? "git" : program, ...commandArgs].join(" ");
  console.log(`  $ ${shown}`);
  const result = spawnProgramSync(program, commandArgs, { cwd: options.cwd ?? root, env: environment, encoding: "utf8", maxBuffer: 1 << 28 });
  const out = `${result.stdout ?? ""}${result.stderr ?? ""}`;
  const status = result.status ?? 1;
  if (status !== 0 && !options.allowFailure) {
    console.error(out);
    throw new Error(`${shown} exited ${status}`);
  }
  return { status, out };
}

const pddKit = (...toolArgs: string[]) => run(thisNode, [pddKitEntry, "tool", ...toolArgs]);
const record = (step: string, ...flags: string[]) => pddKit("progress", "record", key, step, ...flags);
const recordSetup = (step: string) => pddKit("progress", "record", "--setup", "lemmascript", step);
const pinnedLsc = resolve(dirname(fileURLToPath(import.meta.url)), "..", "..", "packages", "core", "bin", "pinned-lsc", "lsc.mjs");
const lscGen = async (file: string) => {
  Object.assign(environment, (await sessionEnvironment({ cwd: root })).env);
  run(thisNode, [pinnedLsc, "gen", "--backend=lean", file]);
};

function write(path: string, text: string) {
  const full = join(root, path);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, text.endsWith("\n") ? text : `${text}\n`);
}

function commit(message: string) {
  run(git, ["add", "-A"]);
  run(git, ["commit", "-q", "--allow-empty", "-m", message]);
}

const head = () => run(git, ["rev-parse", "HEAD"]).out.trim();
const permalink = (commit: string, path: string, from: number, to: number) => `https://github.com/example/pdd-status-trial/blob/${commit}/${path}#L${from}-L${to}`;

function step(title: string) {
  console.log(`\n== ${title}`);
}

const plainSource = `export function refundAmount(paid: number, requested: number): number {
  if (requested < 0) return 0;
  if (requested > paid) return paid;
  return requested;
}
`;

const invariantBound = "A refund never exceeds what was paid and is never negative";
const invariantFull = "A request within the payment is refunded in full";

const contractLines = [
  "//@ requires paid >= 0",
  `// ${invariantBound}`,
  "//@ ensures \\result >= 0 && \\result <= paid",
  "//@ ensures requested > paid ==> \\result === paid",
  "//@ ensures requested < 0 ==> \\result === 0",
  `// ${invariantFull}`,
  "//@ ensures requested >= 0 && requested <= paid ==> \\result === requested",
];
const specifiedSource = `${contractLines.join("\n")}\n${plainSource}`;
const signatureLine = contractLines.length + 1;
const functionEnd = contractLines.length + plainSource.trimEnd().split("\n").length;

const plainTests = `import assert from "node:assert/strict";
import { test } from "node:test";

import { refundAmount } from "./refunds.ts";

test("a partial refund", () => assert.equal(refundAmount(100, 30), 30));
`;

const spotTests = `import assert from "node:assert/strict";
import { test } from "node:test";

// TRUSTED: refundAmount's requires (paid >= 0): every call passes a payment of 100.
import { refundAmount } from "./refunds.ts";

// pdd_spot: A request within the payment is refunded in full.
//@ ensures \\result === 30
export function spotWithin(): number {
  return refundAmount(100, 30);
}
test("spotWithin", () => assert.equal(spotWithin(), 30));

// pdd_spot: A request above the payment refunds the payment.
//@ ensures \\result === 100
export function spotCapped(): number {
  return refundAmount(100, 150);
}
test("spotCapped", () => assert.equal(spotCapped(), 100));

// pdd_spot: A negative request refunds nothing.
//@ ensures \\result === 0
export function spotNegative(): number {
  const requested = -5;
  return refundAmount(100, requested);
}
test("spotNegative", () => assert.equal(spotNegative(), 0));

// pdd_spot: A request of exactly the payment refunds the payment.
//@ ensures \\result === 100
export function spotFull(): number {
  return refundAmount(100, 100);
}
test("spotFull", () => assert.equal(spotFull(), 100));

// pdd_spot: A request of nothing refunds nothing.
//@ ensures \\result === 0
export function spotZero(): number {
  return refundAmount(100, 0);
}
test("spotZero", () => assert.equal(spotZero(), 0));

// pdd_refute: refund_exceeds_payment
//@ skip
//@ ensures \\result === 150
export function refuteOverRefund(): number {
  return refundAmount(100, 150);
}
`;

const lakefile = (roots: readonly string[]) => `import Lake
open Lake DSL
require LemmaScript from ".pdd-kit/vendor/LemmaScript"
package refunds where
  packagesDir := ".pdd-kit/vendor/LemmaScript/.lake/packages"
@[default_target]
lean_lib Src where
  srcDir := "src"
  roots := #[${roots.map(name => `\`«${name}»`).join(", ")}]
`;

const specRoots = ["refunds.types", "refunds.def", "refunds.test.types", "refunds.test.def", "refunds.test.proof"];
const proofRoots = [...specRoots, "refunds.proof"];

const proof = `import «refunds.def»

set_option velvet.semantics.termination "total"

prove_correct refundAmount by
  velvet_vcgen [refundAmount] with finish [Pure.refundAmount]
`;

const spotProof = (name: string, paid: number, requested: number) => `prove_correct ${name} by
  velvet_vcgen [${name}] with (expose_names)
  have h := refundAmount_spec ${paid} (${requested})
  simp only [Pure.${name}]
  simp_all (config := { decide := true })
`;

const testProof = `import «refunds.test.def»

set_option velvet.semantics.termination "total"

${spotProof("spotWithin", 100, 30)}
${spotProof("spotCapped", 100, 150)}
${spotProof("spotNegative", 100, -5)}
${spotProof("spotFull", 100, 100)}
${spotProof("spotZero", 100, 0)}`;

interface Decision { question: string; options: string; answer?: string }

const intentDecision: Decision = {
  question: "What does a request above the payment refund?",
  options: "Refund the payment in full, or refuse the request. The plan assumes the payment is refunded in full, since the checkout page already caps the field.",
  answer: "Refund the payment in full.",
};
const negativeDecision: Decision = {
  question: "What does a negative request refund?",
  options: "Nothing, or an error. The plan assumes nothing, so the function stays total.",
};
const reviewDecision: Decision = {
  question: "Does the written plan match what refunds must do?",
  options: "Matches my intent, or change it.",
  answer: "Matches my intent.",
};

const decisionLine = ({ question, options, answer }: Decision) => `- **${question}** ${options}${answer === undefined ? "" : ` **Answer:** ${answer}`}`;

interface PlanStage { status: "draft" | "ready to prove"; decisions: Decision[]; commit?: string }

function planPage({ status, decisions, commit }: PlanStage): string {
  const description = "Returns how much to refund, never more than was paid and never negative.";
  const summary = `Status: ${status}

# \`refundAmount\` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Status Trial | \`TypeScript\`, \`LemmaScript\` |

# Summary

- **What it does:** ${description}
- **Entrypoints:**
  - \`refundAmount\`: ${description}

[Module](__plan__.md) · [Research](../../research/refunds/refund_amount.md) · [Proof strategy](../../research/refunds/refund_amount.md#proof-strategy) · [Source](../../src/refunds.ts)

**Conditions and security:** The caller supplies both amounts. The function changes nothing else.

## Decisions

${decisions.map(decisionLine).join("\n")}

# Entrypoints
`;
  if (commit === undefined) {
    return `${summary}
## 1. \`refundAmount\`

- **Description:** ${description}

### Formal Spec

Not written yet

### Invariants

Not written yet

# Glossary

Not written yet
`;
  }
  const functionLink = permalink(commit, "src/refunds.ts", signatureLine, functionEnd);
  const contractLink = permalink(commit, "src/refunds.ts", 1, signatureLine);
  const contract = (keep?: string) => `[\`refunds.ts:1-${signatureLine}\`](${contractLink})

\`\`\`typescript
${specifiedSource.split("\n").slice(0, signatureLine).filter(line => keep === undefined || !line.startsWith("// ") || line === `// ${keep}`).join("\n")}
\`\`\``;
  const scenario = (title: string, tags: string, given: string, when: string, then: string) => `<details>
<summary>Scenario: ${title}</summary>

\`\`\`gherkin
${tags}
Scenario: ${title}
  Given ${given}
  When  ${when}
  Then  ${then}
\`\`\`

</details>`;
  const invariant = (sentence: string, diagram: string, caption: string, scenarios: string[]) => `<details>
<summary>${sentence}</summary>

\`\`\`mermaid
${diagram}
\`\`\`

**Caption:** ${caption}

**Formal spec**

${contract(sentence)}

**Tests**

${scenarios.join("\n\n")}

</details>`;
  return `${summary}
## 1. [\`refundAmount\`](${functionLink})

- **Description:** ${description}

### Formal Spec

<details>
<summary>Formal spec</summary>

${contract()}

</details>

### Invariants

${invariant(invariantBound, `flowchart LR
    A["Requested"] --> B{"Within the payment?"}
    B -->|Above| C["The payment"]
    B -->|Negative| D["Nothing"]`, "Whatever is requested, the refund stays between nothing and the payment.", [
    scenario("a request above the payment", "@test @proved @spotCapped", "a payment of 100", "150 is requested", "100 is refunded"),
    scenario("a negative request", "@test @proved @spotNegative", "a payment of 100", "-5 is requested", "nothing is refunded"),
    scenario("refunding more than was paid", "@test @refuted @refuteOverRefund", "a payment of 100", "150 is requested", "refunding 150 is rejected"),
  ])}

${invariant(invariantFull, `flowchart LR
    A["Requested 30"] --> B["Paid 100"]
    B --> C["Refund 30"]`, "A request the payment covers comes back unchanged.", [
    scenario("a request within the payment", "@test @proved @spotWithin", "a payment of 100", "30 is requested", "30 is refunded"),
    scenario("a request of exactly the payment", "@test @proved @spotFull", "a payment of 100", "100 is requested", "100 is refunded"),
    scenario("a request of nothing", "@test @proved @spotZero", "a payment of 100", "0 is requested", "nothing is refunded"),
  ])}

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## Money

**Payment**:
What the customer paid, in whole cents.
_Avoid_: balance

**Request**:
The amount the customer asks to get back.
_Avoid_: claim

## Relationships

- The caller supplies the payment and the request, and pays out the result.

## Flagged ambiguities

- Amounts are whole numbers of cents.

## Trusted Computing Base

**Translation** *(assumed)*:
LemmaScript translates whole-number comparisons faithfully for these inputs. → [refundAmount](${functionLink})

</details>
`;
}

interface ResearchStage { backend?: string; review?: boolean; attack?: string; commit?: string }

function researchPage({ backend, review, attack, commit }: ResearchStage): string {
  const reference = commit === undefined ? "" : ` · [\`refundAmount\` at the reference revision](${permalink(commit, "src/refunds.ts", signatureLine, functionEnd)})`;
  const sections = [`# \`refundAmount\`: evidence and limits

[Module](__research__.md) · [Plan](../../plans/refunds/refund_amount.md) · [Invariants](../../plans/refunds/refund_amount.md#invariants)

[Current implementation](../../src/refunds.ts)${reference}

## Observations

The checkout page caps the refund field at the payment, and \`src/refunds.test.ts\` covers one partial refund.`];
  if (backend !== undefined) {
    sections.push(`## Proof strategy

LemmaScript proves the contract on \`src/refunds.ts\` in place. SPOTs in \`src/refunds.test.ts\` pin exact answers, and one refuted SPOT must not prove.

Backend choice, from \`pdd-kit tool backend src/refunds.ts\`:

\`\`\`text
${backend.trim()}
\`\`\`

**Trust boundary:** The caller supplies both amounts.`);
  }
  if (review === true) {
    sections.push(`## Review

Round 1: both reviewers approved the contracts, ran the check themselves and found no clause the SPOTs leave unpinned.`);
  }
  if (attack !== undefined) {
    sections.push(`## Attacks

Round 1: the attacker ran the prove command, the report and the inputs the proof treats as special (0, a negative request, 2**53) in node. Nothing broke the proof.

\`\`\`text
${attack.trim()}
\`\`\``);
  }
  return `${sections.join("\n\n")}\n`;
}

const indexes = {
  "plans/__plan__.md": `# pdd-status-trial: plans

The trial project decides how much money goes back to a customer.

[Research](../research/__research__.md)

## Modules

- [refunds](refunds/__plan__.md)
`,
  "plans/refunds/__plan__.md": `# refunds: plans

Computes refund amounts.

[Parent](../__plan__.md) · [Research](../../research/refunds/__research__.md)

## Operations

- [\`refundAmount\`](refund_amount.md)
`,
  "research/__research__.md": `# pdd-status-trial: research

The trial project decides how much money goes back to a customer.

[Plans](../plans/__plan__.md)

## Modules

- [refunds](refunds/__research__.md)
`,
  "research/refunds/__research__.md": `# refunds: research

Computes refund amounts.

[Parent](../__research__.md) · [Plans](../../plans/refunds/__plan__.md)

## Operations

- [\`refundAmount\`](refund_amount.md)
`,
};

function workflow() {
  const version = run(git, ["-C", dirname(pddKitEntry), "describe", "--tags", "--abbrev=0", "--match", "[0-9]*.[0-9]*.[0-9]*", "--exclude", "*-*"]).out.trim();
  if (!isReleaseTag(version)) stop("The trial workflow needs a PDD Kit release tag. Fetch the repository's tags first.");
  return `name: verify
on: [push, pull_request]
permissions:
  contents: read
jobs:
  proof:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-node@v4
        with:
          node-version: 24
      - run: node --test src/refunds.test.ts
      - name: Install PDD Kit and the pinned proof tools
        run: |
          curl -fsSL https://raw.githubusercontent.com/githubnext/pdd-kit/${version}/scripts/install.sh -o "$RUNNER_TEMP/install.sh"
          bash "$RUNNER_TEMP/install.sh" --minimal --version ${version}
          "$HOME/.local/bin/pdd-kit" tool lemmascript install
          "$HOME/.local/bin/pdd-kit" tool lemmascript ready
          "$HOME/.local/bin/pdd-kit" tool lemmascript trust-gate --check
      - run: node .github/pdd-kit/trust-gate.mjs lemmascript ${unit.join(" ")}
`;
}

function mutate(kind: "spec" | "code", inputs: readonly string[]): string | undefined {
  if (skipMutation) return undefined;
  const out = join(scratch, `mutation-${kind}.json`);
  pddKit("lemmascript", "mutate", "--kind", kind, "--work", join(scratch, `work-${kind}`), "--out", out, ...inputs.flatMap(input => ["--input", input]), "src/refunds.ts");
  return out;
}

async function main() {
  for (const folder of [root, scratch]) {
    if (!existsSync(folder) || readdirSync(folder).length === 0) continue;
    if (!force) throw new Error(`${folder} already holds files: pass --force to start it again`);
    rmSync(folder, { recursive: true, force: true });
  }
  mkdirSync(root, { recursive: true });
  mkdirSync(scratch, { recursive: true });

  step("The project before planning");
  run(git, ["init", "-q", "-b", "main"]);
  write("package.json", `${JSON.stringify({ name: "pdd-status-trial", version: "0.0.0", private: true, type: "module", scripts: { test: "node --test src/" } }, null, 2)}\n`);
  write("tsconfig.json", `${JSON.stringify({ compilerOptions: { target: "ES2022", module: "NodeNext", strict: true, noEmit: true, allowImportingTsExtensions: true }, include: ["src"] }, null, 2)}\n`);
  write(".gitignore", ".lake/\n.pdd-kit/vendor/\nnode_modules/\nlake-manifest.json\n");
  write("src/refunds.ts", plainSource);
  write("src/refunds.test.ts", plainTests);
  commit("start: the project before planning");

  step("plan.intent: what it should do");
  record("plan.intent");
  write(`plans/${key}.md`, planPage({ status: "draft", decisions: [intentDecision, negativeDecision] }));
  write(`research/${key}.md`, researchPage({}));
  for (const [path, text] of Object.entries(indexes)) write(path, text);
  commit("plan.intent: decisions and observations");

  step("plan.backend: how to check it, and its setup");
  const backend = pddKit("backend", "src/refunds.ts").out;
  record("plan.backend", "--backend", "lemmascript");
  recordSetup("setup.install");
  write("lean-toolchain", lscPin.lean);
  write("lakefile.lean", lakefile([]));
  pddKit("lemmascript", "install");
  recordSetup("setup.connect");
  commit("setup.connect: the Lake package beside package.json");
  pddKit("lemmascript", "ready");
  write(`research/${key}.md`, researchPage({ backend }));
  commit("plan.backend: the backend choice in the research");

  step("plan.spec: contracts and SPOTs");
  record("plan.spec");
  write("src/refunds.ts", specifiedSource);
  write("src/refunds.test.ts", spotTests);
  write("src/refunds.test.proof.lean", testProof);
  write("lakefile.lean", lakefile(specRoots));
  for (const file of unit) await lscGen(file);
  commit("plan.spec: contracts on refundAmount, SPOTs and the generated Lean");

  step("plan.check: the contracts type-check, the SPOTs follow, mutants die");
  record("plan.check");
  pddKit("lemmascript", "report", ...unit);
  const specReport = mutate("spec", ["src/refunds.test.ts", "src/refunds.test.proof.lean"]);
  const verdict = specReport === undefined ? "mutation skipped" : run(thisNode, [pddKitEntry, "tool", "lemmascript", "spec-quality", "--unit", "refunds", "--report", specReport, "--spec", "src/refunds.ts", "--spot", "src/refunds.test.ts", "--scratch", scratch, "--out", join(scratch, "spec-quality.json")], { allowFailure: true }).status === 0 ? "spec-quality PASS" : "spec-quality FAIL";
  commit(`plan.check: the SPOTs follow from the contracts, ${verdict} (reports in the scratch folder)`);

  step("plan.review: reviewers agree with the contracts");
  record("plan.review", "--try", "1");
  write(`research/${key}.md`, researchPage({ backend, review: true }));
  commit("plan.review: round 1 verdicts in the research");

  step("plan.write: the plan for you to read");
  const pinned = head();
  record("plan.write");
  write(`plans/${key}.md`, planPage({ status: "draft", decisions: [intentDecision, negativeDecision], commit: pinned }));
  write(`research/${key}.md`, researchPage({ backend, review: true, commit: pinned }));
  pddKit("plan", "check", `plans/${key}.md`);
  commit("plan.write: the plan with its pinned contracts, invariants and glossary");

  step("plan.intent-review: you check the plan");
  record("plan.intent-review");
  write(`plans/${key}.md`, planPage({ status: "draft", decisions: [intentDecision, negativeDecision, { ...reviewDecision, answer: undefined }], commit: pinned }));
  commit("plan.intent-review: the review question on the plan");

  step("plan.ready: ready to prove");
  write(`plans/${key}.md`, planPage({ status: "ready to prove", decisions: [intentDecision, { ...negativeDecision, answer: "Nothing." }, reviewDecision], commit: pinned }));
  pddKit("plan", "check", `plans/${key}.md`);
  record("plan.ready");
  commit("plan.ready: Status: ready to prove");

  step("approved: you approve the plan");
  record("approved");
  commit("approved: no files change");

  step("prove.implement: the code and its proof");
  record("prove.implement");
  write("src/refunds.proof.lean", proof);
  write("lakefile.lean", lakefile(proofRoots));
  commit("prove.implement: the Lean proofs of refundAmount and its SPOTs");

  step("prove.attack: security testing");
  record("prove.attack", "--try", "1");
  const report = pddKit("lemmascript", "report", ...unit, "--axioms").out;
  mutate("code", ["src/refunds.proof.lean", "src/refunds.test.ts", "src/refunds.test.proof.lean"]);
  write(`research/${key}.md`, researchPage({ backend, review: true, commit: pinned, attack: report.split("\n").filter(line => /^(proven|refuted|NO PROOF|WARNING|UNPROVEN|axioms|trust)/i.test(line)).join("\n") || "report found nothing to flag" }));
  commit("prove.attack: round 1 in the research");

  step("proved: the trust gate passes on the files as they are, and both reviewers pass the round");
  pddKit("lemmascript", "trust", ...unit);
  record("proved");
  commit("proved: the trust gate's receipt is current and round 1 passed");

  step("ship.build: the proof in the build");
  record("ship.build");
  write("package.json", `${JSON.stringify({ name: "pdd-status-trial", version: "0.0.0", private: true, type: "module", scripts: { test: "node --test src/", verify: `pdd-kit tool lemmascript trust ${unit.join(" ")}` } }, null, 2)}\n`);
  commit("ship.build: npm run verify proves the unit");

  step("ship.ci: the proof in CI");
  record("ship.ci");
  pddKit("lemmascript", "trust-gate");
  write(".github/workflows/verify.yml", workflow());
  commit("ship.ci: the trust gate and the workflow");

  step("ship.done: CI checks the proof");
  pddKit("lemmascript", "trust-gate", "--check");
  commit("ship.done: recorded by trust-gate --check");

  console.log("\n== The files each step wrote\n");
  console.log(run(git, ["log", "--reverse", "--format=%n%s", "--name-status"]).out.trim().replace(/^ {2}\$.*\n/gm, ""));
  console.log(`\nProject: ${root}\nScratch (mutation reports): ${scratch}\nOpen the panel: cd ${root} && pdd-kit tool progress watch`);
}

const here = dirname(fileURLToPath(import.meta.url));
const loadCounter = pathToFileURL(join(here, "load-count.mjs")).href;
const trustApi = join(here, "trust-api.ts");
const seed = "pdd-kit";

/** The command the benchmark is running, which a signal that stops the benchmark stops too. */
let running: ChildProcess | undefined;
/** Whether a signal is stopping the benchmark, which then starts no more commands. */
let stopping = false;

/** Sends `signal` to `child`'s process group, which it leads, or to `child` alone where it has none. */
function signalGroup(child: ChildProcess, signal: NodeJS.Signals) {
  try {
    if (process.platform !== "win32" && child.pid !== undefined) return signalProcessGroup(child.pid, signal);
  } catch {
    // The group has no process left but its leader's.
  }
  child.kill(signal);
}

/** Once no process is left in the process group `child` led: what it started in the group may outlive it. */
async function untilGroupEnds(child: ChildProcess) {
  if (process.platform === "win32" || child.pid === undefined) return;
  const alive = (group: number) => {
    try {
      signalProcessGroup(group, 0);
      return true;
    } catch {
      return false;
    }
  };
  const group = child.pid;
  await eventually(() => !alive(group), { signal: new AbortController().signal });
}

/** Runs `program` and times it, wall time from its start until it has ended and its output is read. */
function timed(program: ResolvedProgram, commandArgs: readonly string[], cwd: string, env: NodeJS.ProcessEnv, input = ""): Promise<Ran & { seconds: number }> {
  // Stopping: the signal's handler exits once the command that was running has ended.
  if (stopping) return new Promise(() => undefined);
  const started = performance.now();
  // Each command runs in a process group of its own, which a stop signals whole (not on Windows, which has none).
  const child = spawnProgram(program, commandArgs, { cwd, env, stdio: ["pipe", "pipe", "pipe"], detached: process.platform !== "win32" });
  running = child;
  const out: string[] = [];
  child.stdout.on("data", (chunk: Buffer) => out.push(chunk.toString()));
  child.stderr.on("data", (chunk: Buffer) => out.push(chunk.toString()));
  // A command that never reads its input may end before it is written.
  child.stdin.on("error", () => undefined);
  child.stdin.end(input);
  return new Promise(done => {
    const ended = (status: number, more = "") => {
      running = undefined;
      done({ seconds: (performance.now() - started) / 1000, status, out: `${out.join("")}${more}` });
    };
    child.once("error", error => ended(1, error.message));
    child.once("close", code => ended(code ?? 1));
  });
}

const quiet = (program: ResolvedProgram, commandArgs: readonly string[], cwd: string) => {
  const result = spawnProgramSync(program, commandArgs, { cwd, env: environment, encoding: "utf8" });
  return result.status === 0 ? result.stdout.trim() : undefined;
};

const tail = (out: string) => out.trim().split("\n").slice(-5).map(line => `    ${line}`).join("\n");

/** The core package of the PDD Kit checkout `entry` starts: `packages/core`, whether `entry` is the root's bin/pdd-kit.mjs or the package's own. */
const coreOf = (entry: string) => existsSync(join(dirname(entry), "..", "src", "backends")) ? resolve(dirname(entry), "..") : resolve(dirname(entry), "..", "packages", "core");

async function bench() {
  if (!existsSync(join(root, ".pdd-kit", "state", "progress.json")) || !existsSync(join(root, "src", "refunds.proof.lean"))) {
    stop(`${root} isn't a finished pdd-status-trial project: give an empty folder to build one there, or --force to build it again.`);
  }
  const source = realpathSync(root);
  const folder = mkdtempSync(`${source}.bench-`);
  const removeCopy = () => rmSync(folder, { recursive: true, force: true });
  process.once("exit", removeCopy);
  // A stop by a signal ends the process without its exit event. The benchmark starts no more commands, passes the
  // signal to the process group of the one running, which holds every process it started but those it put in groups
  // of their own (as pdd-kit does its tools, which it waits for), and only once the command has ended and its group
  // is empty does it remove the copy. A second signal while it waits changes nothing.
  for (const signal of ["SIGINT", "SIGTERM", "SIGHUP"] as const) {
    process.on(signal, () => {
      if (stopping) return;
      stopping = true;
      const exit = () => {
        removeCopy();
        process.exit(128 + constants.signals[signal]);
      };
      const child = running;
      if (child === undefined || child.exitCode !== null || child.signalCode !== null) return exit();
      child.once("close", () => void untilGroupEnds(child).then(exit));
      signalGroup(child, signal);
    });
  }
  // A sibling of a mount point is on the filesystem above it: a copy there would measure another filesystem.
  if (statSync(folder).dev !== statSync(source).dev) {
    stop(`${root} is a filesystem of its own, so a copy beside it, in ${dirname(folder)}, would measure another one: benchmark a project in a folder of that filesystem instead.`);
  }
  const project = join(folder, "project");
  const work = join(folder, "scratch");
  const agentHome = join(folder, "home");
  step(`Benchmark: a copy of ${root} in ${project}`);
  cpSync(source, project, { recursive: true, preserveTimestamps: true, verbatimSymlinks: true });
  mkdirSync(work);
  mkdirSync(agentHome);
  const started = performance.now();
  // The tools the project's Lake package uses, as `lemmascript install` wrote them, and the temporary folder its
  // commands get.
  const overrides = (() => {
    try {
      return JSON.parse(readFileSync(join(project, ".lake", "package-overrides.json"), "utf8")) as { packages?: { name?: string; dir?: string }[] };
    } catch {
      return {};
    }
  })();
  const tools = overrides.packages?.find(entry => entry.name === "LemmaScript")?.dir;
  const context = machine({ project, tools, temporary: temporaryFolder(environment, process.platform) });
  const checkout = dirname(pddKitEntry);
  const commit = quiet(git, ["-C", checkout, "rev-parse", "--short", "HEAD"], checkout);
  const changed = quiet(git, ["-C", checkout, "status", "--porcelain", "--untracked-files=no"], checkout);
  const pddKitVersion = commit === undefined ? "unknown" : `${commit}${changed ? " with uncommitted changes" : ""}`;

  // No update lookup, so no command waits on the network; an agent's commands get a home of their own, with no status
  // line command of the agent's own for setup to have kept.
  const env = { ...environment, PDD_KIT_NO_UPDATE_CHECK: "1" };
  const agentEnv = { ...env, HOME: agentHome, USERPROFILE: agentHome };
  const measured: Measured[] = [];
  const loadAverage: BenchResult["loadAverage"] = [];
  const inGroup = async (group: BenchGroup, title: string, work: () => Promise<void>) => {
    if (!groups.includes(group)) return;
    step(title);
    const before = loadavg();
    await work();
    loadAverage.push({ group, before, after: loadavg() });
  };
  const measure = async (name: string, group: BenchGroup, words: readonly string[], options: { env: NodeJS.ProcessEnv; input?: string; agentOrProgress?: boolean }) => {
    const commandArgs = [pddKitEntry, "tool", ...words];
    // A hook or progress command runs once unmeasured first, and its files are counted on one more run; a report or a
    // trust account takes long enough that its first run is as warm as the rest.
    if (options.agentOrProgress) await timed(thisNode, commandArgs, project, options.env, options.input);
    const seconds: number[] = [];
    const exitCodes: number[] = [];
    for (let index = 0; index < (options.agentOrProgress ? runs : verificationRuns); index++) {
      const ran = await timed(thisNode, commandArgs, project, options.env, options.input);
      seconds.push(ran.seconds);
      exitCodes.push(ran.status);
      if (ran.status !== 0 && exitCodes.filter(code => code !== 0).length === 1) console.log(tail(ran.out));
    }
    let files: Measured["files"];
    if (options.agentOrProgress) {
      const out = join(work, "load-count.json");
      rmSync(out, { force: true });
      await timed(thisNode, ["--import", loadCounter, ...commandArgs], project, { ...options.env, PDD_KIT_LOAD_COUNT: out }, options.input);
      if (existsSync(out)) {
        const counted = JSON.parse(readFileSync(out, "utf8")) as { files: number; typescript: number };
        files = { files: counted.files, typescript: counted.typescript };
      }
    }
    const entry: Measured = { name, group, command: `pdd-kit tool ${words.join(" ")}`, seconds, exitCodes, median: median(seconds), min: Math.min(...seconds), max: Math.max(...seconds), ...files === undefined ? {} : { files } };
    measured.push(entry);
    console.log(`  ${name}: median ${entry.median.toFixed(2)} s of ${seconds.map(value => value.toFixed(2)).join(", ")}${files === undefined ? "" : `, ${files.files} files loaded`}${exitCodes.some(code => code !== 0) ? `, exit codes ${exitCodes.join(" ")}` : ""}`);
  };

  const progressPath = join(project, ".pdd-kit", "state", "progress.json");
  const recorded = readFileSync(progressPath, "utf8");
  const session = "pdd-kit-bench";
  const agentCalls: [string, string[], unknown][] = [
    ["progress hook gemini", ["progress", "hook", "gemini"], { session_id: session, cwd: project, hook_event_name: "AfterTool" }],
    ["progress hook copilot", ["progress", "hook", "copilot"], { sessionId: session, cwd: project, toolName: "bash" }],
    ["progress status-line claude", ["progress", "status-line", "claude"], { session_id: session, cwd: project, workspace: { current_dir: project, project_dir: project } }],
    ["progress status-line copilot", ["progress", "status-line", "copilot"], { session_id: session, cwd: project, workspace: { current_dir: project } }],
  ];
  await inGroup("hooks", "Agents' hooks and status lines, with and without the setup the project recorded", async () => {
    for (const [name, words, payload] of agentCalls) await measure(`${name}, setup recorded`, "hooks", words, { env: agentEnv, input: JSON.stringify(payload), agentOrProgress: true });
    writeFileSync(progressPath, `${JSON.stringify({ ...JSON.parse(recorded), setup: [] })}\n`);
    for (const [name, words, payload] of agentCalls) await measure(`${name}, no setup recorded`, "hooks", words, { env: agentEnv, input: JSON.stringify(payload), agentOrProgress: true });
    writeFileSync(progressPath, recorded);
  });
  await inGroup("progress", "progress show and record", async () => {
    await measure("progress show", "progress", ["progress", "show"], { env, agentOrProgress: true });
    await measure("progress record ship.ci (no evidence)", "progress", ["progress", "record", key, "ship.ci"], { env, agentOrProgress: true });
    await measure("progress record --setup setup.ready (reads its receipt)", "progress", ["progress", "record", "--setup", "lemmascript", "setup.ready"], { env, agentOrProgress: true });
    writeFileSync(progressPath, recorded);
  });
  await inGroup("plan", "plan check", () => measure("plan check", "plan", ["plan", "check", `plans/${key}.md`], { env, agentOrProgress: true }));
  await inGroup("report", "lemmascript report and report --axioms", async () => {
    await measure("lemmascript report", "report", ["lemmascript", "report", ...unit], { env });
    await measure("lemmascript report --axioms", "report", ["lemmascript", "report", ...unit, "--axioms"], { env });
  });
  await inGroup("trust", "The trust account, through the command line and through the API", async () => {
    await measure("lemmascript trust, command line with receipts", "trust", ["lemmascript", "trust", ...unit], { env });
    const apiSeconds: number[] = [];
    const apiExits: number[] = [];
    for (let index = 0; index < verificationRuns; index++) {
      const out = join(work, "trust-api.json");
      rmSync(out, { force: true });
      const ran = await timed(thisNode, [trustApi, coreOf(pddKitEntry), out, ...unit], project, env);
      const result = existsSync(out) ? JSON.parse(readFileSync(out, "utf8")) as { ms: number; exitCode: number } : undefined;
      if (result === undefined) console.log(tail(ran.out));
      apiSeconds.push(result === undefined ? Number.NaN : result.ms / 1000);
      apiExits.push(result?.exitCode ?? ran.status);
    }
    measured.push({ name: "lemmascript trust, API (no start, no receipts)", group: "trust", command: `node tests/support/trust-api.ts ${unit.join(" ")}`, seconds: apiSeconds, exitCodes: apiExits, median: median(apiSeconds), min: Math.min(...apiSeconds), max: Math.max(...apiSeconds) });
    console.log(`  lemmascript trust, API: median ${median(apiSeconds).toFixed(2)} s of ${apiSeconds.map(value => value.toFixed(2)).join(", ")}${apiExits.some(code => code !== 0) ? `, exit codes ${apiExits.join(" ")}` : ""}`);
  });

  const mutation: MutationRun[] = [];
  await inGroup("mutation", "Mutation: spec on the planning snapshot, code on the finished code", async () => {
    // Spec mutation runs before the proof exists, as the workflow runs it: on the commit plan.check recorded.
    const planning = join(folder, "planning");
    cpSync(project, planning, { recursive: true, preserveTimestamps: true, verbatimSymlinks: true });
    const planCheck = run(git, ["log", "--format=%H %s"], { cwd: planning }).out.split("\n").find(line => / plan\.check: /.test(line))?.split(" ")[0];
    if (planCheck === undefined) stop("the project's history has no plan.check commit to run spec mutation on");
    run(git, ["checkout", "-q", "--detach", planCheck], { cwd: planning });
    const mutate = async (kind: MutationRun["kind"], cwd: string, snapshot: string, inputs: readonly string[]) => {
      const out = join(work, `mutation-${kind}.json`);
      const ran = await timed(thisNode, [pddKitEntry, "tool", "lemmascript", "mutate", "--kind", kind, "--seed", seed, "--work", join(work, `work-${kind}`), "--out", out, ...inputs.flatMap(input => ["--input", input]), "src/refunds.ts"], cwd, env);
      if (ran.status !== 0) console.log(tail(ran.out));
      const report = existsSync(out) ? JSON.parse(readFileSync(out, "utf8")) as { jobs?: number; generated?: number; killed?: number; timed_out?: number; unviable?: number; mutants?: { id: string; outcome: string }[] } : undefined;
      const mutants = (report?.mutants ?? []).map(({ id, outcome }) => ({ id, outcome }));
      mutation.push({
        kind, snapshot, seconds: ran.seconds, exitCode: ran.status, seed, mutants,
        ...report === undefined ? {} : { jobs: report.jobs, generated: report.generated, killed: report.killed, timedOut: report.timed_out, unviable: report.unviable, survived: mutants.filter(mutant => mutant.outcome === "survived").length },
      });
      console.log(`  mutation ${kind}: ${ran.seconds.toFixed(1)} s, ${report?.generated ?? 0} mutants, exit ${ran.status}`);
    };
    await mutate("spec", planning, `plan.check (${planCheck.slice(0, 7)})`, ["src/refunds.test.ts", "src/refunds.test.proof.lean"]);
    await mutate("code", project, "finished code", ["src/refunds.proof.lean", "src/refunds.test.ts", "src/refunds.test.proof.lean"]);
  });

  const result: BenchResult = {
    date: new Date().toISOString(), project: root, pddKit: { entry: pddKitEntry, version: pddKitVersion }, runs, verificationRuns, groups,
    machine: context, loadAverage, totalSeconds: (performance.now() - started) / 1000, commands: measured, mutation,
  };
  if (jsonOut !== undefined) {
    mkdirSync(dirname(jsonOut), { recursive: true });
    writeFileSync(jsonOut, `${JSON.stringify(result, null, 2)}\n`);
  }
  console.log(`\n${benchTable(result)}${jsonOut === undefined ? "" : `\nEvery measurement: ${jsonOut}\n`}`);
}

try {
  if (!benchmark || force || !existsSync(root) || readdirSync(root).length === 0) await main();
  if (benchmark) await bench();
} catch (error) {
  console.error(`\npdd-status-trial stopped: ${(error as Error).message}`);
  process.exit(1);
}
