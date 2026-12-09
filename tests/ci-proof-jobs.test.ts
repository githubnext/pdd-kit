import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { load } from "js-yaml";

import { shellLine } from "../packages/core/src/backends/knowledge.ts";
import { registry } from "../packages/core/src/backends/registry.ts";

/**
 * The proof jobs in .github/workflows/test.yml run PDD Kit's proofs of itself with the CI steps that
 * `pdd-kit tool <backend> knowledge` prints for a project, copied as they are. A change to those steps changes the jobs in
 * the same pull request. Only the differences listed here are allowed, each with its reason.
 */
const jobs: Record<string, { backend: string; added: Record<string, string>; replaced?: Record<string, string> }> = {
  "proofs-lemmascript": {
    backend: "lemmascript",
    added: { "lake exe cache get": "Mathlib's prebuilt files for the pinned commit: a speed-up, not a check" },
  },
  "proofs-verus": {
    backend: "verus",
    added: {
      "node .github/pdd-kit/trust-gate.mjs verus --crate packages/natives/kernel": "the replaced step's own command for the one crate PDD Kit ships proved",
      "cargo +1.100.0 test --locked -p pdd-kit-natives-kernel": "the kernel's tests with the Rust that Verus checked it with",
    },
    replaced: {
      "For every crate with [package.metadata.verus], verify it and run the committed .github/pdd-kit/trust-gate.mjs verus with Node.js, which passes only when the crate's whole trust account holds":
        "PDD Kit's own test fixtures hold Verus code that must fail, which the step for every crate would refuse",
    },
  },
  "proofs-tla": {
    backend: "tla",
    added: { 'echo "$JAVA_HOME_21_X64/bin" >> "$GITHUB_PATH"': "the runner's Java 21 for TLC, which the backend's steps don't install" },
  },
};

type Step = { run?: string };
type Workflow = { jobs: Record<string, { steps: Step[] }> };

test("each proof job in test.yml runs its backend's own CI steps, as knowledge prints them, apart from the differences listed with their reasons", async () => {
  const workflow = load(await readFile(join(import.meta.dirname, "..", ".github", "workflows", "test.yml"), "utf8")) as Workflow;
  for (const [name, job] of Object.entries(jobs)) {
    const backend = registry.find(entry => entry.id === job.backend);
    assert.ok(backend, `no backend ${job.backend}`);
    assert.ok(workflow.jobs[name], `test.yml has no job ${name}`);
    const runs = workflow.jobs[name].steps.flatMap(step => step.run === undefined ? [] : [step.run.replace(/\n$/, "")]);
    for (const added of Object.keys(job.added)) assert.ok(runs.includes(added), `${name} no longer runs \`${added}\`: take it out of the differences this test allows`);
    const steps = [...backend.ci.install, ...backend.ci.steps];
    for (const replaced of Object.keys(job.replaced ?? {})) assert.ok(steps.some(step => step.name === replaced), `${job.backend}'s CI has no step "${replaced}" any more: take it out of the differences this test allows`);
    assert.deepEqual(
      runs.filter(run => !(run in job.added)),
      steps.filter(step => !(step.name in (job.replaced ?? {}))).map(step => shellLine(step.run)),
      `${name} in .github/workflows/test.yml differs from the CI steps \`node bin/pdd-kit.mjs tool ${job.backend} knowledge\` prints: copy each changed step's command into its step's run`,
    );
  }
});
