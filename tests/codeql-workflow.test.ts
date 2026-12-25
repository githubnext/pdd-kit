import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { test } from "node:test";

import { load } from "js-yaml";

import { temporary } from "../packages/core/test/support/hermetic.ts";

type Workflow = { jobs: { analyze: { strategy: { matrix: { include: { language: string; sources: string }[] } }; steps: { id?: string; run?: string; if?: string; uses?: string }[] } } };

const workflow = load(readFileSync(join(import.meta.dirname, "..", ".github", "workflows", "codeql.yml"), "utf8")) as Workflow;
const languages = workflow.jobs.analyze.strategy.matrix.include;
const step = workflow.jobs.analyze.steps.find(entry => entry.id === "sources")!;

/** Whether the workflow's check step, run as GitHub runs it in `cwd`, would analyze each language; or how it failed. */
function analyzed(cwd: string): Record<string, boolean> | string {
  const out: Record<string, boolean> = {};
  for (const language of languages) {
    const output = join(temporary("pdd-kit-codeql-output-"), "output");
    writeFileSync(output, "");
    const ran = spawnSync("bash", ["--noprofile", "--norc", "-e", "-o", "pipefail", "-c", step.run!], {
      cwd,
      encoding: "utf8",
      env: { PATH: process.env.PATH ?? "", HOME: cwd, GITHUB_OUTPUT: output, LANGUAGE: language.language, PATTERNS: language.sources },
    });
    if (ran.status !== 0) return `${language.language}: ${ran.stdout}${ran.stderr}`;
    out[language.language] = /^found=true$/m.test(readFileSync(output, "utf8"));
  }
  return out;
}

const skip = process.platform === "win32" ? "the workflow runs on Linux" : false;

test("every run analyzes each language with files, whatever a pull request changes, since main's ruleset wants a result for each; a language with none never analyzes", { skip }, () => {
  const repo = temporary("pdd-kit-codeql-");
  const git = (...args: string[]) => execFileSync("git", args, { cwd: repo, encoding: "utf8" });
  const write = (path: string) => { mkdirSync(join(repo, dirname(path)), { recursive: true }); writeFileSync(join(repo, path), "a\n"); };
  git("init", "-q", "-b", "main");
  for (const path of [".github/workflows/test.yml", "apps/a/A.cs", "packages/core/src/a.ts", "packages/natives/src/lib.rs"]) write(path);
  git("add", "-A");
  assert.deepEqual(analyzed(repo), { actions: true, csharp: true, "javascript-typescript": true, rust: true });
  git("rm", "-q", "-r", "--cached", "packages/natives");
  assert.deepEqual(analyzed(repo), { actions: true, csharp: true, "javascript-typescript": true, rust: false });
});

test("each language's analysis depends on that step alone, never on the event", () => {
  const { steps } = workflow.jobs.analyze;
  assert.equal(step.if, undefined);
  for (const name of ["init", "analyze"]) assert.equal(steps.find(entry => entry.uses?.startsWith(`github/codeql-action/${name}@`))?.if, "steps.sources.outputs.found == 'true'", name);
});

test("a folder git can't list fails the job", { skip }, () => {
  assert.match(analyzed(temporary("pdd-kit-codeql-no-git-")) as string, /git couldn't list the actions files/);
});
