import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { delimiter, join } from "node:path";
import { test } from "node:test";

import { load } from "js-yaml";

import { temporary } from "../packages/core/test/support/hermetic.ts";

type Job = { permissions: Record<string, string>; steps: { name?: string; run?: string; if?: string }[] };
const release = load(readFileSync(join(import.meta.dirname, "..", ".github", "workflows", "release.yml"), "utf8")) as { jobs: Record<string, Job & { needs?: string | string[] }> };
const { version } = release.jobs;
const step = version!.steps.find(entry => entry.name === "Refuse a tag on a commit that CI hasn't passed on main")!;
const skip = process.platform === "win32" ? "the workflow runs on Linux" : false;

/** How the step ends in a checkout, with a stand-in for gh that gives each workflow's number of passing runs, or fails. */
function gate(passed: Record<string, number>) {
  const cwd = temporary("pdd-kit-release-commit-");
  execFileSync("git", ["init", "-q"], { cwd });
  execFileSync("git", ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false", "commit", "-q", "--allow-empty", "-m", "one"], { cwd });
  const commit = execFileSync("git", ["rev-parse", "HEAD"], { cwd, encoding: "utf8" }).trim();
  const answers = Object.entries(passed).map(([workflow, count]) => `*"/workflows/${workflow}/runs?head_sha=${commit}&branch=main&status=success"*) echo ${count} ;;`);
  writeFileSync(join(cwd, "gh"), `#!/bin/sh\ncase "$*" in ${answers.join(" ")} *) echo "HTTP 403" >&2; exit 1 ;; esac\n`, { mode: 0o755 });
  const ran = spawnSync("bash", ["--noprofile", "--norc", "-e", "-o", "pipefail", "-c", step.run!], { cwd, encoding: "utf8", env: { ...process.env, PATH: `${cwd}${delimiter}${process.env.PATH}`, GITHUB_REPOSITORY: "githubnext/pdd-kit" } });
  return { status: ran.status, out: `${ran.stdout}${ran.stderr}`, commit };
}

test("a tag releases a commit that both workflows passed on main", { skip }, () => {
  const { status, out } = gate({ "test.yml": 1, "codeql.yml": 2 });
  assert.equal(status, 0, out);
});

test("a tag on a commit without a passing run of either workflow, or whose runs can't be read, releases nothing", { skip }, () => {
  for (const [workflow, passed] of [["test.yml", { "test.yml": 0, "codeql.yml": 1 }], ["codeql.yml", { "test.yml": 1, "codeql.yml": 0 }]] as const) {
    const { status, out, commit } = gate(passed);
    assert.equal(status, 1, workflow);
    assert.ok(out.includes(`${workflow} has no passing run for ${commit} on main`), out);
  }
  assert.notEqual(gate({}).status, 0, "GitHub's answer is needed");
});

test("the check runs for a pushed tag, in the job every build waits for", () => {
  assert.equal(step.if, "github.event_name == 'push'");
  assert.equal(version!.permissions.actions, "read");
  assert.deepEqual([release.jobs.build!.needs].flat(), ["version"]);
});
