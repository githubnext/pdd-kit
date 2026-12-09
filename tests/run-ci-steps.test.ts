import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { acceptedFolder, acceptedName, added, environmentLines, runSteps } from "../.github/scripts/run-ci-steps.ts";

test("GITHUB_ENV's lines set variables, a NAME<<END block spanning lines, blank ones included", () => {
  assert.deepEqual(environmentLines(["ONE=1", "", "TWO=a=b", "TEXT<<END", "first", "", "second", "END", "THREE="]), new Map([
    ["ONE", "1"],
    ["TWO", "a=b"],
    ["TEXT", "first\n\nsecond"],
    ["THREE", ""],
  ]));
  assert.throws(() => environmentLines(["TEXT<<END", "never ends"]), /never ends with END/);
});

test("a step's added lines are read from the file's size in bytes before it, after text with characters of several bytes", () => {
  const dir = mkdtempSync(join(tmpdir(), "run-ci-steps-"));
  try {
    const file = join(dir, "env");
    writeFileSync(file, "NAME=café ☕\n");
    const before = Buffer.byteLength("NAME=café ☕\n");
    writeFileSync(file, "NAME=café ☕\nTEXT<<END\nα\n\nβ\nEND\n");
    assert.deepEqual(added(file, before), ["TEXT<<END", "α", "", "β", "END"]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("each step sees the PATH entries and variables the steps before it wrote, as separate steps of a job do", () => {
  const dir = mkdtempSync(join(tmpdir(), "run-ci-steps-"));
  try {
    const seen = join(dir, "seen");
    const status = runSteps([
      { name: "writes", line: `printf '%s\\n' /opt/one >> "$GITHUB_PATH"; printf 'GREETING=hello\\n' >> "$GITHUB_ENV"` },
      { name: "reads", line: `printf '%s %s\\n' "\${PATH%%:*}" "$GREETING" > '${seen}'` },
    ], { PATH: process.env.PATH });
    assert.equal(status, 0);
    assert.equal(readFileSync(seen, "utf8"), "/opt/one hello\n");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("the first step that fails stops the run with its exit status, and no later step runs", () => {
  const dir = mkdtempSync(join(tmpdir(), "run-ci-steps-"));
  try {
    const later = join(dir, "later");
    writeFileSync(later, "");
    const status = runSteps([
      { name: "fails", line: "exit 3" },
      { name: "never", line: `printf ran > '${later}'` },
    ], { PATH: process.env.PATH });
    assert.equal(status, 3);
    assert.equal(readFileSync(later, "utf8"), "");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("only what GitHub Actions takes is taken: plain names but NODE_OPTIONS and the runner's own, and absolute folders", () => {
  for (const name of ["ELAN_HOME", "_private", "lean2"]) assert.equal(acceptedName(name), true, name);
  for (const name of ["NODE_OPTIONS", "node_options", "GITHUB_PATH", "RUNNER_TEMP", "ACTIONS_RUNTIME_TOKEN", "1ST", "A-B", ""]) assert.equal(acceptedName(name), false, name);
  for (const folder of ["/home/runner/.elan/bin", "C:\\Users\\runner\\.cargo\\bin", "D:/tools", "\\\\server\\share"]) assert.equal(acceptedFolder(folder), true, folder);
  for (const folder of ["bin", "./bin", "~/bin", ""]) assert.equal(acceptedFolder(folder), false, folder);
});

test("a step that sets a variable GitHub Actions refuses, or adds a relative folder to PATH, stops the run", () => {
  assert.equal(runSteps([{ name: "node options", line: `printf 'NODE_OPTIONS=--require ./x.js\\n' >> "$GITHUB_ENV"` }], { PATH: process.env.PATH }), 1);
  assert.equal(runSteps([{ name: "relative", line: `printf 'bin\\n' >> "$GITHUB_PATH"` }], { PATH: process.env.PATH }), 1);
});

test("what the steps wrote and GitHub Actions takes reaches the job's own files once, values as blocks, and nothing else does", () => {
  const dir = mkdtempSync(join(tmpdir(), "run-ci-steps-"));
  try {
    const forward = { path: join(dir, "github-path"), env: join(dir, "github-env") };
    writeFileSync(forward.path, "");
    writeFileSync(forward.env, "");
    const status = runSteps([
      { name: "one", line: `printf '%s\\n' /opt/one >> "$GITHUB_PATH"; printf 'GREETING=hello\\n' >> "$GITHUB_ENV"` },
      { name: "two", line: `printf '%s\\n' /opt/two >> "$GITHUB_PATH"` },
    ], { PATH: process.env.PATH, GITHUB_PATH: forward.path, GITHUB_ENV: forward.env }, forward);
    assert.equal(status, 0);
    assert.equal(readFileSync(forward.path, "utf8"), "/opt/one\n/opt/two\n");
    assert.deepEqual(environmentLines(readFileSync(forward.env, "utf8").split("\n").filter((line, index, lines) => index < lines.length - 1)), new Map([["GREETING", "hello"]]));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
