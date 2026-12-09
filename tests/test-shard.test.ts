import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { byName, part, topLevelNames } from "../.github/scripts/test-shard.ts";

const script = join(import.meta.dirname, "..", ".github", "scripts", "test-shard.ts");

/** This process's environment without the variable that makes a node --test started inside a test report to it. */
const { NODE_TEST_CONTEXT: _context, ...outside } = process.env;

test("runners split a list by position, and together cover it once", () => {
  const items = ["a", "b", "c", "d", "e"];
  assert.deepEqual(part(items, 1, 2), ["a", "c", "e"]);
  assert.deepEqual(part(items, 2, 2), ["b", "d"]);
  assert.deepEqual([1, 2, 3].flatMap(shard => part(items, shard, 3)).sort(), items);
});

test("a file's top-level test and suite names are read from their string literals, quotes and escapes included", () => {
  const text = [
    `test("installs (it \\"works\\") [x]", () => {});`,
    `test('can\\'t "move" aside', async () => {});`,
    `describe("a suite", () => {`,
    `  test("a nested test", () => {});`,
    `});`,
    "test(`a ${name} from a template`, () => {});",
    `test.skip("skipped one", () => {});`,
    `test("a tab\\there, caf\\u00e9 and a \\\\ backslash", () => {});`,
    `test("an octal \\1 escape", () => {});`,
  ].join("\n");
  assert.deepEqual(topLevelNames(text), [`installs (it "works") [x]`, `can't "move" aside`, "a suite", "skipped one", "a tab\there, café and a \\ backslash"]);
});

test("the last runner runs every test the others weren't given, so one with a name that isn't a literal still runs", () => {
  const files = new Map([["a.test.ts", ["one", "two", "three"]], ["b.test.ts", ["four"]]]);
  assert.deepEqual(byName(files, 1, 3), ["--test-name-pattern=^(?:one|four)$", "a.test.ts", "b.test.ts"]);
  assert.deepEqual(byName(files, 2, 3), ["--test-name-pattern=^(?:two)$", "a.test.ts"]);
  assert.deepEqual(byName(files, 3, 3), ["--test-skip-pattern=^(?:one|two|four)$", "a.test.ts", "b.test.ts"]);
  assert.deepEqual(byName(files, 1, 1), ["a.test.ts", "b.test.ts"]);
});

test("run by name over three runners, every top-level test of a file runs exactly once, a template-named one included", () => {
  const dir = mkdtempSync(join(tmpdir(), "test-shard-"));
  try {
    const marks = join(dir, "marks");
    const file = join(dir, "fixture.test.mjs");
    writeFileSync(marks, "");
    writeFileSync(file, [
      `import { appendFileSync } from "node:fs";`,
      `import { describe, test } from "node:test";`,
      `const mark = name => appendFileSync(process.env.MARKS, name + "\\n");`,
      `const which = "dynamic";`,
      `test("one (a) [b]", () => mark("one"));`,
      `test('two', async t => { mark("two"); await t.test("two child", () => mark("two child")); });`,
      `describe("three", () => { test("three inner", () => mark("three inner")); });`,
      "test(`four ${which}`, () => mark(\"four\"));",
      `test("five", () => mark("five"));`,
    ].join("\n"));
    for (const shard of [1, 2, 3]) {
      const run = spawnSync(process.execPath, [script, "--by-name", `${shard}/3`, file], { encoding: "utf8", env: { ...outside, MARKS: marks } });
      assert.equal(run.status, 0, run.stdout + run.stderr);
    }
    assert.deepEqual(readFileSync(marks, "utf8").split("\n").filter(Boolean).sort(), ["five", "four", "one", "three inner", "two", "two child"]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a name two files share goes to one runner with both files, so neither file's test runs twice", () => {
  const files = new Map([["a.test.ts", ["shared", "one"]], ["b.test.ts", ["shared", "two"]]]);
  assert.deepEqual(byName(files, 1, 3), ["--test-name-pattern=^(?:shared)$", "a.test.ts", "b.test.ts"]);
  assert.deepEqual(byName(files, 2, 3), ["--test-name-pattern=^(?:one)$", "a.test.ts"]);
  assert.deepEqual(byName(files, 3, 3), ["--test-skip-pattern=^(?:shared|one)$", "a.test.ts", "b.test.ts"]);
});

test("run by file, a runner whose part is empty passes without running anything", () => {
  const run = spawnSync(process.execPath, [script, "--by-file", "3/3"], { encoding: "utf8", env: { ...outside, TESTS: JSON.stringify(["only.test.ts"]) } });
  assert.equal(run.status, 0, run.stderr);
  assert.match(run.stdout, /Runner 3 of 3 has no tests in its part\./);
});
