import assert from "node:assert/strict";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";

import { callsTo, checkAllowlist, hit, plantedProject, sourceProject, type Hit } from "./support/guard.ts";

const at = (symbol: string, line: number, file = "src/a.ts"): Hit => ({ file, symbol, line, text: "spawn(\"git\")" });

async function allowlist(t: { after: (done: () => Promise<void>) => void }, entries: unknown): Promise<URL> {
  const folder = await mkdtemp(join(tmpdir(), "pdd-kit-class-guard-"));
  t.after(() => rm(folder, { recursive: true, force: true }));
  const file = join(folder, "rule.allow.json");
  await writeFile(file, JSON.stringify(entries));
  return pathToFileURL(file);
}

test("an allowlist holds exactly the hits it counts: one more is NEW, one fewer is STALE, so the list only shrinks", async t => {
  const list = await allowlist(t, [
    { rule: "R-1", file: "src/a.ts", symbol: "runGit", count: 2, reason: "moves to the door" },
    { rule: "R-1", file: "src/a.ts", symbol: "attach", count: 1, reason: "moves to the door" },
    { rule: "R-2", file: "src/a.ts", symbol: "other", count: 1, reason: "another rule's entry" },
  ]);
  assert.deepEqual(checkAllowlist("R-1", [at("runGit", 3), at("runGit", 9), at("attach", 20)], list), { problems: [], allowed: 3 });

  const more = checkAllowlist("R-1", [at("runGit", 3), at("runGit", 9), at("runGit", 12), at("attach", 20)], list);
  assert.deepEqual(more.problems, ["NEW    R-1  src/a.ts:12 in runGit: spawn(\"git\")"]);

  const fewer = checkAllowlist("R-1", [at("runGit", 3)], list);
  assert.deepEqual(fewer.problems, [
    "STALE  R-1  src/a.ts in runGit: 1 hit(s) remain where 2 are allowed, so lower its count to 1",
    "STALE  R-1  src/a.ts in attach: no hit remains, so remove its entry",
  ]);

  assert.deepEqual(checkAllowlist("R-1", [at("fresh", 1, "src/b.ts")], await allowlist(t, [])).problems, ["NEW    R-1  src/b.ts:1 in fresh: spawn(\"git\")"]);
});

test("an allowlist entry names its rule, file and symbol, allows a whole number of hits from 1, and says why", async t => {
  for (const entry of [
    { rule: "R-1", file: "src/a.ts", symbol: "f", count: 0, reason: "zero" },
    { rule: "R-1", file: "src/a.ts", symbol: "f", count: 1, reason: " " },
    { rule: "R-1", file: "src/a.ts", count: 1, reason: "no symbol" },
  ]) {
    await assert.rejects(async () => checkAllowlist("R-1", [], await allowlist(t, [entry])));
  }
  await assert.rejects(async () => checkAllowlist("R-1", [], await allowlist(t, [
    { rule: "R-1", file: "src/a.ts", symbol: "f", count: 1, reason: "one" },
    { rule: "R-1", file: "src/a.ts", symbol: "f", count: 1, reason: "the same place twice" },
  ])));
});

test("a hit names its file from the root and the declarations it sits in, outermost first", () => {
  const project = plantedProject({
    "src/places.ts": [
      "export function runGit() { spawn(); }",
      "export class Planner { attach() { spawn(); } }",
      "export const keep = () => { const inner = () => spawn(); return inner; };",
      "spawn();",
      "declare function spawn(): void;",
    ].join("\n"),
  });
  const calls = project.getSourceFileOrThrow("/repository/src/places.ts").getDescendants().filter(node => node.getKindName() === "CallExpression");
  assert.deepEqual(calls.map(node => [hit(node).file, hit(node).symbol, hit(node).line]), [
    ["src/places.ts", "runGit", 1],
    ["src/places.ts", "Planner.attach", 2],
    ["src/places.ts", "keep.inner", 3],
    ["src/places.ts", "<module>", 4],
  ]);
});

test("callsTo finds a module's functions however they were imported or required, and not a local function of the same name", () => {
  const project = plantedProject({
    "src/named.ts": 'import { spawn, execFile as run } from "node:child_process";\nspawn("git");\nrun("ssh");\n',
    "src/namespace.ts": 'import * as cp from "node:child_process";\ncp.spawnSync("sh");\n',
    "src/default.ts": 'import cp from "child_process";\ncp.execFileSync("tar");\n',
    "src/required.mjs": 'const cp = require("child_process");\nconst { spawn } = require("node:child_process");\ncp.spawn("git");\nspawn("git");\nrequire("child_process").execSync("ls");\n',
    "src/local.ts": "const spawn = (name: string) => name;\nspawn(\"git\");\n",
  });
  const found = callsTo(project, ["child_process", "node:child_process"], ["spawn", "spawnSync", "execFile", "execFileSync", "execSync"]);
  assert.deepEqual(found.map(node => `${hit(node).file}:${hit(node).line}`).sort(), [
    "src/default.ts:2",
    "src/named.ts:2",
    "src/named.ts:3",
    "src/namespace.ts:2",
    "src/required.mjs:3",
    "src/required.mjs:4",
    "src/required.mjs:5",
  ]);
});

test("the shipped sources leave out tests, declarations and generated gate bodies", () => {
  const files = sourceProject().getSourceFiles().map(file => hit(file).file);
  assert.ok(files.length > 50, `the guards read ${files.length} shipped files`);
  assert.ok(files.every(file => !file.endsWith(".test.ts") && !/\.d\.m?ts$/.test(file) && !file.endsWith("trust-gate-body.mjs") && !file.endsWith("trust-kit/body.mjs")), files.filter(file => file.endsWith(".test.ts")).join(", "));
});
