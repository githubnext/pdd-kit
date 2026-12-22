import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { mkdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { test } from "node:test";

import { execProgramSync, resolveProgram, spawnProgramSync, thisNode } from "../src/program-launch.ts";
import { needsNativeAddon } from "./support/native-addon.ts";

const cliBin = join(import.meta.dirname, "..", "bin", "pdd-kit.mjs");
const counter = pathToFileURL(join(import.meta.dirname, "support", "load-count.mjs")).href;
const passingPlan = join(import.meta.dirname, "fixtures", "progress", "passing-plan.md");

/**
 * The most files each command may load, counted by support/load-count.mjs: the entry, the TypeScript loader and every
 * module after it. Each is the count the command loads now, so a change that makes an agent's hook or a progress
 * command load more fails here. A change that makes one load fewer lowers its number. The progress commands load none
 * of the backends, whose registry and TypeBox schemas are about 900 files: an agent runs its hook after each tool and
 * its status line every few seconds, and the skills record each step. Plan check still starts through pdd-kit tool's
 * dispatch, which loads them all.
 */
const ceilings = {
  "progress hook gemini, no setup recorded": 69,
  "progress hook copilot, no setup recorded": 69,
  "progress status-line claude, no setup recorded": 69,
  "progress hook gemini, setup recorded": 69,
  "progress hook copilot, setup recorded": 69,
  "progress status-line claude, setup recorded": 69,
  "progress show": 42,
  "progress record": 42,
  "plan check": 1007,
};

test("the load counter counts each file a process loads once, TypeScript included, and leaves its output alone", () => {
  const folder = temporary("pdd-kit-load-counter-");
  try {
    writeFileSync(join(folder, "entry.mjs"), 'import "./shared.mjs";\nawait import("./typed.ts");\nprocess.stdout.write("ran\\n");\n');
    writeFileSync(join(folder, "shared.mjs"), "export const shared = 1;\n");
    writeFileSync(join(folder, "typed.ts"), 'import { join } from "node:path";\nimport { shared } from "./shared.mjs";\nexport const typed: number = shared + join("a").length;\n');
    const out = join(folder, "count.json");
    const ran = spawnProgramSync(thisNode, ["--import", counter, join(folder, "entry.mjs")], { cwd: folder, env: { ...process.env, PDD_KIT_LOAD_COUNT: out }, encoding: "utf8", timeout: 60_000 });
    assert.equal(ran.status, 0, ran.stderr);
    assert.equal(ran.stdout, "ran\n");
    const count = JSON.parse(readFileSync(out, "utf8")) as { files: number; typescript: number; urls: string[] };
    assert.deepEqual([...count.urls].sort(), ["entry.mjs", "shared.mjs", "typed.ts"].map(name => pathToFileURL(join(realpathSync(folder), name)).href).sort());
    assert.equal(count.files, 3);
    assert.equal(count.typescript, 1);
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
});

test("an agent's hook and status line, progress show and record, and plan check load no more files than their ceilings", { skip: needsNativeAddon }, () => {
  const root = temporary("pdd-kit-load-counts-");
  const counts = temporary("pdd-kit-load-counts-out-");
  try {
    const git = resolveProgram("git");
    assert.ok(git, "the test needs git on PATH");
    execProgramSync(git, ["init", "-q", root]);
    writeFileSync(join(root, "lib.rs"), "fn f() {}\n");
    mkdirSync(join(root, "plans"));
    writeFileSync(join(root, "plans", "loans.md"), readFileSync(passingPlan, "utf8"));
    mkdirSync(join(root, "tests"));
    writeFileSync(join(root, "tests", "loans.rs"), "verus! {\nproof fn spot_renew_on_day_3() {}\n}\n");

    // The test process's own home, from support/hermetic.ts, and no update lookup.
    const env: NodeJS.ProcessEnv = { ...process.env, PDD_KIT_NO_UPDATE_CHECK: "1" };
    const loaded = new Map<string, number>();
    const urls = new Map<string, string[]>();
    const run = (name: keyof typeof ceilings | undefined, ...words: string[]) => {
      const out = join(counts, "count.json");
      rmSync(out, { force: true });
      const ran = spawnProgramSync(thisNode, ["--import", counter, cliBin, "tool", ...words], { cwd: root, env: { ...env, PDD_KIT_LOAD_COUNT: out }, input: "{}", encoding: "utf8", timeout: 60_000 });
      assert.equal(ran.status, 0, `pdd-kit tool ${words.join(" ")}\n${ran.stdout}${ran.stderr}`);
      if (name === undefined) return;
      const count = JSON.parse(readFileSync(out, "utf8")) as { files: number; urls: string[] };
      loaded.set(name, count.files);
      urls.set(name, count.urls);
    };

    run("plan check", "plan", "check", "plans/loans.md");
    run(undefined, "progress", "record", "loans", "plan.intent");
    run("progress hook gemini, no setup recorded", "progress", "hook", "gemini");
    run("progress hook copilot, no setup recorded", "progress", "hook", "copilot");
    run("progress status-line claude, no setup recorded", "progress", "status-line", "claude");
    run(undefined, "progress", "record", "--setup", "verus", "setup.install");
    run("progress hook gemini, setup recorded", "progress", "hook", "gemini");
    run("progress hook copilot, setup recorded", "progress", "hook", "copilot");
    run("progress status-line claude, setup recorded", "progress", "status-line", "claude");
    run("progress show", "progress", "show");
    run("progress record", "progress", "record", "loans", "plan.backend", "--backend", "verus");

    // The TypeScript loader reads PDD Kit's own .ts files itself: they count all the same.
    assert.ok(urls.get("progress hook gemini, no setup recorded")!.some(url => url.endsWith("/src/progress/agent-cli.ts")), "the count holds the TypeScript files the loader reads");
    const over = Object.entries(ceilings).filter(([name, most]) => loaded.get(name)! > most);
  assert.deepEqual(over.map(([name, most]) => `${name}: ${loaded.get(name)} files, at most ${most}`), [], "a command loads more files than before: load the rest only when it's needed");
    assert.deepEqual([...loaded.keys()].sort(), Object.keys(ceilings).sort());
  } finally {
    rmSync(root, { recursive: true, force: true });
    rmSync(counts, { recursive: true, force: true });
  }
});
