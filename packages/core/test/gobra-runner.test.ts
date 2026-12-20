import "./support/setup.ts";
import assert from "node:assert/strict";
import { readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { gobraRunner, readGobraBytes, readGobraStatsFile } from "../src/backends/gobra/runner.ts";
import { untilFile } from "./support/eventually.ts";
import { temporary } from "./support/hermetic.ts";

test("the Gobra gate preserves command arguments, environment, output and refutation status", async () => {
  const cwd = temporary();
  const args = ["-jar", join(cwd, "Gobra tools", "gobra.jar"), "--checkConsistency", "--gobraDirectory", cwd, "-i", "a & b.go"];
  const script = `process.stdout.write(JSON.stringify(process.argv.slice(1))); process.stderr.write(process.env.LC_ALL); process.exitCode = 1`;
  const result = await gobraRunner()([process.execPath, "-e", script, "--", ...args], cwd, { ...process.env, LC_ALL: "C.UTF-8" });
  assert.deepEqual(result, { code: 1, stdout: JSON.stringify(args), stderr: "C.UTF-8" });
});

test("the Gobra gate limits combined stdout and stderr by bytes even when the command exits normally", async () => {
  const cwd = temporary();
  const command = [process.execPath, "-e", `process.stdout.write('é'); process.stderr.write('xyz')`];
  assert.deepEqual(await gobraRunner(undefined, { maxBytes: 5 })(command, cwd), { code: 0, stdout: "é", stderr: "xyz" });
  const over = await gobraRunner(undefined, { maxBytes: 4 })(command, cwd);
  assert.equal(over.code, null);
  assert.match(over.incomplete!, /output.*4 bytes/);
  assert.ok(Buffer.byteLength(over.stdout + over.stderr) <= 4);
});

test("the Gobra gate lets a command outlive the idle deadline while stderr is active", async () => {
  const script = `const bytes = Buffer.from('Gobra: ✓');
    let i = 0;
    const timer = setInterval(() => {
      process.stderr.write(bytes.subarray(i, i + 1));
      if (++i === bytes.length) clearInterval(timer);
    }, 250);`;
  const result = await gobraRunner(undefined, { idleMs: 2_000 })([process.execPath, "-e", script], temporary());
  assert.deepEqual(result, { code: 0, stdout: "", stderr: "Gobra: ✓" });
});

test("output cannot extend a Gobra subprocess past its overall deadline", async () => {
  const run = gobraRunner(undefined, { idleMs: 2_000, deadlineMs: 2_500 });
  const result = await run([process.execPath, "-e", "setInterval(() => process.stdout.write('.'), 100)"], temporary());
  assert.equal(result.code, null);
  assert.match(result.incomplete!, /2500 ms deadline/);
});

test("the snapshot deadline aborts verification and joins its subprocess before cleanup", { timeout: 15_000 }, async () => {
  const cwd = temporary();
  const handshake = "process.stdout.write(Buffer.from([1])); process.stdin.resume()";
  const worker = "require('node:fs').writeFileSync('worker', String(process.pid)); setInterval(() => process.stdout.write('.'), 100)";
  let stopped = false;
  const run = gobraRunner(undefined, {
    deadlineMs: 3_000,
    async onReady(operation) {
      const nested = await gobraRunner(operation, { deadlineMs: 12_000 })([process.execPath, "-e", worker], cwd);
      stopped = operation.aborted && nested.code === null && nested.incomplete === "command aborted";
    },
  });
  const result = await run([process.execPath, "-e", handshake], cwd);
  assert.equal(result.code, null);
  assert.match(result.incomplete!, /3000 ms deadline/);
  assert.equal(stopped, true);
  const pid = Number(await readFile(join(cwd, "worker"), "utf8"));
  assert.throws(() => process.kill(pid, 0), { code: "ESRCH" });
});

test("the Gobra gate stops a silent command instead of accepting its eventual success", async () => {
  const result = await gobraRunner(undefined, { idleMs: 100 })([process.execPath, "-e", "setTimeout(() => {}, 1000)"], temporary());
  assert.equal(result.code, null);
  assert.match(result.incomplete!, /no output/);
});

test("aborting the Gobra gate stops its running child and prevents another launch", { timeout: 10_000 }, async t => {
  const cwd = temporary();
  const stop = new AbortController();
  const run = gobraRunner(stop.signal);
  const script = `require('node:fs').writeFileSync('pid', String(process.pid)); setTimeout(() => {}, 30_000)`;
  const running = run([process.execPath, "-e", script], cwd);
  await untilFile(join(cwd, "pid"), t);
  stop.abort();
  const result = await running;
  assert.equal(result.code, null);
  assert.match(result.incomplete!, /aborted/);
  const pid = Number(await readFile(join(cwd, "pid"), "utf8"));
  assert.throws(() => process.kill(pid, 0), { code: "ESRCH" });
  const next = await run([process.execPath, "--version"], cwd);
  assert.equal(next.code, null);
  assert.match(next.incomplete!, /aborted/);
});

test("a command terminated by a signal is incomplete", { skip: process.platform === "win32" }, async () => {
  const result = await gobraRunner()([process.execPath, "-e", `process.kill(process.pid, 'SIGTERM')`], temporary());
  assert.equal(result.code, null);
  assert.match(result.incomplete!, /SIGTERM/);
});

test("a process holding a Gobra pipe after the command exits cannot turn partial output into success", { skip: process.platform === "win32" }, async () => {
  const launch = new URL("../src/program-launch.ts", import.meta.url);
  const holder = `process.stderr.on('error', () => process.exit()); setInterval(() => process.stderr.write('.'), 100); setTimeout(() => process.exit(), 2500)`;
  const script = `import { spawnProgram, thisNode } from ${JSON.stringify(launch)};
    spawnProgram(thisNode, ['-e', ${JSON.stringify(holder)}], { stdio: ['ignore', 'ignore', 'inherit'] }).unref();`;
  const result = await gobraRunner()([process.execPath, "--input-type=module", "-e", script], temporary());
  assert.equal(result.code, null);
  assert.match(result.incomplete!, /pipe/);
});

test("the Gobra gate reports a missing PATH command and an absolute program that fails to start", async () => {
  const cwd = temporary();
  const run = gobraRunner();
  const missing = await run(["go", "list", "-json", "."], cwd, { PATH: cwd });
  assert.equal(missing.code, null);
  assert.match(missing.incomplete!, /PATH/);
  const failed = await run([join(cwd, "z3"), "--version"], cwd);
  assert.equal(failed.code, null);
  assert.match(failed.incomplete!, /ENOENT/);
});

test("Gobra stats require a complete regular file within the byte limit", async () => {
  const cwd = temporary();
  const file = join(cwd, "stats.json");
  await assert.rejects(readGobraStatsFile(file), { code: "ENOENT" });
  await assert.rejects(readGobraStatsFile(cwd), /regular file/);
  await writeFile(file, '["é"]');
  assert.equal(await readGobraStatsFile(file, undefined, 6), '["é"]');
  await assert.rejects(readGobraStatsFile(file, undefined, 5), /Gobra stats\.json exceeds 5 bytes/);
  await assert.rejects(readGobraStatsFile(file, AbortSignal.abort()), { name: "AbortError" });
});

test("Gobra inputs retain exact bytes, but malformed UTF-8 cannot become stats", async () => {
  const file = join(temporary(), "stats.json");
  const bytes = Buffer.from([91, 34, 255, 34, 93]);
  await writeFile(file, bytes);
  assert.deepEqual(await readGobraBytes(file), bytes);
  await assert.rejects(readGobraBytes(file, undefined, 4), /Go input exceeds 4 bytes/);
  await assert.rejects(readGobraStatsFile(file), TypeError);
});
