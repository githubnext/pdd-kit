import "./support/setup.ts";
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { shProgram } from "../src/backends/sh.ts";
import { processFailure, runProcess } from "../src/workflows/lib/processes.ts";
import { eventually } from "./support/eventually.ts";

// A check or a proof has no wall-clock limit, so the backend tools that run one give runProcess no timeout.
test("a command run with no timeout runs until it ends, and an abort still stops it", { skip: process.platform === "win32" ? "uses sh" : false }, async () => {
    const ended = await runProcess(["sh", "-c", "sleep 0.3; echo done"], { cwd: process.cwd(), signal: AbortSignal.timeout(30_000) });
    assert.deepEqual({ exit: ended.exit_code, timedOut: ended.timed_out, out: ended.stdout.trim() }, { exit: 0, timedOut: false, out: "done" });
    assert.equal(processFailure(ended), undefined);
    const stop = new AbortController();
    const running = runProcess(["sh", "-c", "sleep 30"], { cwd: process.cwd(), signal: stop.signal });
    setTimeout(() => stop.abort(new Error("stopped by the test")), 100);
    await assert.rejects(running, /stopped by the test/);
});

test("an abort once a command has exited, while its output is still read, signals no process group: the group's id may be another's by then", { skip: process.platform === "win32" ? "process groups are POSIX's" : false }, async t => {
    const signalled: number[] = [];
    const kill = process.kill;
    t.after(() => { process.kill = kill; });
    process.kill = ((pid: number, signal?: string | number) => {
        if (pid < 0) signalled.push(pid);
        return kill.call(process, pid, signal);
    }) as typeof process.kill;
    // The command exits at once; what it left behind keeps its stdout open, so its output is read a while longer.
    const stop = new AbortController();
    let spawned: (pid: number) => void = () => {};
    const started = new Promise<number>(resolve => { spawned = resolve; });
    const running = runProcess(["sh", "-c", "(sleep 2) & exit 0"], { cwd: process.cwd(), signal: stop.signal, onSpawn: pid => spawned(pid) });
    const leader = await started;
    // Once the command itself is gone: what it left keeps its stdout open, so runProcess still reads it.
    await eventually(() => { try { kill.call(process, leader, 0); return false; } catch { return true; } }, { signal: t.signal });
    stop.abort(new Error("stopped by the test"));
    await assert.rejects(running, /stopped by the test/);
    assert.deepEqual(signalled, []);
});

test("a command held at its start runs only once its gate opens, with its input after the gate's line; a gate that fails kills it before it runs anything", { skip: shProgram() === undefined ? "there is no sh" : false }, async () => {
    const folder = await mkdtemp(join(tmpdir(), "pdd-kit-gate-"));
    try {
        const sh = shProgram()!;
        const gated = [sh, "-c", 'IFS= read -r _gate || exit 97; exec "$@"', "sh", sh, "-c", 'echo ran > "$1"; cat', "sh", join(folder, "ran")];
        let opened = false;
        const ran = await runProcess(gated, { cwd: folder, signal: AbortSignal.timeout(30_000), input: "input\n", gate: async () => {
            await new Promise(done => setTimeout(done, 200));
            assert.equal(await readFile(join(folder, "ran"), "utf8").catch(() => undefined), undefined, "nothing runs before the gate opens");
            opened = true;
        } });
        assert.deepEqual([opened, ran.exit_code, ran.stdout, await readFile(join(folder, "ran"), "utf8")], [true, 0, "input\n", "ran\n"]);
        await rm(join(folder, "ran"));
        await assert.rejects(runProcess(gated, { cwd: folder, signal: AbortSignal.timeout(30_000), gate: async () => { throw new Error("no job for it"); } }), /no job for it/);
        await new Promise(done => setTimeout(done, 200));
        await assert.rejects(readFile(join(folder, "ran")), { code: "ENOENT" }, "and the command never ran");
    } finally {
        await rm(folder, { recursive: true, force: true });
    }
});
