import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import { spawn, spawnSync } from "node:child_process";
import { mkdirSync, rmSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { Worker } from "node:worker_threads";

import { loadNativeBinding } from "@githubnext/pdd-kit-natives/binding";

import { runProcess } from "../src/workflows/lib/processes.ts";
import { writeStandIn } from "./support/stand-in.ts";

// DIAGNOSTIC ONLY (H-1290): never merged. Measures, on Windows, whether a timed-out command leaves processes running
// that hold its folder, and whether processes a command starts before its job holds it escape the job.

type Row = { ProcessId: number; ParentProcessId: number; Name: string; CommandLine: string | null; ExecutablePath: string | null };

function processes(): Row[] {
  const ran = spawnSync("powershell", ["-NoProfile", "-Command", "Get-CimInstance Win32_Process | Select-Object ProcessId,ParentProcessId,Name,CommandLine,ExecutablePath | ConvertTo-Json -Compress"], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  return JSON.parse(ran.stdout) as Row[];
}

/** The processes whose command line or program is under `dir`, and every process they started, by parent links. */
function under(dir: string, rows: Row[]): Row[] {
  const lower = dir.toLowerCase();
  const found = new Map<number, Row>();
  for (const row of rows) if ((row.CommandLine ?? "").toLowerCase().includes(lower) || (row.ExecutablePath ?? "").toLowerCase().includes(lower)) found.set(row.ProcessId, row);
  for (let grew = true; grew;) {
    grew = false;
    for (const row of rows) if (!found.has(row.ProcessId) && found.has(row.ParentProcessId)) { found.set(row.ProcessId, row); grew = true; }
  }
  return [...found.values()];
}

function busy(count: number): Worker[] {
  return Array.from({ length: count }, () => new Worker("for (;;) {}", { eval: true }));
}

test("H-1290 diagnostic: a timed-out stand-in that sleeps leaves nothing holding its folder", { skip: process.platform !== "win32" }, async () => {
  const root = temporary("pdd-kit-h1290-");
  const load = busy(6);
  const rounds = 40;
  let held = 0;
  let survived = 0;
  try {
    for (let round = 0; round < rounds; round++) {
      const dir = join(root, `r${round}`);
      const bin = join(dir, "bin");
      const work = join(dir, "work");
      mkdirSync(bin, { recursive: true });
      mkdirSync(work, { recursive: true });
      writeStandIn(join(bin, "slowpoke"), "#!/bin/sh\nsleep 30\n");
      let left: string | undefined;
      const result = await runProcess([join(bin, "slowpoke.exe")], { cwd: work, timeoutMs: 1500, signal: new AbortController().signal, onLeftRunning: why => { left = why; } });
      let removed = "removed";
      try {
        rmSync(work, { recursive: true, force: true });
      } catch (error) {
        removed = (error as NodeJS.ErrnoException).code ?? String(error);
        held++;
      }
      if (removed !== "removed") {
        const rows = under(dir, processes());
        if (rows.length) survived++;
        console.log(`round ${round}: timed_out=${result.timed_out} left_running=${result.left_running ?? "-"} onLeftRunning=${left ?? "-"} rm=${removed}`);
        for (const row of rows) console.log(`  survivor ${row.ProcessId} (parent ${row.ParentProcessId}) ${row.Name}: ${row.CommandLine ?? ""}`);
        for (const row of rows) spawnSync("taskkill", ["/F", "/PID", String(row.ProcessId)]);
      }
    }
  } finally {
    for (const worker of load) await worker.terminate();
  }
  console.log(`H-1290 SUMMARY sleep-stand-in: ${rounds} rounds, ${held} with the folder held after the timeout, ${survived} with survivors found`);
});

test("H-1290 diagnostic: what a command starts before its job holds it escapes the job", { skip: process.platform !== "win32" }, async () => {
  const native = await loadNativeBinding();
  const root = temporary("pdd-kit-h1290b-");
  const bin = join(root, "bin");
  mkdirSync(bin, { recursive: true });
  writeStandIn(join(bin, "early"), "#!/bin/sh\nsleep 30\n");
  const child = spawn(join(bin, "early.exe"), [], { cwd: root, stdio: "ignore", windowsHide: true });
  await new Promise(resolve => setTimeout(resolve, 2000));
  const before = under(root, processes());
  console.log(`before the job: ${before.map(row => `${row.ProcessId}:${row.Name}`).join(", ")}`);
  const job = native.processJobStart(child.pid!);
  console.log(`job active right after start: ${native.processJobActive(job)}`);
  native.processJobEnd(job);
  await new Promise(resolve => setTimeout(resolve, 1500));
  console.log(`job active after its end: ${native.processJobActive(job)}`);
  const after = under(root, processes());
  console.log(`H-1290 SUMMARY early-start: ${before.length} before, ${after.length} after the job ended: ${after.map(row => `${row.ProcessId}:${row.Name}`).join(", ")}`);
  for (const row of after) spawnSync("taskkill", ["/F", "/PID", String(row.ProcessId)]);
  native.processJobClose(job, false);
});
