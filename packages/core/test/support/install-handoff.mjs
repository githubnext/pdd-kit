// One install of a tool that builds in place, holding its lock through two commands, and another waiting for the lock.
// The waiter stops just after it reads the command the lock names; the holder then starts its second command and is
// killed, so that command runs on. The waiter must not take the lock while that command still runs. Run with no
// argument and INSTALL_TS, the file URL of install.ts; it prints what happened as JSON. Elsewhere than Windows: there,
// Node ends a process's commands with it. With HANDOFF_REUSED=1 (Linux), the lock is older than a refresh, and the
// waiter sees the first command's id run again, by a process that started later, as when the system gave it to another.
import { spawn } from "node:child_process";
import { once } from "node:events";
import fs from "node:fs";
import { mkdtemp, readFile, rm, utimes, writeFile } from "node:fs/promises";
import { syncBuiltinESMExports } from "node:module";
import { tmpdir } from "node:os";
import path from "node:path";
import { setTimeout as sleep } from "node:timers/promises";

async function until(read) {
  for (let i = 0; i < 500; i++) {
    const value = await read();
    if (value) return value;
    await sleep(20);
  }
  throw new Error("waited too long");
}
const exists = name => fs.existsSync(name);
const home = process.env.HANDOFF_DIR;
const at = name => path.join(home, name);
const commandRecord = path.join("widget", "1.2.3.lock.1", "command.json");
const mark = name => writeFile(at(name), "");
const start = (role, root) => spawn(process.execPath, [import.meta.filename, role], { env: { ...process.env, HANDOFF_DIR: root, PDD_KIT_TOOLS_HOME: root, ATOMIC_OFFLINE: "0" }, stdio: ["ignore", "ignore", "ignore"] });

const reused = process.env.HANDOFF_REUSED === "1";
const role = process.argv[2];
if (role === "holder" || role === "waiter") {
  if (role === "waiter") {
    // It stops just after it first reads the command the lock names, until told to go on.
    const read = fs.promises.readFile;
    const kill = process.kill;
    let first = true;
    let seen;
    if (reused) {
      process.kill = function (pid, signal) {
        return seen !== undefined && pid === seen.pid && signal === 0 ? true : kill.call(this, pid, signal);
      };
    }
    fs.promises.readFile = async function (file, ...rest) {
      if (seen !== undefined && file === `/proc/${seen.pid}/stat`) {
        const stat = await read.call(this, `/proc/${process.pid}/stat`, "utf8");
        const at = stat.lastIndexOf(")") + 2;
        const fields = stat.slice(at).split(" ");
        fields[19] = String(BigInt(seen.start) + 1n);
        return stat.slice(0, at) + fields.join(" ");
      }
      const text = await read.call(this, file, ...rest);
      if (first && String(file).endsWith(commandRecord)) {
        first = false;
        await writeFile(at("read-command"), text);
        await until(() => exists(at("go-on")));
        if (reused) seen = JSON.parse(text);
      }
      return text;
    };
    syncBuiltinESMExports();
  }
  const { pinnedToolHome } = await import(process.env.INSTALL_TS);
  const tool = {
    tool: "widget", version: "1.2.3", hosts: [], relocatable: false,
    installed: async dir => exists(path.join(dir, "tool")),
    install: () => role === "waiter"
      ? [{ argv: [process.execPath, import.meta.filename, "waiter-command"] }]
      : [{ argv: [process.execPath, import.meta.filename, "first-command"] }, { argv: [process.execPath, import.meta.filename, "second-command"] }],
  };
  await pinnedToolHome(tool, AbortSignal.timeout(3_000));
} else if (role === "first-command") {
  await mark("first-running");
  await until(() => exists(at("end-first")));
} else if (role === "second-command") {
  await mark("second-running");
  await until(() => exists(at("end-second")));
  await mark("second-ended");
} else if (role === "waiter-command") {
  if (exists(at("second-running")) && !exists(at("second-ended"))) await mark("ran-together");
  await writeFile("tool", "");
} else {
  const root = await mkdtemp(path.join(tmpdir(), "pdd-kit-handoff-"));
  const lock = path.join(root, commandRecord);
  const json = async file => JSON.parse(await readFile(file, "utf8"));
  const holder = start("holder", root);
  let waiter;
  try {
    const first = await until(async () => {
      const record = await json(lock).catch(() => null);
      return exists(path.join(root, "first-running")) && record?.pid && (!reused || record.start) && record;
    });
    if (reused) {
      const old = new Date(Date.now() - 180_000);
      await utimes(path.join(path.dirname(lock), "owner.json"), old, old);
    }
    waiter = start("waiter", root);
    const waited = once(waiter, "exit");
    await until(async () => await json(path.join(root, "read-command")).catch(() => null));
    await writeFile(path.join(root, "end-first"), "");
    const second = await until(async () => {
      const now = await json(lock).catch(() => ({}));
      return now.pid !== first.pid && exists(path.join(root, "second-running")) && now;
    });
    const killed = once(holder, "exit");
    holder.kill("SIGKILL");
    await killed;
    await writeFile(path.join(root, "go-on"), "");
    const [code] = await waited;
    let secondRuns = true;
    try { process.kill(second.pid, 0); } catch { secondRuns = false; }
    console.log(JSON.stringify({ waiterExit: code, secondRuns, ranTogether: exists(path.join(root, "ran-together")) }));
  } finally {
    for (const name of ["end-first", "end-second", "go-on"]) await writeFile(path.join(root, name), "").catch(() => undefined);
    await until(() => exists(path.join(root, "second-ended"))).catch(() => undefined);
    holder.kill("SIGKILL");
    waiter?.kill("SIGKILL");
    await rm(root, { recursive: true, force: true });
  }
}
