import { constants } from "node:fs";
import { open } from "node:fs/promises";
import { join } from "node:path";

import { killProcessTree } from "../../process-group.ts";
import { commandProgram, notOnPath, programAt, spawnProgram, spawnProgramSync } from "../../program-launch.ts";
import { windowsFolder } from "../windows-folder.ts";

const defaultMaxBytes = 64 * 1024 * 1024;

export type GobraGateRunResult = { code: number | null; stdout: string; stderr: string; incomplete?: string };
export type GobraGateRun = (argv: readonly string[], cwd: string, env?: NodeJS.ProcessEnv) => Promise<GobraGateRunResult>;

export async function readGobraBytes(file: string, signal?: AbortSignal, maxBytes = defaultMaxBytes, label = "Go input"): Promise<Buffer> {
  signal?.throwIfAborted();
  const handle = await open(file, constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0) | (constants.O_NONBLOCK ?? 0));
  try {
    const found = await handle.stat();
    signal?.throwIfAborted();
    if (!found.isFile()) throw new Error(`${label} is not a regular file`);
    if (found.size > maxBytes) throw new Error(`${label} exceeds ${maxBytes} bytes`);
    const buffer = Buffer.alloc(found.size + 1);
    let length = 0;
    while (length < buffer.length) {
      signal?.throwIfAborted();
      const { bytesRead } = await handle.read(buffer, length, Math.min(64 * 1024, buffer.length - length), null);
      if (bytesRead === 0) break;
      length += bytesRead;
    }
    signal?.throwIfAborted();
    if (length !== found.size) throw new Error(`${label} changed size while reading it`);
    return buffer.subarray(0, length);
  } finally {
    await handle.close();
    signal?.throwIfAborted();
  }
}

export async function readGobraStatsFile(file: string, signal?: AbortSignal, maxBytes?: number): Promise<string> {
  const bytes = await readGobraBytes(file, signal, maxBytes, "Gobra stats.json");
  return new TextDecoder("utf-8", { fatal: true }).decode(bytes);
}

export function gobraRunner(signal?: AbortSignal, options: { idleMs?: number; deadlineMs?: number; maxBytes?: number; onReady?: (operation: AbortSignal) => Promise<void> } = {}): GobraGateRun {
  const { idleMs = 15 * 60_000, deadlineMs = 60 * 60_000, maxBytes = defaultMaxBytes, onReady } = options;
  const ownGroup = process.platform !== "win32";
  return (argv, cwd, env = process.env) => new Promise(done => {
    const failedStart = (incomplete: string) => done({ code: null, stdout: "", stderr: incomplete, incomplete });
    if (signal?.aborted) return failedStart("command aborted");
    const file = commandProgram(argv[0] ?? "", cwd, env);
    if (file === undefined) return failedStart(notOnPath(argv[0] ?? ""));
    let child;
    try {
      child = spawnProgram(file, argv.slice(1), { cwd, env, stdio: ["pipe", "pipe", "pipe"], detached: ownGroup, windowsHide: true });
    } catch (error) {
      return failedStart(error instanceof Error ? error.message : String(error));
    }
    const pid = child.pid;
    if (pid === undefined) {
      child.on("error", error => failedStart(error.message));
      return;
    }
    const stdout: Buffer[] = [];
    const stderr: Buffer[] = [];
    let bytes = 0;
    const operation = new AbortController();
    let acknowledged = false;
    let incomplete: string | undefined;
    let grace: NodeJS.Timeout | undefined;
    const stop = (why: string) => {
      if (incomplete) return;
      incomplete = why;
      operation.abort(new Error(why));
      child.stdin.destroy();
      child.stdout.destroy();
      child.stderr.destroy();
      if (child.exitCode !== null || child.signalCode !== null) return;
      grace = setTimeout(() => {
        child.unref();
        incomplete = `${why}; command did not exit after being stopped`;
        finish(null, null);
      }, 1_000);
      if (ownGroup) return killProcessTree(child);
      const system = windowsFolder(process.env);
      if (system) spawnProgramSync(programAt(join(system, "taskkill.exe")), ["/PID", String(pid), "/T", "/F"], { stdio: "ignore", timeout: 5_000, windowsHide: true });
      child.kill("SIGKILL");
    };
    const abort = () => stop("command aborted");
    signal?.addEventListener("abort", abort, { once: true });
    const deadline = setTimeout(() => stop(`command exceeded its ${deadlineMs} ms deadline`), deadlineMs);
    const idle = setTimeout(() => stop(`no output for ${idleMs} ms`), idleMs);
    let callback: Promise<void> | undefined;
    child.stdin.on("error", error => stop(`input pipe failed: ${error.message}`));
    if (!onReady) child.stdin.end();
    for (const [stream, chunks] of [[child.stdout, stdout], [child.stderr, stderr]] as const) {
      stream.on("data", (chunk: Buffer) => {
        if (incomplete) return;
        idle.refresh();
        bytes += chunk.length;
        if (bytes > maxBytes) return stop(`combined output exceeds ${maxBytes} bytes`);
        if (onReady && stream === child.stdout) {
          if (callback || chunk.length !== 1 || chunk[0] !== 1) return stop("unexpected snapshot response");
          clearTimeout(idle);
          callback = onReady(operation.signal).then(() => {
            if (incomplete) return;
            acknowledged = true;
            idle.refresh();
            child.stdin.end(Buffer.from([1]));
          }, error => stop(error instanceof Error ? error.message : String(error)));
          return;
        }
        chunks.push(chunk);
      });
      stream.on("error", error => stop(`output pipe failed: ${error.message}`));
    }
    child.on("error", error => stop(error.message));
    child.on("exit", () => {
      if (callback && !acknowledged) stop("snapshot helper exited during verification");
      clearTimeout(idle);
      if (!incomplete) grace = setTimeout(() => stop("output pipe still open after command exited"), 1_000);
    });
    const finish = (code: number | null, killedBy: NodeJS.Signals | null) => {
      clearTimeout(idle);
      clearTimeout(grace);
      if (callback && !acknowledged) stop("snapshot helper closed during verification");
      clearTimeout(deadline);
      signal?.removeEventListener("abort", abort);
      if (killedBy) incomplete ??= `command terminated by ${killedBy}`;
      if (!child.stdout.readableEnded || !child.stderr.readableEnded) incomplete ??= "output pipe closed before EOF";
      if (onReady && code === 0 && !callback) incomplete ??= "snapshot did not start";
      const result = () => incomplete
        ? done({ code: null, stdout: "", stderr: "", incomplete })
        : done({ code, stdout: Buffer.concat(stdout).toString("utf8"), stderr: Buffer.concat(stderr).toString("utf8") });
      if (callback) void callback.then(result);
      else result();
    };
    child.once("close", finish);
  });
}
