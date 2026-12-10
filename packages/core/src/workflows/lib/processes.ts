import { win32 } from "node:path";

import { commandProgram, notOnPath, programAt, spawnProgram, windowsFolder } from "../../program-launch.ts";
import { isValidPositivePid, stopChildProcessGroup } from "../../process-group.ts";

export { shellQuote } from "../../shell-lines.ts";

/** What one finished command did: its exit code (null when killed), its output, and whether its timeout killed it. */
export type ProcessResult = {
  exit_code: number | null;
  stdout: string;
  stderr: string;
  timed_out: boolean;
  /** Set when the command printed more than `maxStdoutBytes`: `stdout` holds only the first part. */
  stdout_truncated?: true;
  /** Set when stderr ran past what is kept: `stderr` holds only its last part. */
  stderr_truncated?: true;
  error?: string;
  /** Set when the command was stopped but what it started may still run: on Windows, why taskkill didn't end its tree. */
  left_running?: string;
};

export type ProcessOptions = {
  cwd: string;
  /** How long the command may run before it is killed; without one it runs until it ends or `signal` aborts, as a check or a proof does, since neither has a wall-clock limit. */
  timeoutMs?: number;
  signal: AbortSignal;
  input?: string;
  env?: NodeJS.ProcessEnv;
  /** At most this many bytes of stdout are kept; the rest is read and dropped. Default 64 MiB. */
  maxStdoutBytes?: number;
  /** At most this many characters of stderr are kept (the last part); the rest is dropped. Default 8,000. */
  maxStderrChars?: number;
  /** Told the command's process id once it has started, for a caller that measures what it uses. */
  onSpawn?: (pid: number) => void;
  /** File descriptors of this process the command gets as well, as its descriptors 3, 4 and on. */
  inherit?: readonly number[];
  /**
   * Run once the command has started and before it is sent anything: it gets one newline first on its stdin, then
   * `input`, only once `gate` has resolved; when `gate` rejects, the command is killed and the call rejects with why.
   * For a command that waits for that line before it does anything else.
   */
  gate?: (pid: number) => Promise<void>;
};

const defaultMaxStdoutBytes = 64 * 1024 * 1024;
const stderrKept = 8_000;
const ownGroup = process.platform !== "win32";
const outputGraceMs = 1_000;

/** How long taskkill may take to end a command's tree before the command alone is ended. */
const treeEndMs = 10_000;

/**
 * On Windows, which has no process group to signal, ends the process `pid` and every process it started, and theirs:
 * Windows' own taskkill, by its path in System32, with /T for the tree and /F, since a process there takes no signal.
 * It runs as a process of its own, so nothing else waits on it, and `done` gets undefined once it ended the tree, or why
 * it didn't. It is started only while the command runs, while Node still holds its process, so Windows hasn't given the
 * pid to another; Windows can give it to another only once Node has seen the command exit and let its process go.
 */
function endTree(pid: number, done: (failure: string | undefined) => void): void {
  let told = false;
  const tell = (failure: string | undefined) => {
    if (told) return;
    told = true;
    done(failure);
  };
  const taskkill = spawnProgram(programAt(win32.join(windowsFolder(process.env), "taskkill.exe"), "win32"), ["/PID", String(pid), "/T", "/F"], { stdio: "ignore", windowsHide: true, timeout: treeEndMs });
  taskkill.on("error", error => tell(`taskkill couldn't start: ${error.message}`));
  taskkill.on("exit", (code, signal) => tell(code === 0 ? undefined : signal === null ? `taskkill exited ${code}` : `taskkill didn't end within ${treeEndMs / 1000} s`));
}

/**
 * Runs `command` as argv, without a shell, in its own process group so a timeout or abort kills everything it started
 * (on Windows, which has no process group, its tree of processes: {@link endTree}).
 * A timeout resolves with `timed_out`; an abort rejects with the signal's reason. Once the command itself has exited,
 * its output is read for at most a short grace period, so a descendant that left the group and kept stdout open can't
 * hold the call past the command's end or its timeout. Stdout past `maxStdoutBytes` is drained and dropped, and the
 * result says it was cut.
 */
export function runProcess(command: readonly string[], options: ProcessOptions): Promise<ProcessResult> {
  options.signal.throwIfAborted();
  const [program, ...args] = command;
  if (!program) return Promise.resolve({ exit_code: null, stdout: "", stderr: "", timed_out: false, error: "empty command" });
  const file = commandProgram(program, options.cwd, options.env ?? process.env);
  if (file === undefined) return Promise.resolve({ exit_code: null, stdout: "", stderr: "", timed_out: false, error: notOnPath(program) });
  return new Promise((resolve, reject) => {
    const child = spawnProgram(file, args, {
      cwd: options.cwd,
      env: options.env ?? process.env,
      stdio: ["pipe", "pipe", "pipe", ...options.inherit ?? []],
      detached: ownGroup,
      windowsHide: true,
    });
    // Its standard streams are pipes, the descriptors it is also given after them.
    const [stdin, stdoutStream, stderrStream] = [child.stdin!, child.stdout!, child.stderr!];
    if (child.pid !== undefined) options.onSpawn?.(child.pid);
    const maxStdoutBytes = options.maxStdoutBytes ?? defaultMaxStdoutBytes;
    const maxStderrChars = Math.max(0, options.maxStderrChars ?? stderrKept);
    const stdoutChunks: Buffer[] = [];
    let stdoutBytes = 0;
    let stdoutTruncated = false;
    let stderr = "";
    let stderrTruncated = false;
    let timedOut = false;
    let spawnError: string | undefined;
    let exitCode: number | null | undefined;
    let graceTimer: NodeJS.Timeout | undefined;
    let leftRunning: string | undefined;
    // While taskkill ends a Windows command's tree, the call doesn't settle, though the command has exited: what it
    // started may hold its folder until then, and whether taskkill ended it is part of the result.
    let treePending = false;
    let finishWanted = false;
    // Once, whichever of the timeout, the abort and a failed gate comes first. On Windows the command's tree goes first,
    // while the command still runs, and the command itself after it, whatever taskkill did; if taskkill failed, the
    // result says what the command started may still run.
    let killing = false;
    const kill = () => {
      if (killing) return;
      killing = true;
      const pid = child.pid;
      if (ownGroup || !isValidPositivePid(pid)) return stopChildProcessGroup(child, "SIGKILL", ownGroup);
      treePending = true;
      endTree(pid, failure => {
        treePending = false;
        if (failure !== undefined) leftRunning = `what it started may still run: ${failure}`;
        if (exitCode === undefined) stopChildProcessGroup(child, "SIGKILL", ownGroup);
        else if (finishWanted) finish();
      });
    };
    const stopReading = () => {
      stdoutStream.destroy();
      stderrStream.destroy();
    };
    const timer = options.timeoutMs === undefined ? undefined : setTimeout(() => {
      if (exitCode !== undefined) return finish();
      timedOut = true;
      kill();
    }, options.timeoutMs);
    // The command's group is signalled only while the command, its leader, runs: once it has exited, its group's id
    // may be another's.
    const onAbort = () => {
      if (exitCode !== undefined) return finish();
      kill();
    };
    options.signal.addEventListener("abort", onAbort, { once: true });
    stdoutStream.on("data", (chunk: Buffer) => {
      const room = maxStdoutBytes - stdoutBytes;
      if (chunk.length > room) stdoutTruncated = true;
      if (room <= 0) return;
      const kept = chunk.length > room ? chunk.subarray(0, room) : chunk;
      stdoutChunks.push(kept);
      stdoutBytes += kept.length;
    });
    stderrStream.setEncoding("utf8").on("data", (chunk: string) => {
      stderr += chunk;
      if (stderr.length > maxStderrChars) {
        stderr = maxStderrChars > 0 ? stderr.slice(-maxStderrChars) : "";
        stderrTruncated = true;
      }
    });
    stdin.on("error", () => {});
    let settled = false;
    let gateFailure: { error: unknown } | undefined;
    function finish() {
      if (settled) return;
      if (treePending) {
        finishWanted = true;
        return;
      }
      settled = true;
      clearTimeout(timer);
      clearTimeout(graceTimer);
      options.signal.removeEventListener("abort", onAbort);
      stopReading();
      if (gateFailure) return reject(gateFailure.error);
      if (options.signal.aborted) return reject(options.signal.reason);
      const stdout = Buffer.concat(stdoutChunks).toString("utf8");
      resolve({
        exit_code: timedOut || spawnError ? null : exitCode ?? null,
        stdout,
        stderr,
        timed_out: timedOut,
        ...(stdoutTruncated ? { stdout_truncated: true as const } : {}),
        ...(stderrTruncated ? { stderr_truncated: true as const } : {}),
        ...(spawnError ? { error: spawnError } : {}),
        ...(leftRunning ? { left_running: leftRunning } : {}),
      });
    }
    child.on("error", error => {
      spawnError = error.message;
      if (child.pid === undefined) finish();
    });
    child.on("exit", code => {
      exitCode = code;
      if (timedOut || options.signal.aborted || gateFailure) return finish();
      graceTimer = setTimeout(finish, outputGraceMs);
    });
    child.on("close", code => {
      exitCode = code;
      finish();
    });
    const gate = options.gate;
    if (gate === undefined || child.pid === undefined) stdin.end(options.input ?? "");
    else {
      gate(child.pid).then(() => stdin.end(`\n${options.input ?? ""}`), (error: unknown) => {
        gateFailure = { error };
        if (exitCode === undefined) kill();
        else finish();
      });
    }
  });
}

/** What of a command's output was cut, in plain words, or undefined when all of it was kept. */
export function truncationNote(result: ProcessResult): string | undefined {
  const cut = [
    ...(result.stdout_truncated ? ["its stdout was cut short"] : []),
    ...(result.stderr_truncated ? [`only the last ${stderrKept} characters of its stderr were kept`] : []),
  ];
  return cut.length ? cut.join(" and ") : undefined;
}

/** The plain reason a command failed, or undefined when it exited 0 with all its output kept. */
export function processFailure(result: ProcessResult, timeoutMs?: number): string | undefined {
  if (result.error) return `could not start: ${result.error}`;
  if (result.timed_out) return `timed out after ${timeoutMs} ms${result.left_running ? `, and ${result.left_running}` : ""}`;
  if (result.exit_code !== 0) {
    const stderr = result.stderr.trim();
    const shown = stderr.length > 500 || result.stderr_truncated ? ` (stderr cut to its last ${Math.min(stderr.length, 500)} characters)` : "";
    return `exited ${result.exit_code ?? "by signal"}${stderr ? `${shown}: ${stderr.slice(-500)}` : ""}`;
  }
  if (result.stdout_truncated) return "printed more output than is kept, so its output was cut short";
  return undefined;
}

/** The last `length` characters of `text`, where a failing command says why. */
export const tail = (text: string, length = 4_000) => text.length > length ? text.slice(-length) : text;
