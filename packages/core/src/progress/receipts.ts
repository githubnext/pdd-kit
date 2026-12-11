import { createHash } from "node:crypto";
import { constants } from "node:fs";
import { open, readFile, readlink, type FileHandle } from "node:fs/promises";
import { join } from "node:path";
import { Writable } from "node:stream";
import { pipeline } from "node:stream/promises";

import { notOnPath, resolveProgram, spawnProgram } from "../program-launch.ts";
import { readIndexEntries } from "../readers/git-index.ts";
import { readNulList } from "../readers/git-list.ts";
import { keepsProgress, stateFolder, writeState } from "./progress-record.ts";

/** What one run of a gate tool found about the project's files as they were then. */
export interface Receipt { backend: string; tool: string; exitCode: number; worktree: string | undefined; at: string }

/** The tool whose passing run shows a backend's proof holds: TLC for a TLA+ model, the trust account for the rest. */
export const proofToolOf = (backend: string) => backend === "tla" ? "tlc" : "trust";

/** The tools whose runs leave a receipt. */
export const receiptTools: ReadonlySet<string> = new Set(["trust", "tlc", "ready"]);

const receiptName = (backend: string, tool: string) => join("receipts", `${backend}-${tool}.json`);

/** What git prints for `args`, run in `root` with no locale of the user's; rejects when git fails or there is none. */
function gitOutput(root: string, args: readonly string[], signal?: AbortSignal): Promise<Buffer> {
  return new Promise((done, fail) => {
    const git = resolveProgram("git");
    if (git === undefined) return fail(new Error(notOnPath("git")));
    const child = spawnProgram(git, ["-C", root, ...args], { signal, stdio: ["ignore", "pipe", "pipe"], env: { ...process.env, LC_ALL: "C" } });
    const kept: Buffer[] = [];
    let errors = "";
    child.stdout.on("data", (chunk: Buffer) => void kept.push(chunk));
    child.stderr.on("data", (chunk: Buffer) => void (errors += chunk.toString()));
    child.on("error", fail);
    child.on("close", code => code === 0 ? done(Buffer.concat(kept)) : fail(new Error(`git ${args[0]} exited ${code}: ${errors.trim()}`)));
  });
}

const smallFile = 1 << 20;
const hashingAtOnce = 8;

/**
 * The git blob id of what is at `path` now, computed as git computes it (`blob <size>\0` then the content, by the
 * repository's hash, SHA-1 or SHA-256), streaming the file so a large one never sits in memory. A link's id is its
 * target's text, as git stores a link; anything that isn't a file or a link, or isn't there, is named instead. A file
 * is opened once, refusing a link where it stood, and its kind, size and content are all read through that one
 * handle, so nothing put at the path after a look can be read in its place.
 */
async function blobIdOf(path: string, algorithm: "sha1" | "sha256"): Promise<string> {
  const hash = createHash(algorithm);
  let handle: FileHandle;
  try {
    handle = await open(path, constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0) | (constants.O_NONBLOCK ?? 0));
  } catch (error) {
    const code = (error as NodeJS.ErrnoException).code;
    if (code === "ENOENT" || code === "ENOTDIR") return "missing";
    if (code !== "ELOOP" && code !== "EMLINK") return code === "EISDIR" ? "folder" : "other";
    const target = await readlink(path).then(text => Buffer.from(text), () => undefined);
    return target === undefined ? "other" : hash.update(`blob ${target.length}\0`).update(target).digest("hex");
  }
  try {
    const found = await handle.stat();
    if (!found.isFile()) return found.isDirectory() ? "folder" : "other";
    hash.update(`blob ${found.size}\0`);
    if (found.size <= smallFile) return hash.update(await handle.readFile()).digest("hex");
    await pipeline(handle.createReadStream({ highWaterMark: 1 << 20, autoClose: false }), new Writable({ write(chunk: Buffer, _encoding, next) { hash.update(chunk); next(); } }));
    return hash.digest("hex");
  } finally {
    await handle.close();
  }
}

/** `work` on each of `items`, at most `limit` at a time, with each result at its item's place. */
async function eachAtMost<T, R>(items: readonly T[], limit: number, work: (item: T) => Promise<R>): Promise<R[]> {
  const results: R[] = new Array(items.length);
  let next = 0;
  const worker = async () => {
    while (next < items.length) {
      const at = next++;
      results[at] = await work(items[at]!);
    }
  };
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, worker));
  return results;
}

const outsideState = [".", ":(exclude).pdd-kit"];

/**
 * One SHA-256 over every file of the project git doesn't ignore, by content, leaving out .pdd-kit (plans and state).
 * Each file is named by its git blob id: git's index gives it for a file git sees unchanged, and only the files git
 * lists as modified or untracked are read, streamed, so the cost follows what changed and a file whose content is the
 * same gets the same id however its timestamps moved. Undefined when the project isn't a git repository, or git's
 * listing of it can't all be read, so no receipt can match files it didn't read.
 */
export async function worktreeState(root: string, signal?: AbortSignal): Promise<string | undefined> {
  const ids = new Map<string, string>();
  try {
    const index = readIndexEntries(await gitOutput(root, ["ls-files", "-s", "-z", "--", ...outsideState], signal));
    const changed = readNulList(await gitOutput(root, ["ls-files", "-z", "--modified", "--others", "--exclude-standard", "--", ...outsideState], signal));
    if (index.unread.length > 0 || changed.unread.length > 0) return undefined;
    const algorithm = index.records[0]?.object.length === 64 ? "sha256" : "sha1";
    for (const entry of index.records) ids.set(`${entry.path}\0${entry.stage}`, entry.object);
    const paths = [...new Set(changed.records)];
    const blobs = await eachAtMost(paths, hashingAtOnce, path => blobIdOf(join(root, path), algorithm));
    paths.forEach((path, at) => ids.set(`${path}\u00000`, blobs[at]!));
  } catch (error) {
    if (signal?.aborted) throw error;
    return undefined;
  }
  const hash = createHash("sha256");
  for (const key of [...ids.keys()].sort()) hash.update(`${key}\0${ids.get(key)}\n`);
  return hash.digest("hex");
}

/**
 * Records that `backend`'s `tool` exited with `exitCode` on the project's files as they are now, when the project
 * keeps a progress record. Returns whether a receipt was written.
 */
export async function issueReceipt(root: string, backend: string, tool: string, exitCode: number, signal?: AbortSignal): Promise<boolean> {
  if (!await keepsProgress(root)) return false;
  const receipt: Receipt = { backend, tool, exitCode, worktree: await worktreeState(root, signal), at: new Date().toISOString() };
  return await writeState(root, receiptName(backend, tool), `${JSON.stringify(receipt, null, 2)}\n`);
}

/** The receipt of `backend`'s last `tool` run in the project, or undefined when there is none it can read. */
export async function readReceipt(root: string, backend: string, tool: string): Promise<Receipt | undefined> {
  try {
    const value: unknown = JSON.parse(await readFile(join(stateFolder(root), receiptName(backend, tool)), "utf8"));
    if (typeof value !== "object" || value === null) return undefined;
    const receipt = value as Record<string, unknown>;
    if (receipt.backend !== backend || receipt.tool !== tool || typeof receipt.exitCode !== "number" || typeof receipt.at !== "string") return undefined;
    if (receipt.worktree !== undefined && receipt.worktree !== null && typeof receipt.worktree !== "string") return undefined;
    return { backend, tool, exitCode: receipt.exitCode, worktree: typeof receipt.worktree === "string" ? receipt.worktree : undefined, at: receipt.at };
  } catch {
    return undefined;
  }
}
