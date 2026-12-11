import { createHash, type Hash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { join } from "node:path";

import { notOnPath, resolveProgram, spawnProgram } from "../program-launch.ts";
import { readNulList } from "../readers/git-list.ts";
import { keepsProgress, stateFolder, writeState } from "./progress-record.ts";

/** What one run of a gate tool found about the project's files as they were then. */
export interface Receipt { backend: string; tool: string; exitCode: number; worktree: string | undefined; at: string }

/** The tool whose passing run shows a backend's proof holds: TLC for a TLA+ model, the trust account for the rest. */
export const proofToolOf = (backend: string) => backend === "tla" ? "tlc" : "trust";

/** The tools whose runs leave a receipt. */
export const receiptTools: ReadonlySet<string> = new Set(["trust", "tlc", "ready"]);

const receiptName = (backend: string, tool: string) => join("receipts", `${backend}-${tool}.json`);

/** Feeds git's output for `args`, run in `root`, into `hash`; rejects when git fails or there is none. */
function hashGit(root: string, args: readonly string[], hash: Hash, signal?: AbortSignal): Promise<Buffer> {
  return new Promise((done, fail) => {
    const git = resolveProgram("git");
    if (git === undefined) return fail(new Error(notOnPath("git")));
    const child = spawnProgram(git, ["-C", root, ...args], { signal, stdio: ["ignore", "pipe", "pipe"] });
    const kept: Buffer[] = [];
    let errors = "";
    child.stdout.on("data", (chunk: Buffer) => {
      hash.update(chunk);
      kept.push(chunk);
    });
    child.stderr.on("data", (chunk: Buffer) => void (errors += chunk.toString()));
    child.on("error", fail);
    child.on("close", code => code === 0 ? done(Buffer.concat(kept)) : fail(new Error(`git ${args[0]} exited ${code}: ${errors.trim()}`)));
  });
}

const outsideState = [".", ":(exclude).pdd-kit"];

/**
 * One SHA-256 over every file of the project git doesn't ignore, as it is on disk, leaving out .pdd-kit (plans and
 * state): the index's entries, the working tree's changes against them, and each untracked file. Undefined when the
 * project isn't a git repository or git can't read it, so no receipt can be matched to its files.
 */
export async function worktreeState(root: string, signal?: AbortSignal): Promise<string | undefined> {
  const hash = createHash("sha256");
  try {
    await hashGit(root, ["ls-files", "-s", "-z", "--", ...outsideState], hash, signal);
    await hashGit(root, ["diff", "--no-ext-diff", "--no-textconv", "--binary", "--", ...outsideState], hash, signal);
    const untracked = await hashGit(root, ["ls-files", "--others", "--exclude-standard", "-z", "--", ...outsideState], hash, signal);
    const listed = readNulList(untracked);
    if (listed.unread.length > 0) return undefined;
    for (const path of listed.records) hash.update(await readFile(join(root, path)).catch(() => Buffer.from("unreadable")));
  } catch (error) {
    if (signal?.aborted) throw error;
    return undefined;
  }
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
