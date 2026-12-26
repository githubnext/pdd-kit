import { createHash } from "node:crypto";
import { constants, existsSync } from "node:fs";
import { access, readlink, stat } from "node:fs/promises";
import { dirname, join, posix } from "node:path";

import { goInputs } from "../backends/gobra/unit.ts";
import { unitInputs } from "../backends/lemmascript/unit.ts";
import { printedPath } from "../workflows/lib/printed-path.ts";
import { pathFrom, realPathAsStored, repositoryPath } from "../workflows/lib/repository-paths.ts";
import { containedFolder, type ContainedWrites } from "../backends/contained-writes.ts";
import { Writable } from "node:stream";
import { pipeline } from "node:stream/promises";

import { notOnPath, resolveProgram, spawnProgram } from "../program-launch.ts";
import { readIndexEntries } from "../readers/git-index.ts";
import { readGitRoot } from "../readers/git-root.ts";
import { completeGitList, readNulList } from "../readers/git-list.ts";
import { keepsProgress, readProjectFile, stateFolder, writeState } from "./progress-record.ts";
import { openBelow, ReachedThroughLink, statAt } from "./project-files.ts";
import { currentProof, recordedWorktree } from "./step-rules.ts";

/**
 * What a gate tool's run was given to check: a file, or a folder and everything in it (`folder`), by its path from the
 * project's top with `/` between names, "" for the top itself.
 */
export interface ReceiptTarget { path: string; folder: boolean }

/**
 * What a gate's run rested on, by paths from the project's top: `read`, the project's files it and its tools read, the
 * links to them and the lockfiles that pin the rest; and `absent`, the places they looked for a file that decides which
 * they read, and found nothing, so that a file put there later would be read.
 */
export interface RunFiles { read: readonly string[]; absent: readonly string[] }

/**
 * What one run of a gate tool found about the project's files as they were then, and what it was given to check. Without
 * `files`, as in a receipt of an earlier pdd-kit, a passing run shows nothing proven.
 */
export interface ReceiptRun { exitCode: number; worktree: string | undefined; targets: ReceiptTarget[]; at: string; files?: RunFiles }

/** A backend's tool's runs in the project: the last run of each set of targets it was given, newest first. */
export interface Receipt { backend: string; tool: string; runs: ReceiptRun[] }

/** How many sets of targets a receipt keeps the last run of. */
const keptRuns = 64;

/** One key for a set of targets, whatever order a run named them in and however often it named one. */
const targetsKey = (targets: readonly ReceiptTarget[]) => JSON.stringify([...new Set(targets.map(({ path, folder }) => JSON.stringify([path, folder])))].sort());

/** A target file's path without its last extension, as step-rules.ts's covers takes it: "" for a name with no extension. */
export const stemOf = (path: string) => /^(.*\/)?([^/]+)\.[^./]+$/.exec(path)?.slice(1).join("") ?? "";

/** The closest Cargo boundary at or above the given project-relative folder, or the project top. */
export async function crateBoundary(root: string, folder: string): Promise<string> {
  const files = await containedFolder(root);
  try {
    for (let dir = folder; dir !== "." && dir !== ""; dir = posix.dirname(dir)) {
      if (await files.kind(join(root, dir, "Cargo.toml")) !== "missing") return dir;
    }
    return "";
  } finally {
    files.close();
  }
}

/** The tools whose runs leave a receipt. */
export const receiptTools: ReadonlySet<string> = new Set(["trust", "tlc", "ready"]);

/** A backend's or tool's name, as a receipt's file is named by: never a path. */
const namePattern = /^[a-z0-9][a-z0-9-]*$/;

/** The path of `backend`'s `tool` receipt in the state folder; throws for a name that isn't a backend's or tool's. */
const receiptName = (backend: string, tool: string) => {
  if (!namePattern.test(backend) || !namePattern.test(tool)) throw new Error(`${JSON.stringify(backend)} and ${JSON.stringify(tool)} aren't a backend's and a tool's names`);
  return join("receipts", `${backend}-${tool}.json`);
};

/**
 * What git prints for `args`, run in `root` with no locale of the user's; rejects when git fails or there is none. Git
 * reads the repository at `root` alone: no GIT_ variable of the caller's, which could name another repository, index,
 * object store or config, reaches it, and the repository's file monitor, a command its config may name, never runs.
 */
function gitOutput(root: string, args: readonly string[], signal?: AbortSignal): Promise<Buffer> {
  return new Promise((done, fail) => {
    const git = resolveProgram("git");
    if (git === undefined) return fail(new Error(notOnPath("git")));
    const env = { ...Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^GIT_/i.test(name))), LC_ALL: "C" };
    const child = spawnProgram(git, ["-c", "core.fsmonitor=false", "-C", root, ...args], { signal, stdio: ["ignore", "pipe", "pipe"], env });
    const kept: Buffer[] = [];
    let errors = "";
    child.stdout.on("data", (chunk: Buffer) => void kept.push(chunk));
    child.stderr.on("data", (chunk: Buffer) => void (errors += chunk.toString()));
    child.on("error", fail);
    child.on("close", code => code === 0 ? done(Buffer.concat(kept)) : fail(new Error(`git ${args[0]} exited ${code}: ${errors.trim()}`)));
  });
}

/** The folders git keeps of the repository at `root`: its own, and the one a worktree shares, wherever each is; none when git names none. */
export async function gitFoldersOf(root: string, signal?: AbortSignal): Promise<string[]> {
  const folders = await Promise.all(["--git-dir", "--git-common-dir"].map(which => gitOutput(root, ["rev-parse", "--path-format=absolute", which], signal)
    .then(output => realPathAsStored(readGitRoot(output.toString("utf8"))!), () => undefined)));
  return folders.filter(folder => folder !== undefined);
}

const smallFile = 1 << 20;
const hashingAtOnce = 8;

/** A blob id of `bytes` as git computes it: `blob <size>\0`, then the bytes, by the repository's hash. */
const blobOf = (bytes: Buffer, algorithm: "sha1" | "sha256") => createHash(algorithm).update(`blob ${bytes.length}\0`).update(bytes).digest("hex");

/**
 * What is at `path`, below `root`, now: its mode, as git names one, and its git blob id, computed as git computes it,
 * streaming a file so a large one never sits in memory. A link is named `120000` and its target's text, as git stores a
 * link, never followed; a file `100755` when it may run, else `100644`. Something that isn't there is `missing`, a
 * folder `folder`, anything else `other`. A file git doesn't track (`untracked`) that is reached through a link is one
 * beyond a Windows junction, which git takes for a folder: it is named by the junction's own target, as any link git
 * doesn't track is, and no unit's file is shown read through one (see readsAsFile). A tracked file reached so throws. Nothing is read through a link (see openBelow): the path is opened first, then
 * looked at, so nothing put at the path after a look is read in its place. Any other error throws, so the files'
 * fingerprint is never one that hides what couldn't be read.
 */
async function blobIdOf(root: string, path: string, algorithm: "sha1" | "sha256", untracked = false): Promise<string> {
  const opened = await openBelow(root, join(root, path)).catch(async (error: unknown) => {
    if (!untracked || !(error instanceof ReachedThroughLink)) throw error;
    return { kind: "beyond" as const, target: await readlink(error.link) };
  });
  if (opened.kind === "beyond") return `beyond ${blobOf(Buffer.from(opened.target), algorithm)}`;
  if (opened.kind === "link") return `120000 ${blobOf(Buffer.from(opened.target), algorithm)}`;
  if (opened.kind !== "file") return opened.kind;
  const { handle, found } = opened;
  try {
    const mode = (found.mode & 0o111n) === 0n ? "100644" : "100755";
    const hash = createHash(algorithm).update(`blob ${found.size}\0`);
    if (found.size <= BigInt(smallFile)) return `${mode} ${hash.update(await handle.readFile()).digest("hex")}`;
    await pipeline(handle.createReadStream({ highWaterMark: 1 << 20, autoClose: false }), new Writable({ write(chunk: Buffer, _encoding, next) { hash.update(chunk); next(); } }));
    return `${mode} ${hash.digest("hex")}`;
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
/** Whether `path`, from the project's top, is a plan, which no fingerprint reads, so that updating one makes no proof stale. */
const isPlanDocument = (path: string) => path.startsWith("plans/") && path.endsWith(".md");

/**
 * One SHA-256 over every file of the project git doesn't ignore, by mode and content, leaving out .pdd-kit and Markdown
 * plans. Each file is named by its mode and git blob id: git's index gives them for a file git sees unchanged, and only
 * the files git lists as modified or untracked are read (see blobIdOf), streamed, so the cost follows what changed and a
 * file whose content is the same gets the same id however its timestamps moved. Undefined when the project isn't a git
 * repository, or git's listing of it, or a file it lists, can't all be read, so no receipt can match files it didn't read.
 * A file git was told to assume unchanged or to skip is left out of --modified, so git's index is listed with those
 * marks (`ls-files -v`), and they are read the same way. One a sparse checkout leaves out is missing, which is no failure
 * to read.
 */
export async function worktreeState(root: string, signal?: AbortSignal): Promise<string | undefined> {
  const ids = new Map<string, string>();
  try {
    const index = readIndexEntries(await gitOutput(root, ["ls-files", "-s", "-v", "-z", "--", ...outsideState], signal));
    const changed = readNulList(await gitOutput(root, ["ls-files", "-z", "--modified", "--others", "--exclude-standard", "--", ...outsideState], signal));
    if (index.unread.length > 0 || changed.unread.length > 0) return undefined;
    // A sparse checkout can skip most of a large project, so a skipped file that isn't there is told by one look, not opened.
    const absent = (path: string) => statAt(join(root, path)) === "none";
    const skipped = new Set(index.records.filter(file => file.skipped && absent(file.path)).map(file => file.path));
    const unlisted = index.records.filter(file => (file.assumed || file.skipped) && !skipped.has(file.path)).map(file => file.path);
    const algorithm = index.records[0]?.object.length === 64 ? "sha256" : "sha1";
    for (const entry of index.records) {
      if (!isPlanDocument(entry.path)) ids.set(`${entry.path}\0${entry.stage}`, skipped.has(entry.path) ? "missing" : `${entry.mode} ${entry.object}`);
    }
    const paths = [...new Set([...changed.records, ...unlisted])].filter(path => !isPlanDocument(path));
    const tracked = new Set(index.records.map(entry => entry.path));
    const blobs = await eachAtMost(paths, hashingAtOnce, path => blobIdOf(root, path, algorithm, !tracked.has(path)));
    paths.forEach((path, at) => ids.set(`${path}\u00000`, blobs[at]!));
  } catch (error) {
    if (signal?.aborted) throw error;
    return undefined;
  }
  const hash = createHash("sha256");
  for (const key of [...ids.keys()].sort()) hash.update(`${key}\0${ids.get(key)}\n`);
  return hash.digest("hex");
}

/** Whether the files' fingerprint reads what is at a path, given from the project's top with `/` between names. */
type Reads = (path: string) => boolean;

/**
 * What git's one listing of the project says the files' fingerprint reads (see Reads): what git lists as a file of the
 * project it doesn't ignore (as worktreeState reads them), outside .pdd-kit. Git runs once, when the listing is first
 * needed, however many paths are asked about.
 */
export function fingerprintListing(root: string, signal?: AbortSignal): () => Promise<Reads> {
  let listing: Promise<Reads> | undefined;
  return () => listing ??= gitOutput(root, ["ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", ...outsideState], signal)
    .then(output => readsFile(root, new Set(completeGitList(output.toString("utf8")).filter(path => !isPlanDocument(path)))));
}

/** Whether the fingerprint reads `path` as a file reached through no link, whose target's content it wouldn't read. */
async function readsAsFile(root: string, path: string, reads: Reads): Promise<boolean> {
  if (!reads(path)) return false;
  // Opened below the root without following a link, on the way or at the file: a folder that is a link keeps its files
  // in git's index, but the fingerprint reads only the link's text.
  const opened = await openBelow(root, join(root, path)).catch(() => undefined);
  if (opened?.kind === "file") await opened.handle.close();
  return opened?.kind === "file";
}

/**
 * Whether the files' fingerprint reads each of `paths`, given from the project's top with `/` between names, as a file
 * reached through no link (see fingerprintListing and readsAsFile). A run is shown current on such a file alone. `listed`
 * is the listing to ask, when the caller has one.
 */
export async function inFingerprint(root: string, paths: readonly string[], signal?: AbortSignal, listed = fingerprintListing(root, signal)): Promise<boolean> {
  if (paths.length === 0) return true;
  try {
    const reads = await listed();
    for (const path of paths) if (!await readsAsFile(root, path, reads)) return false;
    return true;
  } catch (error) {
    if (signal?.aborted) throw error;
    return false;
  }
}

/** Whether a crate's folder of this name holds none of its modules: Cargo's or npm's own, or a hidden one, whose name no `mod` can give. */
const isNotSource = (name: string) => name === "target" || name === "node_modules" || name.startsWith(".");

/** Whether `names`, what a folder holds, are those of a build folder Cargo made, wherever a project's settings put it. */
const isCargoBuild = (names: ReadonlySet<string>) => names.has(".rustc_info.json");

/** `path` as names compare where case or the form of an accent doesn't tell two apart. */
const folded = (path: string) => path.normalize("NFC").toLowerCase();

/** What git's list of the files it reads says of a path, by the name the disk gives it or by another that opens the same file. */
function readsFile(root: string, read: ReadonlySet<string>): Reads {
  let spellings: Map<string, string[]> | undefined;
  return path => {
    if (read.has(path)) return true;
    if (spellings === undefined) {
      spellings = new Map();
      for (const listed of read) spellings.set(folded(listed), [...spellings.get(folded(listed)) ?? [], listed]);
    }
    return (spellings.get(folded(path)) ?? []).some(listed => repositoryPath(root, join(root, listed)) === path);
  };
}

/** What the folder at `path` itself holds: a handle lists only folders below its own, so this one is bound above it. */
async function entriesOf(path: string) {
  const above = await containedFolder(dirname(path));
  try {
    return await above.list(path) ?? [];
  } finally {
    above.close();
  }
}

/** Whether the folder at `path`, outside the project, holds a Rust file of the crate that links it: at any depth, but through no link in it, and in no package, which is a crate of its own. */
async function holdsRust(path: string): Promise<boolean> {
  const folder = await containedFolder(dirname(path));
  try {
    const search = async (at: string): Promise<boolean> => {
      const entries = await folder.list(at) ?? [];
      if (entries.some(entry => entry.name === "Cargo.toml")) return false;
      for (const { name, kind } of entries) {
        if (name.endsWith(".rs") || (kind === "folder" && !isNotSource(name) && await search(join(at, name)))) return true;
      }
      return false;
    };
    return await search(path);
  } finally {
    folder.close();
  }
}

/**
 * The Rust files of the crate at `crate`, a folder from the project's top, that `read`, the files git reads, leaves out,
 * from the project's top: one git ignores, one of another repository inside the crate, and a link, to a file or to a
 * folder outside the project that holds one. A link to a folder of the project leads to files read where they are. A
 * package inside the crate is another crate, and Cargo's build folder holds no source, nor does a folder that can be
 * neither listed nor entered. One that can only be entered could hold a module, so it is itself unread.
 */
async function unreadRustFiles(project: ContainedWrites, root: string, crate: string, reads: (path: string) => boolean): Promise<string[]> {
  const unread: string[] = [];
  const seen = new Set<string>();
  const visit = async (folder: string): Promise<void> => {
    if (seen.has(folder)) return;
    seen.add(folder);
    const entries = folder === "" ? await entriesOf(root) : await project.list(join(root, folder)).catch(() => undefined);
    if (entries === undefined) {
      if (await access(join(root, folder), constants.X_OK).then(() => true, () => false)) unread.push(folder);
      return;
    }
    const names = new Set(entries.map(entry => entry.name));
    if ((folder !== crate && names.has("Cargo.toml")) || isCargoBuild(names)) return;
    for (const { name, kind } of entries) {
      if (isNotSource(name) && kind !== "file") continue;
      const path = posix.join(folder, name);
      if (kind === "folder") await visit(path);
      else if (kind === "link") {
        // A link that leads nowhere holds nothing a build could read.
        const target = existsSync(join(root, path)) ? realPathAsStored(join(root, path)) : undefined;
        if (target === undefined) continue;
        const inside = repositoryPath(root, target);
        if (name.endsWith(".rs")) unread.push(path);
        else if (!(await stat(target)).isDirectory()) continue;
        else if (inside === undefined ? await holdsRust(target) : inside === ".") unread.push(path);
        else if (inside !== undefined) await visit(inside);
      } else if (name.endsWith(".rs") && !reads(path)) unread.push(path);
    }
  };
  await visit(crate);
  return unread;
}

/** The closest folder at or above `folder`, from the project's top, that holds a Cargo.toml of any kind, or the top. */
async function crateOf(project: ContainedWrites, root: string, folder: string): Promise<string> {
  for (let at = folder; at !== "." && at !== ""; at = posix.dirname(at)) {
    if ((await project.list(join(root, at)))?.some(entry => entry.name === "Cargo.toml")) return at;
  }
  return "";
}

/** Whether `path`, from the project's top, is a link or is reached through one. */
async function isLinked(root: string, path: string): Promise<boolean> {
  const opened = await openBelow(root, join(root, path)).catch(() => undefined);
  if (opened?.kind === "file") await opened.handle.close();
  return opened === undefined || opened.kind === "link";
}

/** A LemmaScript unit's files, the TypeScript files `named` and the Lean files of each; rejects when one git reads isn't text, since then its Lean files can't be told. */
async function lemmascriptFiles(project: ContainedWrites, root: string, named: readonly string[], reads: (path: string) => boolean): Promise<string[]> {
  const inputs = await unitInputs(named.map(path => join(root, path)), async file => {
    try {
      return (await project.read(file))?.text;
    } catch {
      // A link or a file git doesn't read is named as that.
      if (!reads(pathFrom(root, file)) || await isLinked(root, pathFrom(root, file))) return undefined;
      throw new Error(`${printedPath(pathFrom(root, file))} can't be read as text, so which Lean files it names can't be told`);
    }
  });
  const there = await Promise.all(inputs.map(async file => await project.kind(file).catch(() => "other") !== "missing"));
  return inputs.filter((_, at) => there[at]).map(file => pathFrom(root, file));
}

/**
 * Gives the files a `backend`'s run on `targets` read that the files' fingerprint doesn't (see fingerprintListing), so that
 * they could change with no receipt going stale: a passing run is recorded, and shows a file proven, only when there are
 * none. They are of two kinds. `ran` are those the run's gate said it rested on (see RunFiles). Git must list each file it
 * read: what is at one was settled when the run was recorded, so a link among them is bound by its own text. And git must
 * list what is now at a place that held nothing, since the next run would read it. The rest are the unit's own as they are now, so that one added since counts too: the targets themselves, a LemmaScript unit's Lean
 * files, a Go package's files, and every Rust file of a Verus crate, whichever of them `--files` named. The function
 * rejects when they can't be told. Git lists the project once and each crate is walked once, however many runs are asked
 * about.
 */
export function unboundFilesIn(root: string, signal?: AbortSignal, listed = fingerprintListing(root, signal)): (backend: string, targets: readonly ReceiptTarget[], ran?: RunFiles) => Promise<string[]> {
  const crates = new Map<string, Promise<string[]>>();
  const judged = new Map<RunFiles, string[]>();
  const isFile = (path: string) => {
    const found = statAt(join(root, path));
    return found === "unreadable" || (found !== "none" && !found.isDirectory());
  };
  return async (backend, targets, ran) => {
    const reads = await listed();
    const named = targets.filter(target => !target.folder).map(target => target.path);
    const files = new Set(named);
    // Runs that rested on the same files share one list (see parseReceipt), judged once.
    if (ran !== undefined && !judged.has(ran)) judged.set(ran, [...ran.read.filter(path => !reads(path)), ...ran.absent.filter(path => isFile(path) && !reads(path))]);
    const unread = new Set(ran === undefined ? [] : judged.get(ran));
    if (backend === "gobra") for (const file of (await goInputs(named, root)).dependencies) files.add(pathFrom(root, file));
    if (backend === "lemmascript" || backend === "verus") {
      const project = await containedFolder(root);
      try {
        if (backend === "lemmascript") for (const file of await lemmascriptFiles(project, root, named, reads)) files.add(file);
        else for (const crate of new Set(await Promise.all(targets.map(({ path, folder }) => crateOf(project, root, folder ? path : posix.dirname(path)))))) {
          if (!crates.has(crate)) crates.set(crate, unreadRustFiles(project, root, crate, reads));
          for (const file of await crates.get(crate)!) unread.add(file);
        }
      } finally {
        project.close();
      }
    }
    const checked = [...files];
    const bound = await eachAtMost(checked, hashingAtOnce, path => readsAsFile(root, path, reads));
    checked.forEach((path, at) => void (bound[at] || unread.add(path)));
    return [...unread].sort();
  };
}

/**
 * What to do about `files`, a passing run's that git doesn't read, by what each is: git never needs to track one that can
 * hold a secret, or one person's own settings.
 */
function unboundFix(files: readonly string[]): string {
  const named = (kind: readonly string[]) => kind.slice(0, 5).map(printedPath).join(", ");
  const secret = files.filter(file => /(?:^|[\\/])\.env(?:\.[^\\/]*)?$/.test(file));
  const own = files.filter(file => file.endsWith(".csproj.user"));
  const rest = files.filter(file => !secret.includes(file) && !own.includes(file));
  return [
    ...secret.length === 0 ? [] : [`Take ${named(secret)} out of what the unit reads, and don't let git track it, since it can hold secrets`],
    ...own.length === 0 ? [] : [`Move what the build needs from ${named(own)}, one person's Visual Studio settings, which MSBuild reads, into the project file, and remove it`],
    ...rest.length === 0 ? [] : [`Let git track the ${rest.length === 1 ? "file" : "files"}, or take ${rest.length === 1 ? "it" : "them"} out of the unit`],
  ].join(". ") + ", then run the check again";
}

/** Why a passing run doesn't bind `files`, the files unboundFiles gives, at most five of them named, and what to do. */
export function unboundReason(files: readonly string[]): { why: string; fix: string } {
  const one = files.length === 1;
  const shown = `${files.slice(0, 5).map(printedPath).join(", ")}${files.length > 5 ? ` and ${files.length - 5} more` : ""}`;
  return {
    why: `git doesn't read ${shown}, ${one ? "a file" : "files"} of the unit, as ${one ? "a file" : "files"} of the project (git ignores ${one ? "it, or it is a link or outside the project" : "them, or they are links or outside the project"}), so a later change to ${one ? "it" : "them"} couldn't be seen`,
    fix: unboundFix(files),
  };
}

/**
 * Records that `backend`'s `tool` exited with `exitCode` on the project's files as they are now, given `targets` to
 * check, when the project keeps a progress record: the run replaces the last one given the same targets, and the runs
 * of other targets stay. For a proof, `before` is the fingerprint when the tool started ("" if unreadable). Only a
 * stable run can show a current proof, and only with `files`, what filesToBind gives of what the run read. Returns whether
 * the receipt was written and, when given, the fingerprint held.
 */
export async function issueReceipt(root: string, backend: string, tool: string, exitCode: number, targets: readonly ReceiptTarget[] = [], signal?: AbortSignal, before?: string, files?: RunFiles): Promise<boolean> {
  // An exit status is a whole number, as the proved rules below read it: anything else is no run to record.
  const at = new Date().toISOString();
  if (!Number.isSafeInteger(exitCode) || !await keepsProgress(root)) return false;
  // A failed run replaces any earlier pass on these targets without a fingerprint.
  // Leave cancellation to worktreeState so it still rejects before writing a receipt.
  const completedFailure = exitCode !== 0 && !signal?.aborted;
  const now = completedFailure ? "" : await worktreeState(root, signal) ?? "";
  const stable = before === undefined || currentProof(exitCode, before, now);
  const worktree = recordedWorktree(exitCode, stable ? now : "") || undefined;
  const run: ReceiptRun = { exitCode, worktree, targets: [...targets], at };
  if (files !== undefined && exitCode === 0) run.files = { read: files.read, absent: files.absent };
  const key = targetsKey(run.targets);
  const written = await writeState(root, receiptName(backend, tool), text => {
    const earlier = parseReceipt(text, backend, tool)?.runs ?? [];
    if (exitCode === 0 && earlier.some(other => other.exitCode !== 0 && other.at > at && targetsKey(other.targets) === key)) return undefined;
    const runs = [run, ...earlier.filter(other => targetsKey(other.targets) !== key)].slice(0, keptRuns);
    const receipt: Receipt = { backend, tool, runs };
    return `${receiptText(receipt)}\n`;
  });
  return written && stable;
}

/** `receipt` as its file holds it: what runs rested on, which many share, is written once for each that differs, and named by its place. */
function receiptText({ backend, tool, runs }: Receipt): string {
  const files: { value: RunFiles; text: string }[] = [];
  const placeOf = (value: RunFiles) => {
    const same = files.findIndex(entry => entry.value === value);
    if (same >= 0) return same;
    const text = JSON.stringify(value);
    const equal = files.findIndex(entry => entry.text === text);
    return equal >= 0 ? equal : files.push({ value, text }) - 1;
  };
  const written = runs.map(run => run.files === undefined ? run : { ...run, files: placeOf(run.files) });
  return JSON.stringify({ version: 3, backend, tool, runs: written, files: files.map(entry => entry.value) }, null, 2);
}

const isPaths = (value: unknown): value is string[] => Array.isArray(value) && value.every(entry => typeof entry === "string");

const isRunFiles = (value: unknown): value is RunFiles =>
  typeof value === "object" && value !== null && isPaths((value as Record<string, unknown>).read) && isPaths((value as Record<string, unknown>).absent);

const isTarget = (value: unknown): value is ReceiptTarget =>
  typeof value === "object" && value !== null && typeof (value as ReceiptTarget).path === "string" && typeof (value as ReceiptTarget).folder === "boolean";

/** `value` as a run of a receipt whose runs rested on one of `files`, or undefined when it isn't one. A run from before runs named their targets checked none. */
function runOf(value: unknown, files: readonly RunFiles[] = []): ReceiptRun | undefined {
  if (typeof value !== "object" || value === null) return undefined;
  const run = value as Record<string, unknown>;
  // An exit status is a whole number, as the proved rules read it.
  if (typeof run.exitCode !== "number" || !Number.isSafeInteger(run.exitCode) || typeof run.at !== "string") return undefined;
  if (run.worktree !== undefined && run.worktree !== null && typeof run.worktree !== "string") return undefined;
  const targets = run.targets ?? [];
  if (!Array.isArray(targets) || !targets.every(isTarget)) return undefined;
  const rested = typeof run.files === "number" ? files[run.files] : undefined;
  if (run.files !== undefined && rested === undefined) return undefined;
  return { exitCode: run.exitCode, worktree: typeof run.worktree === "string" ? run.worktree : undefined, targets: targets.map(({ path, folder }) => ({ path, folder })), at: run.at, ...rested === undefined ? {} : { files: rested } };
}

/**
 * The receipt of `backend`'s `tool` runs in the project, or undefined when there is none it can read: it is read
 * through the project's folder handle, never through a link. Proof receipts before version 3 can conflate scoped
 * Verus runs and TLC configurations, so they cannot establish coverage. Ready checks have no targets.
 */
export async function readReceipt(root: string, backend: string, tool: string): Promise<Receipt | undefined> {
  try {
    const text = await readProjectFile(root, join(stateFolder(root), receiptName(backend, tool)));
    return parseReceipt(text, backend, tool);
  } catch {
    return undefined;
  }
}

function parseReceipt(text: string | undefined, backend: string, tool: string): Receipt | undefined {
  try {
    if (text === undefined) return undefined;
    const value: unknown = JSON.parse(text);
    if (typeof value !== "object" || value === null) return undefined;
    const receipt = value as Record<string, unknown>;
    if (receipt.backend !== backend || receipt.tool !== tool) return undefined;
    if (receipt.version === 3 || (tool === "ready" && receipt.version === 2)) {
      if (!Array.isArray(receipt.runs)) return undefined;
      const files = receipt.files ?? [];
      if (!Array.isArray(files) || !files.every(isRunFiles)) return undefined;
      const runs = receipt.runs.map(run => runOf(run, files));
      return runs.every(run => run !== undefined) ? { backend, tool, runs: runs as ReceiptRun[] } : undefined;
    }
    if (tool !== "ready" || receipt.version !== undefined) return undefined;
    const run = runOf(receipt);
    return run === undefined ? undefined : { backend, tool, runs: [run] };
  } catch {
    return undefined;
  }
}
