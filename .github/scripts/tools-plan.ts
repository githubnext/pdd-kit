import { execFileSync } from "node:child_process";
import { appendFileSync, readFileSync } from "node:fs";
import { dirname, join, normalize } from "node:path";

import { imports, type Repository } from "./test-plan.ts";

/**
 * tools.yml's family jobs: the folder under scripts/tools/ whose build.sh and smoke.sh each runs, and the family jobs
 * whose zips its build and smoke read, which tools.yml runs first and hands it (`needs` and `uses`).
 */
export const familyJobs: Readonly<Record<string, { folder: string; uses: readonly string[] }>> = {
  fstar: { folder: "fstar", uses: [] },
  "fstar-source": { folder: "fstar", uses: [] },
  verus: { folder: "verus", uses: [] },
  tla: { folder: "tla", uses: [] },
  lean: { folder: "lean", uses: [] },
  palcs: { folder: "palcs", uses: ["fstar-source"] },
  pal: { folder: "pal", uses: ["fstar", "verus"] },
};

/**
 * The files every family reads: the workflows that run them, this plan and the module reader it shares with the test
 * plan, the installed dependencies, and the installer each smoke installs through, with what each imports.
 */
const sharedEntries = [
  ".github/workflows/tools.yml",
  ".github/workflows/tools-family.yml",
  ".github/scripts/tools-plan.ts",
  ".github/scripts/test-plan.ts",
  "package.json",
  "package-lock.json",
  "packages/core/scripts/artifact-install.mjs",
  "packages/core/src/backends/install.ts",
];

/** scripts/tools' own scripts that only the checksums job runs, which runs only when every family builds: their imports are no family's input. */
const checksumsOnly = new Set(["scripts/tools/inventory.mjs", "scripts/tools/manifest.mjs"]);

const code = /\.(?:ts|mts|cts|js|mjs|cjs)$/;
const scriptName = /\.(?:sh|ts|mts|cts|js|mjs|cjs|json)$/;
const repositoryTop = /^(?:\.github|apps|packages|scripts)\//;
const moduleName = /^(?:\.{1,2}\/|[^/]+\/).*\.(?:ts|mts|cts|js|mjs|cjs)$/;

/** A path a file names that is no tracked file, which the plan can't follow. */
type Unresolved = { file: string; name: string };

/** What a family's scripts read, and the paths in them the plan can't follow. */
type Reads = { files: Set<string>; unresolved: Unresolved[] };

/**
 * The tracked files a file reads by name, besides the modules it imports with a string literal (test-plan.ts's
 * `imports`). A shell script, or a module that imports by a computed name, names them as words: a path from its own
 * folder (`$here/../unzip.sh`, `"$HERE/pins.mjs"`), or from the repository's root (`"$repo/packages/core/…/lsc.ts"`),
 * whatever variable stands before it; and, in a module, a path inside a folder another of its strings names
 * (`load("pulse-c/pal.ts")` beside `"packages/core/src/backends"`). A module's string that names a module by a path, not
 * a package, and a shell word that starts at the repository's top folders or climbs out of the file's folder, is
 * unresolved when it names no tracked file.
 */
export function namedFiles(repository: Repository, path: string, tracked: ReadonlySet<string>, folders: ReadonlySet<string>): { files: string[]; unresolved: Unresolved[] } {
  const text = repository.read(path);
  const computed = code.test(path) && /\b(?:import|require)\s*\(\s*(?!["'`][^"'`$]*["'`]\s*\))/.test(text);
  if (code.test(path) ? !computed : !path.endsWith(".sh")) return { files: [], unresolved: [] };
  const here = dirname(path);
  const words = code.test(path)
    ? [...text.matchAll(/(["'`])((?:\\.|(?!\1)[^\\\n])*)\1/g)].map(match => match[2]!)
    : text.split(/[\s"'`=(){};|&<>]+/);
  const bases = code.test(path) ? words.filter(word => folders.has(word.replace(/\/$/, ""))).map(word => word.replace(/\/$/, "")) : [];
  const files: string[] = [];
  const unresolved: Unresolved[] = [];
  for (const raw of words) {
    const word = raw.replace(/^(?:\$\{?[A-Za-z_][A-Za-z0-9_]*\}?\/)+/, "");
    if (!scriptName.test(word) || /[$*]/.test(word) || /^[a-z]+:/.test(word)) continue;
    const candidates = [normalize(join(here, word)), normalize(word), ...bases.map(base => normalize(join(base, word)))].map(candidate => candidate.split("\\").join("/"));
    const found = candidates.find(candidate => tracked.has(candidate));
    if (found !== undefined) files.push(found);
    else if (code.test(path) ? moduleName.test(word) && !word.startsWith("@") : repositoryTop.test(word) || word.startsWith("../")) unresolved.push({ file: path, name: raw });
  }
  return { files, unresolved };
}

/** Every tracked file `start` reads, through imports and names, however deep, and the references it can't follow. */
export function reads(repository: Repository, start: readonly string[], edges = imports(repository), stop: ReadonlySet<string> = new Set()): Reads {
  const tracked = new Set(repository.files);
  const folders = new Set(repository.files.flatMap(file => file.split("/").slice(0, -1).map((_, index, parts) => parts.slice(0, index + 1).join("/"))));
  const seen = new Set(start);
  const unresolved: Unresolved[] = [];
  const next = [...start];
  while (next.length > 0) {
    const file = next.pop()!;
    if (stop.has(file)) continue;
    const named = namedFiles(repository, file, tracked, folders);
    unresolved.push(...named.unresolved);
    for (const target of [...(edges.get(file) ?? []), ...named.files]) {
      if (seen.has(target)) continue;
      seen.add(target);
      next.push(target);
    }
  }
  return { files: seen, unresolved };
}

/**
 * Each family folder's inputs, the files every family reads (or more than one does), and each path the families'
 * scripts name that the plan can't follow, as `file names path`. A path that a file every family reads names doesn't
 * count, such as the native module's optional packages and its build's outputs: a change to that file builds every
 * family already, and a file added at that path is one every family reads.
 */
export function familyInputs(repository: Repository): { inputs: Map<string, Set<string>>; shared: Set<string>; unresolved: string[] } {
  const edges = imports(repository);
  const folders = [...new Set(Object.values(familyJobs).map(job => job.folder))];
  const inputs = new Map<string, Set<string>>();
  const unresolved: Unresolved[] = [];
  for (const folder of folders) {
    const own = repository.files.filter(file => file.startsWith(`scripts/tools/${folder}/`));
    if (own.length === 0) unresolved.push({ file: `scripts/tools/${folder}/`, name: "no tracked file" });
    const found = reads(repository, own, edges, checksumsOnly);
    inputs.set(folder, found.files);
    unresolved.push(...found.unresolved);
  }
  const topLevel = repository.files.filter(file => /^scripts\/tools\/[^/]+$/.test(file));
  const common = reads(repository, [...sharedEntries.filter(file => repository.files.includes(file)), ...topLevel], edges, checksumsOnly);
  const shared = new Set(common.files);
  const counts = new Map<string, number>();
  for (const files of inputs.values()) for (const file of files) counts.set(file, (counts.get(file) ?? 0) + 1);
  for (const [file, count] of counts) if (count > 1) shared.add(file);
  return { inputs, shared, unresolved: [...new Set(unresolved.filter(({ file }) => !shared.has(file)).map(({ file, name }) => `${file} names ${name}`))] };
}

/** A file a pull request changed, and whether it deleted it. */
export type Change = { path: string; deleted: boolean };

/** Which family jobs a run builds: every one, with why, or the ones a pull request's change reaches, each with why. */
export type FamilyPlan = { every: true; why: string } | { every: false; jobs: Map<string, string> };

/**
 * The family jobs a pull request's change needs built. Every one when the change touches a file every family reads
 * (see `familyInputs`) or one of scripts/tools' own, deletes a script or a module (the tree after it can't show who
 * read it), or when the families' scripts hold a reference the plan can't follow. Otherwise the jobs of each family
 * whose inputs or folder it changes,
 * then each job that uses a zip of one of those (it builds and checks with it), then each job those use, whose zips they
 * need from this run.
 */
export function familyPlan(repository: Repository, changed: readonly Change[]): FamilyPlan {
  const { inputs, shared, unresolved } = familyInputs(repository);
  if (unresolved.length > 0) return { every: true, why: `the plan can't follow every file the families read: ${unresolved.join("; ")}` };
  const jobs = new Map<string, string>();
  for (const { path, deleted } of changed) {
    if (deleted && scriptName.test(path)) return { every: true, why: `it deletes ${path}, which the tree after the change can't show a family reading` };
    if (shared.has(path) || /^scripts\/tools\/[^/]+$/.test(path)) return { every: true, why: `${path} is read by every family, or by more than one` };
    for (const [name, job] of Object.entries(familyJobs)) {
      if (!jobs.has(name) && (inputs.get(job.folder)!.has(path) || path.startsWith(`scripts/tools/${job.folder}/`))) jobs.set(name, `it changes ${path}, which ${job.folder}'s scripts read`);
    }
  }
  for (let grew = true; grew;) {
    grew = false;
    for (const [name, job] of Object.entries(familyJobs)) {
      const used = job.uses.find(use => jobs.has(use));
      if (used !== undefined && !jobs.has(name)) { jobs.set(name, `it uses ${used}'s zips, which this run builds`); grew = true; }
    }
    for (const [name, job] of Object.entries(familyJobs)) {
      if (!jobs.has(name)) continue;
      for (const use of job.uses) if (!jobs.has(use)) { jobs.set(use, `${name} uses its zips`); grew = true; }
    }
  }
  return { every: false, jobs };
}

function git(...args: string[]): string {
  return execFileSync("git", args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
}

/** A change as `git diff --name-status -z` lists it: a status, then its path. */
function changesOf(listing: string): Change[] {
  const fields = listing.split("\0").filter(field => field !== "");
  const changes: Change[] = [];
  for (let index = 0; index + 1 < fields.length; index += 2) changes.push({ path: fields[index + 1]!, deleted: fields[index]!.startsWith("D") });
  return changes;
}

function main(): void {
  const event = process.env.GITHUB_EVENT_NAME ?? "";
  const files = git("ls-files", "-z").split("\0").filter(path => path !== "");
  const repository: Repository = { files, read: path => readFileSync(path, "utf8") };
  const plan: FamilyPlan = event === "pull_request"
    ? familyPlan(repository, changesOf(git("diff", "--name-status", "--no-renames", "-z", "HEAD^1", "HEAD")))
    : { every: true, why: `a ${event || "local"} run builds every family` };
  const chosen = plan.every ? Object.keys(familyJobs) : Object.keys(familyJobs).filter(name => plan.jobs.has(name));
  if (plan.every) console.log(`Every family job builds: ${plan.why}.`);
  else if (chosen.length === 0) console.log("No family job builds: the change touches no file a family's scripts read.");
  else for (const name of chosen) console.log(`${name} builds: ${plan.jobs.get(name)}.`);
  const output = process.env.GITHUB_OUTPUT;
  if (output) appendFileSync(output, `jobs=${JSON.stringify(chosen)}\nevery=${plan.every}\n`);
}

if (import.meta.main) main();
