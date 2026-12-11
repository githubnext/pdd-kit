import { lstat, readFile } from "node:fs/promises";
import { join, resolve } from "node:path";

import { containedFolder, type ContainedWrites } from "../backends/contained-writes.ts";
import { repositoryRoot } from "../plans/plan-tests.ts";
import { isPlanStep, isQuickStep, isSetupStep, transitionRefusal, tryKindOf, tryRefusal, type PlanStep, type QuickStep, type SetupStep, type Step } from "./progress-rules.ts";

export interface HistoryEntry { step: Step; at: string; try?: number; backend?: string; note?: string }
export interface PlanProgress { slug: string; step?: PlanStep; tries: { review: number; attack: number }; backends: string[]; note?: string; history: HistoryEntry[] }
export interface SetupProgress { backend: string; step: SetupStep; at: string }
export interface QuickProgress { step: QuickStep; note?: string; at: string }
export type ActiveEntry = { kind: "plan"; slug: string } | { kind: "setup"; backend: string } | { kind: "quick" };

/** One project's verification progress: every backend's setup, every plan in order, the inline work, and what moved last. */
export interface ProgressRecord { version: 1; setup: SetupProgress[]; plans: PlanProgress[]; quick?: QuickProgress; active?: ActiveEntry }

/** What a step is claimed about: one plan, one backend's setup, or the inline work that has no plan. */
export type StepTarget = { kind: "plan"; slug: string } | { kind: "setup"; backend: string } | { kind: "quick" };

/** A skill's claim that the run reached `step`, before its evidence is checked. */
export interface StepClaim { target: StepTarget; step: Step; try?: number; backend?: string; note?: string }

export const emptyRecord = (): ProgressRecord => ({ version: 1, setup: [], plans: [] });

/** Where a project keeps the progress it doesn't commit: a folder that ignores itself in git. */
export const stateFolder = (root: string) => join(root, ".pdd-kit", "state");
export const progressFile = (root: string) => join(stateFolder(root), "progress.json");
const lockFile = (root: string) => join(stateFolder(root), "progress.lock");
const ignoreFile = (root: string) => join(stateFolder(root), ".gitignore");

const slugPattern = /^[a-z0-9][a-z0-9-]{0,63}$/;
export const isSlug = (word: string) => slugPattern.test(word);

/** The folder a project's progress belongs to: the top of the git repository `cwd` is in, else `cwd` itself. */
export async function progressRoot(cwd: string, signal?: AbortSignal): Promise<string> {
  return await repositoryRoot(resolve(cwd), signal) ?? resolve(cwd);
}

/** A record the reader can't trust: its file isn't JSON, or isn't a progress record. Never overwritten. */
export class RecordUnreadable extends Error {}

const isObject = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value);
const isText = (value: unknown): value is string => typeof value === "string";
const optionalText = (value: unknown) => value === undefined || isText(value);
const isCount = (value: unknown) => typeof value === "number" && Number.isInteger(value) && value >= 0;

function isHistoryEntry(value: unknown): value is HistoryEntry {
  return isObject(value) && isText(value.step) && (isPlanStep(value.step) || isSetupStep(value.step) || isQuickStep(value.step)) && isText(value.at)
    && (value.try === undefined || isCount(value.try)) && optionalText(value.backend) && optionalText(value.note);
}

function isPlanProgress(value: unknown): value is PlanProgress {
  return isObject(value) && isText(value.slug) && isSlug(value.slug) && (value.step === undefined || (isText(value.step) && isPlanStep(value.step)))
    && isObject(value.tries) && isCount(value.tries.review) && isCount(value.tries.attack)
    && Array.isArray(value.backends) && value.backends.every(isText) && optionalText(value.note)
    && Array.isArray(value.history) && value.history.every(isHistoryEntry);
}

const isSetupProgress = (value: unknown): value is SetupProgress =>
  isObject(value) && isText(value.backend) && isText(value.step) && isSetupStep(value.step) && isText(value.at);

const isQuickProgress = (value: unknown): value is QuickProgress =>
  isObject(value) && isText(value.step) && isQuickStep(value.step) && optionalText(value.note) && isText(value.at);

const isActive = (value: unknown): value is ActiveEntry =>
  isObject(value) && ((value.kind === "plan" && isText(value.slug)) || (value.kind === "setup" && isText(value.backend)) || value.kind === "quick");

/** `text` as a progress record, or a {@link RecordUnreadable} naming what is wrong with it. */
export function parseRecord(text: string, path: string): ProgressRecord {
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    throw new RecordUnreadable(`${path} isn't JSON (${(error as Error).message}), so pdd-kit leaves it as it is: remove it to start the progress record again.`);
  }
  if (!isObject(value) || value.version !== 1 || !Array.isArray(value.setup) || !value.setup.every(isSetupProgress)
    || !Array.isArray(value.plans) || !value.plans.every(isPlanProgress)
    || (value.quick !== undefined && !isQuickProgress(value.quick)) || (value.active !== undefined && !isActive(value.active))) {
    throw new RecordUnreadable(`${path} isn't a progress record this pdd-kit reads, so pdd-kit leaves it as it is: remove it to start the progress record again.`);
  }
  return value as unknown as ProgressRecord;
}

/** The project's progress record: empty when it has none. Throws {@link RecordUnreadable} for a file it can't trust. */
export async function readProgress(root: string): Promise<ProgressRecord> {
  const path = progressFile(root);
  let text: string;
  try {
    text = await readFile(path, "utf8");
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === "ENOENT") return emptyRecord();
    throw new RecordUnreadable(`${path} can't be read: ${(error as Error).message}`);
  }
  return parseRecord(text, path);
}

/** The plan `slug` in `record`, added at the end when it isn't there yet. */
function planIn(record: ProgressRecord, slug: string): PlanProgress {
  let plan = record.plans.find(entry => entry.slug === slug);
  if (plan === undefined) {
    plan = { slug, tries: { review: 0, attack: 0 }, backends: [], history: [] };
    record.plans.push(plan);
  }
  return plan;
}

/** Why `claim` doesn't fit the steps of its target, or undefined when it does. */
export function claimRefusal(record: ProgressRecord, claim: StepClaim): string | undefined {
  const { target, step } = claim;
  if (target.kind === "plan") {
    if (!isSlug(target.slug)) return `"${target.slug}" isn't a plan's slug: it names the plan's folder under .pdd-kit/plans, in lowercase letters, digits and dashes`;
    if (!isPlanStep(step)) return isSetupStep(step) ? `${step} belongs to a backend's setup: record it with --setup BACKEND` : `${step} belongs to inline work: record it with --quick`;
    const plan = record.plans.find(entry => entry.slug === target.slug);
    const refused = transitionRefusal(plan?.step, step);
    if (refused !== undefined) return refused;
    const kind = tryKindOf(step);
    if (kind !== undefined) {
      if (claim.try === undefined) return `${step} counts tries: give the try with --try N`;
      const tried = tryRefusal(kind, plan?.tries[kind] ?? 0, claim.try);
      if (tried !== undefined) return tried;
    } else if (claim.try !== undefined) return `${step} counts no tries, so it takes no --try`;
    if (step === "plan.backend" && claim.backend === undefined) return `plan.backend names the backend the plan chose: give it with --backend BACKEND`;
    if ((step === "blocked" || step === "failed") && !claim.note?.trim()) return `${step} says why: give the reason with --note TEXT`;
    return undefined;
  }
  if (target.kind === "setup") {
    if (!isSetupStep(step)) return `a backend's setup records only ${["setup.install", "setup.connect", "setup.ready"].join(", ")}, not ${step}`;
    return claim.try === undefined ? undefined : `${step} counts no tries, so it takes no --try`;
  }
  if (!isQuickStep(step)) return `inline work records only quick.checking and quick.done, not ${step}`;
  return claim.try === undefined ? undefined : `${step} counts no tries, so it takes no --try`;
}

/** `record` with `claim` applied at time `at`. The claim must have passed {@link claimRefusal} and its evidence. */
export function applyClaim(record: ProgressRecord, claim: StepClaim, at: string): ProgressRecord {
  const next: ProgressRecord = structuredClone(record);
  const { target, step } = claim;
  if (target.kind === "plan") {
    const plan = planIn(next, target.slug);
    const planStep = step as PlanStep;
    plan.step = planStep;
    const kind = tryKindOf(planStep);
    if (kind !== undefined && claim.try !== undefined) plan.tries[kind] = claim.try;
    if (planStep === "approved") plan.tries.review = 0;
    if (planStep === "proved" || planStep === "blocked" || planStep === "failed") plan.tries.attack = 0;
    if (claim.backend !== undefined && !plan.backends.includes(claim.backend)) plan.backends.push(claim.backend);
    if (claim.note !== undefined) plan.note = claim.note;
    else if (planStep !== "blocked" && planStep !== "failed") delete plan.note;
    plan.history.push({ step, at, ...claim.try === undefined ? {} : { try: claim.try }, ...claim.backend === undefined ? {} : { backend: claim.backend }, ...claim.note === undefined ? {} : { note: claim.note } });
    next.active = { kind: "plan", slug: target.slug };
  } else if (target.kind === "setup") {
    const entry = next.setup.find(setup => setup.backend === target.backend);
    if (entry === undefined) next.setup.push({ backend: target.backend, step: step as SetupStep, at });
    else Object.assign(entry, { step, at });
    next.active = { kind: "setup", backend: target.backend };
  } else if (step === "quick.done") {
    delete next.quick;
    if (next.active?.kind === "quick") delete next.active;
  } else {
    next.quick = { step: step as QuickStep, at, ...claim.note === undefined ? {} : { note: claim.note } };
    next.active = { kind: "quick" };
  }
  return next;
}

/** `record` with each of `slugs` among its plans, in that order after the plans it has; plans it has keep their place. */
export function declarePlans(record: ProgressRecord, slugs: readonly string[]): ProgressRecord {
  const next: ProgressRecord = structuredClone(record);
  for (const slug of slugs) planIn(next, slug);
  return next;
}

/** Another pdd-kit holds the record's lock for longer than a record takes. */
export class RecordBusy extends Error {}

const sleep = (ms: number) => new Promise(done => setTimeout(done, ms));
const staleLockMs = 30_000;

/** Runs `work` holding the record's lock, so two records never lose each other's step. */
async function holdingLock<T>(files: ContainedWrites, root: string, work: () => Promise<T>): Promise<T> {
  const lock = lockFile(root);
  const deadline = Date.now() + 10_000;
  for (;;) {
    if (await files.writeNew(lock, `${process.pid} ${Date.now()}\n`)) break;
    const taken = Number((await files.read(lock))?.text.split(" ")[1]);
    if (Number.isFinite(taken) && Date.now() - taken > staleLockMs) {
      await files.remove(lock);
      continue;
    }
    if (Date.now() > deadline) throw new RecordBusy(`another pdd-kit has held ${lock} for 10 seconds, so nothing was recorded: try again, or remove the file if no pdd-kit is running`);
    await sleep(50);
  }
  try {
    return await work();
  } finally {
    await files.remove(lock);
  }
}

/** Makes the state folder ignore itself in git, so nothing in it is ever committed. */
async function ensureIgnored(files: ContainedWrites, root: string): Promise<void> {
  await files.writeNew(ignoreFile(root), "*\n");
}

/**
 * Changes the project's record under its lock: `change` gets the current record and returns the new one, or a reason
 * it refuses, which leaves the file as it was. Returns what `change` returned.
 */
export async function changeProgress(root: string, change: (record: ProgressRecord) => Promise<ProgressRecord | { refused: string }>): Promise<ProgressRecord | { refused: string }> {
  const files = await containedFolder(root);
  try {
    await ensureIgnored(files, root);
    return await holdingLock(files, root, async () => {
      const found = await files.read(progressFile(root));
      const record = found === undefined ? emptyRecord() : parseRecord(found.text, progressFile(root));
      const result = await change(record);
      if (!("refused" in result)) await files.replace(progressFile(root), Buffer.from(`${JSON.stringify(result, null, 2)}\n`));
      return result;
    });
  } finally {
    files.close();
  }
}

/** Whether the project keeps a progress record: its state folder is there, as a folder and not a link. */
export async function keepsProgress(root: string): Promise<boolean> {
  return await lstat(stateFolder(root)).then(found => found.isDirectory(), () => false);
}

/** Writes `text` to `name` in the project's state folder, when the project keeps progress there. */
export async function writeState(root: string, name: string, text: string): Promise<boolean> {
  const files = await containedFolder(root);
  try {
    if (await files.kind(stateFolder(root)) !== "folder") return false;
    await files.replace(join(stateFolder(root), name), Buffer.from(text));
    return true;
  } finally {
    files.close();
  }
}
