import { dirname, join, posix } from "node:path";

import { containedFolder } from "../backends/contained-writes.ts";
import { leanBase } from "../backends/lemmascript/lean-modules.ts";
import { isTypeScript } from "../backends/lemmascript/unit.ts";
import { gateBackends, trustGateFolderOf, trustGateState, type GateBackend } from "../backends/trust-kit/file.ts";
import { checkPlan } from "../plans/plan-check.ts";
import { printedPath } from "../workflows/lib/printed-path.ts";
import { shownPath } from "../workflows/lib/repository-paths.ts";
import { planFormalLinks, planStatus } from "../plans/plan-shape.ts";
import { linkedFiles } from "../plans/plan-tests.ts";
import { planVerdict } from "../plans/plan-verdict-rules.ts";
import { planFile, readProjectFile, type PlanProgress, type ProgressRecord, type StepClaim } from "./progress-record.ts";
import { crateBoundary, inFingerprint, readReceipt, stemOf, unboundFilesIn, unboundReason, worktreeState } from "./receipts.ts";
import { allCovered, checkedConfig, currentProof, evidenceNeeded, proofToolOf, receiptCause, receiptProblem, sourceCovers } from "./step-rules.ts";

/** The text of the project's file `path`, read never through a link (see readProjectFile); undefined when it can't be. */
const readText = (root: string, path: string) => readProjectFile(root, path).catch(() => undefined);

async function readyRefusal(root: string, slug: string, signal?: AbortSignal): Promise<string | undefined> {
  const planPath = planFile(root, slug);
  const shown = shownPath(root, planPath);
  const plan = await readText(root, planPath);
  if (plan === undefined) return `there is no ${shown} to approve: write the plan with create-plan-artifact first`;
  const check = await checkPlan(plan, signal, { tests: { repo: root, planDir: dirname(planPath), planPath } });
  const verdict = planVerdict(check.misses.length, check.shape.length, check.unread.length, check.untested === undefined);
  if (verdict !== "passes") return `${shown} doesn't pass its check (${verdict === "fails" ? "it has problems to fix" : "some of it couldn't be read"}): run pdd-kit tool plan check ${shown}, fix what it names, then record plan.ready again`;
  if (planStatus(plan) !== "ready to prove") return `${shown} doesn't start with "Status: ready to prove", which pdd-plan writes once both reviewers approve and the plan check passes`;
  return undefined;
}

async function provedFiles(root: string, slug: string, signal?: AbortSignal): Promise<{ files: string[] } | { refused: string }> {
  const planPath = planFile(root, slug);
  const shown = shownPath(root, planPath);
  const plan = await readText(root, planPath);
  if (plan === undefined) return { refused: `pdd-kit can't read ${shown}, whose formal specs link the files the proof is of` };
  const files = await linkedFiles(planFormalLinks(plan), { repo: root, planDir: dirname(planPath) }, signal);
  if (files === undefined) return { refused: `pdd-kit can't list the project's files to find the ones ${shown}'s formal specs link` };
  if ("missing" in files) return { refused: `a formal spec in ${shown} links a file pdd-kit can't find in the project: ${printedPath(files.missing)}` };
  if (files.length === 0) return { refused: `${shown}'s formal specs link no file of the project, so pdd-kit can't tell which files the proof ran on: link each file the plan proves` };
  return { files };
}

/** Like the TLA+ prove command, require every *.cfg directly in each linked model folder with its sibling module. */
async function proofInputs(root: string, linked: string[], signal?: AbortSignal): Promise<{ files: string[] } | { refused: string }> {
  const models = linked.filter(file => file.endsWith(".tla") || file.endsWith(".cfg"));
  if (models.length === 0) return { files: linked };
  const files = linked.filter(file => !models.includes(file));
  const project = await containedFolder(root);
  try {
    for (const dir of new Set(models.map(file => posix.dirname(file)))) {
      const entries = await project.list(join(root, dir)).catch(() => undefined);
      const configs = (entries ?? []).filter(entry => entry.name.endsWith(".cfg")).map(entry => posix.join(dir, entry.name));
      if (configs.length === 0) return { refused: `no TLC configuration in ${printedPath(dir)} shows the model checked` };
      for (const config of configs) {
        const spec = `${stemOf(config)}.tla`;
        if (!await inFingerprint(root, [config, spec], signal)) return { refused: `TLC needs both ${printedPath(spec)} and ${printedPath(config)} among the files whose fingerprint shows a run current` };
        files.push(config);
      }
    }
    return { files };
  } finally {
    project.close();
  }
}

/** Why the project can't keep a receipt, and the fix, loaded only here, so no status line or hook reads the mounts. */
const receiptsRefused = async (root: string) => (await import("../windows-drive.ts")).receiptsRefusedBecause(root);

/**
 * Why the plan's proof isn't shown to hold now: a backend's last proof run failed, or ran on other files, or the passing
 * runs together weren't given every file the plan proves to check.
 */
async function provedRefusal(root: string, plan: PlanProgress | undefined, signal: AbortSignal | undefined, refusedReceipts: typeof receiptsRefused): Promise<string | undefined> {
  const backends = plan?.backends ?? [];
  if (plan === undefined || backends.length === 0) return `pdd-kit doesn't know which backend proves this plan: record plan.backend --backend BACKEND first`;
  // The files as they are now, recomputed for this claim: a run shows them proved only when it ran on these.
  const now = await worktreeState(root, signal);
  if (now === undefined) return `pdd-kit can't read the project's files through git, so it can't tell that a proof ran on them as they are: proved needs the project in a git repository`;
  const unboundOf = unboundFilesIn(root, signal);
  const runs = await Promise.all(backends.map(async backend => {
    const tool = proofToolOf(backend);
    const recorded = (await readReceipt(root, backend, tool))?.runs ?? [];
    const current = recorded.filter(run => Number.isSafeInteger(run.exitCode) && currentProof(run.exitCode, run.worktree ?? "", now));
    // A run shows its unit proven only while the fingerprint reads every file of it, as when its receipt was written.
    // One that passed without a fingerprint shows nothing, but the files it couldn't bind are the reason to give.
    const passedUnread = recorded.filter(run => run.exitCode === 0 && run.worktree === undefined && run.targets.length > 0);
    const unbound = await Promise.all([...current, ...passedUnread].map(run => unboundOf(backend, run.targets).catch((error: unknown) => {
      if (signal?.aborted) throw error;
      return undefined;
    })));
    const unread = [...new Set(unbound.flatMap(files => files ?? []))].sort();
    return { backend, command: `pdd-kit tool ${backend} ${tool}`, recorded, current: current.filter((_, at) => unbound[at]?.length === 0), unread };
  }));
  const proved = await provedFiles(root, plan.slug, signal);
  // A run is shown current only on files the fingerprint reads: one git ignores, or a link, could change unseen.
  if ("files" in proved) {
    const unread = (await Promise.all(proved.files.map(async file => await inFingerprint(root, [file], signal) ? [] : [file]))).flat();
    if (unread.length > 0) return `${unread.map(printedPath).join(", ")} ${unread.length === 1 ? "isn't" : "aren't"} among the files whose fingerprint shows a run current (git ignores ${unread.length === 1 ? "it, or it is a link" : "them, or they are links"}), so no run on ${unread.length === 1 ? "it" : "them"} can be shown to hold now: let git read ${unread.length === 1 ? "it" : "them"} as ${unread.length === 1 ? "a file" : "files"} of the project`;
  }
  const inputs = "files" in proved && backends.includes("tla") ? await proofInputs(root, proved.files, signal) : proved;
  const files = "files" in inputs ? inputs.files : [];
  const checked: string[] = [];
  const contributing: string[] = [];
  for (const { backend, current } of runs) {
    if (backend === "tla") {
      const configs = new Set(current.map(({ targets }) => {
        const [spec, config] = targets;
        if (targets.length !== 2 || !spec || !config || spec.folder || config.folder) return "";
        return checkedConfig(spec.path, config.path, stemOf(spec.path));
      }));
      const covered = files.filter(file => configs.has(file));
      if (covered.length > 0) contributing.push(backend);
      checked.push(...covered);
      continue;
    }
    const targets = current.flatMap(run => run.targets);
    const modules = new Map<string, string>();
    if (backend === "lemmascript" && files.some(file => file.endsWith(".lean"))) {
      for (const { path, folder } of targets) {
        if (folder || !isTypeScript(path) || modules.has(path)) continue;
        const text = await readText(root, join(root, path));
        if (text === undefined) continue;
        const { dir, name } = leanBase(path, text);
        modules.set(path, dir === "." ? name : `${dir}/${name}`);
      }
    }
    const covered: string[] = [];
    for (const file of files) {
      const crate = backend === "verus" && file.endsWith(".rs") ? await crateBoundary(root, posix.dirname(file)) : "";
      if (targets.some(({ path, folder }) => sourceCovers(backend, path, folder, folder ? "" : stemOf(path), file, crate, modules.get(path) ?? ""))) covered.push(file);
    }
    if (covered.length > 0) contributing.push(backend);
    checked.push(...covered);
  }
  const complete = allCovered(files, checked) && allCovered(backends, contributing);
  for (const { command, recorded, current, unread } of runs) {
    const passed = recorded.some(run => run.exitCode === 0);
    const exitCode = passed ? 0 : recorded[0]?.exitCode ?? 0;
    if (!Number.isSafeInteger(exitCode)) return `the recorded exit code for ${command} isn't a safe integer`;
    const found = receiptProblem(recorded.length > 0, exitCode, current.length > 0, complete);
    if (found === "uncovered" && "refused" in inputs) return inputs.refused;
    const unkept = found === "" ? undefined : await refusedReceipts(root);
    const problem = receiptCause(found, unkept === undefined);
    if (problem === "unwritable") return `there is no receipt of a passing run of ${command} on the files as they are now, and none can be written here. ${unkept!.trimEnd().replace(/\.$/, "")}. Then run it again there, and finish independent review before recording proved`;
    if (problem === "none") return `no run of ${command} is recorded for this project: run it and finish independent review before recording proved`;
    if (problem === "failed") return `the last run of ${command} failed (exit ${recorded[0]!.exitCode}): fix what it named and run it again`;
    if (problem === "stale" && unread.length > 0) {
      const { why, fix } = unboundReason(unread);
      return `${command} passed, but ${why}: ${fix.charAt(0).toLowerCase()}${fix.slice(1)}`;
    }
    if (problem === "stale") return `the project's files changed since ${command} last passed: run it again and finish independent review before recording proved`;
    if (problem === "uncovered") {
      const uncovered = files.filter(file => !checked.includes(file));
      if (uncovered.length > 0) return `proved needs a passing run of ${runs.map(run => run.command).join(" or ")} covering: ${uncovered.map(printedPath).join(", ")}`;
      const missing = runs.filter(run => !contributing.includes(run.backend));
      return `proved needs a current passing run covering a file of this plan from each of: ${missing.map(run => run.command).join(", ")}`;
    }
  }
  return undefined;
}

const isGateBackend = (backend: string): backend is GateBackend => (gateBackends as readonly string[]).includes(backend);

/** Why the project's CI doesn't check the plan's proof yet: a backend's trust gate isn't the one this pdd-kit writes. */
async function shippedRefusal(root: string, plan: PlanProgress | undefined): Promise<string | undefined> {
  for (const backend of (plan?.backends ?? []).filter(isGateBackend)) {
    const gate = await trustGateState(trustGateFolderOf(root), backend);
    if (gate.state !== "current") return `the project's trust gate for ${backend} is ${gate.state}: run pdd-kit tool ${backend} trust-gate --check for what to do`;
  }
  return undefined;
}

/** Why the backend isn't shown to be set up: its ready check hasn't passed through pdd-kit. */
async function setUpRefusal(root: string, backend: string): Promise<string | undefined> {
  // A ready check is given no targets, so its receipt keeps its last run; it is about the tools, not the project's files,
  // so any files it ran on count.
  const last = (await readReceipt(root, backend, "ready"))?.runs[0];
  const problem = receiptProblem(last !== undefined, last?.exitCode ?? 0, true, true);
  if (problem === "none") return `no ready check of ${backend} is recorded for this project: run pdd-kit tool ${backend} ready, and record setup.ready once it passes`;
  if (problem === "failed") return `${backend}'s last ready check failed (exit ${last!.exitCode}): run the install steps pdd-kit tool ${backend} knowledge prints, then pdd-kit tool ${backend} ready again`;
  return undefined;
}

/**
 * Why the project's own files contradict `claim`, or undefined when they back it (or it needs no evidence): which
 * evidence a step needs is step-rules.ts's evidenceNeeded. `refusedReceipts` says why the project can't keep a receipt.
 */
export async function evidenceRefusal(root: string, record: ProgressRecord, claim: StepClaim, signal?: AbortSignal, refusedReceipts = receiptsRefused): Promise<string | undefined> {
  const { target, step } = claim;
  const needed = evidenceNeeded(target.kind, step);
  if (needed === "setup-ready" && target.kind === "setup") return await setUpRefusal(root, target.backend);
  if (target.kind !== "plan") return undefined;
  const plan = record.plans.find(entry => entry.slug === target.slug);
  if (needed === "plan-ready") return await readyRefusal(root, target.slug, signal);
  if (needed === "proved") return await provedRefusal(root, plan, signal, refusedReceipts);
  if (needed === "shipped") return await shippedRefusal(root, plan);
  return undefined;
}
