import { join, relative } from "node:path";

import { gateBackends, trustGateState, type GateBackend } from "../backends/trust-kit/file.ts";
import { checkPlan } from "../plans/plan-check.ts";
import { planVerdict } from "../plans/plan-verdict-rules.ts";
import { readProjectFile, type PlanProgress, type ProgressRecord, type StepClaim } from "./progress-record.ts";
import { proofToolOf, readReceipt, worktreeState } from "./receipts.ts";
import { evidenceNeeded, receiptProblem } from "./step-rules.ts";

export const planFolder = (root: string, slug: string) => join(root, ".pdd-kit", "plans", slug);

/** The text of the project's file `path`, read never through a link (see readProjectFile); undefined when it can't be. */
const readText = (root: string, path: string) => readProjectFile(root, path).catch(() => undefined);

const firstLine = (text: string) => text.replace(/\r\n?/g, "\n").split("\n").find(line => line.trim() !== "")?.trim();

/** Why the plan isn't ready to prove: its check doesn't pass, or decisions.md doesn't say it is ready. */
async function readyRefusal(root: string, slug: string, signal?: AbortSignal): Promise<string | undefined> {
  const folder = planFolder(root, slug);
  const planPath = join(folder, "plan.md");
  const shown = relative(root, planPath);
  const plan = await readText(root, planPath);
  if (plan === undefined) return `there is no ${shown} to approve: write the plan with create-plan-artifact first`;
  const check = await checkPlan(plan, signal, { tests: { repo: root, planDir: folder } });
  const verdict = planVerdict(check.misses.length, check.shape.length, check.unread.length, check.untested === undefined);
  if (verdict !== "passes") return `${shown} doesn't pass its check (${verdict === "fails" ? "it has problems to fix" : "some of it couldn't be read"}): run pdd-kit tool plan check ${shown}, fix what it names, then record plan.ready again`;
  const decisions = await readText(root, join(folder, "decisions.md"));
  const status = decisions === undefined ? undefined : firstLine(decisions);
  if (!/^Status:\s*ready to prove\.?$/i.test(status ?? "")) return `${relative(root, join(folder, "decisions.md"))} doesn't start with "Status: ready to prove", which pdd-plan writes once both reviewers approve and the plan check passes`;
  return undefined;
}

/** Why the plan's proof isn't shown to hold now: a backend's last proof run failed, or ran on other files. */
async function provedRefusal(root: string, plan: PlanProgress | undefined, signal?: AbortSignal): Promise<string | undefined> {
  const backends = plan?.backends ?? [];
  if (backends.length === 0) return `pdd-kit doesn't know which backend proves this plan: record plan.backend --backend BACKEND first`;
  const now = await worktreeState(root, signal);
  if (now === undefined) return `pdd-kit can't read the project's files through git, so it can't tell that a proof ran on them as they are: proved needs the project in a git repository`;
  for (const backend of backends) {
    const tool = proofToolOf(backend);
    const receipt = await readReceipt(root, backend, tool);
    const command = `pdd-kit tool ${backend} ${tool}`;
    const problem = receiptProblem(receipt !== undefined, receipt?.exitCode ?? 0, receipt?.worktree === now, true);
    if (problem === "none") return `no run of ${command} is recorded for this project: run it, and record proved once it passes`;
    if (problem === "failed") return `the last run of ${command} failed (exit ${receipt!.exitCode}): fix what it named and run it again`;
    if (problem === "stale") return `the project's files changed since ${command} last passed: run it again, and record proved once it passes`;
  }
  return undefined;
}

const isGateBackend = (backend: string): backend is GateBackend => (gateBackends as readonly string[]).includes(backend);

/** Why the project's CI doesn't check the plan's proof yet: a backend's trust gate isn't the one this pdd-kit writes. */
async function shippedRefusal(root: string, plan: PlanProgress | undefined): Promise<string | undefined> {
  for (const backend of (plan?.backends ?? []).filter(isGateBackend)) {
    const gate = await trustGateState(root, backend);
    if (gate.state !== "current") return `the project's trust gate for ${backend} is ${gate.state}: run pdd-kit tool ${backend} trust-gate --check for what to do`;
  }
  return undefined;
}

/** Why the backend isn't shown to be set up: its ready check hasn't passed through pdd-kit. */
async function setUpRefusal(root: string, backend: string): Promise<string | undefined> {
  const receipt = await readReceipt(root, backend, "ready");
  // A ready check is about the tools, not the project's files, so any files it ran on count.
  const problem = receiptProblem(receipt !== undefined, receipt?.exitCode ?? 0, true, true);
  if (problem === "none") return `no ready check of ${backend} is recorded for this project: run pdd-kit tool ${backend} ready, and record setup.ready once it passes`;
  if (problem === "failed") return `${backend}'s last ready check failed (exit ${receipt!.exitCode}): run the install steps pdd-kit tool ${backend} knowledge prints, then pdd-kit tool ${backend} ready again`;
  return undefined;
}

/**
 * Why the project's own files contradict `claim`, or undefined when they back it (or it needs no evidence): which
 * evidence a step needs is step-rules.ts's evidenceNeeded.
 */
export async function evidenceRefusal(root: string, record: ProgressRecord, claim: StepClaim, signal?: AbortSignal): Promise<string | undefined> {
  const { target, step } = claim;
  const needed = evidenceNeeded(target.kind, step);
  if (needed === "setup-ready" && target.kind === "setup") return await setUpRefusal(root, target.backend);
  if (target.kind !== "plan") return undefined;
  const plan = record.plans.find(entry => entry.slug === target.slug);
  if (needed === "plan-ready") return await readyRefusal(root, target.slug, signal);
  if (needed === "proved") return await provedRefusal(root, plan, signal);
  if (needed === "shipped") return await shippedRefusal(root, plan);
  return undefined;
}
