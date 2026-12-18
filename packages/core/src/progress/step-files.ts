/**
 * The files a checklist step produced, and whether its evidence holds now, so a step's preview shows the work itself
 * rather than only when it was recorded. Each step's files follow where pdd-plan, pdd-prove and pdd-ship write them:
 * the plan and research pair, the unit's source with its contracts and the files beside it, and the trust gate in CI.
 */
import { dirname, join, posix } from "node:path";

import { containedFolder } from "../backends/contained-writes.ts";
import { leavesFolder } from "../leaves-folder.ts";
import { planFormalLinks } from "../plans/plan-shape.ts";
import { linkedFiles } from "../plans/plan-tests.ts";
import { pathFrom } from "../workflows/lib/repository-paths.ts";
import { evidenceRefusal } from "./evidence.ts";
import { planFile, readProgress, readProjectFile, type ProgressRecord, type StepClaim } from "./progress-record.ts";
import { headingAnchors } from "./file-view.ts";
import type { Openable } from "./render.ts";

/** One file a step produced or reads: its path from the project's top, the section it points into, and what it holds. */
export interface StepFile { path: string; anchor?: string; label: string; exists: boolean }

/** Whether the step's evidence holds on the project as it is now, in a sentence. */
export interface StepEvidence { holds: boolean; text: string }

/** What a step's preview shows of the project: its files, and its evidence when the step has some to check. */
export interface StepFiles { files: StepFile[]; evidence?: StepEvidence }

const researchFile = (root: string, key: string) => join(root, "research", `${key}.md`);
const projectPath = (root: string, path: string): string => pathFrom(root, path);

/** The relative links of a Markdown file that lead to project files other than plans and research, from its own folder. */
export function sourceLinks(markdown: string, fromFolder: string): string[] {
  const links = [...markdown.matchAll(/\]\(([^)\s]+)\)/g)].map(match => match[1]!.split("#")[0]!).filter(target => target !== "" && !/^[a-z][a-z0-9+.-]*:/i.test(target) && !target.startsWith("/") && !target.endsWith(".md"));
  const resolved = links.map(target => posix.normalize(posix.join(fromFolder, decodeURIComponent(target))));
  return [...new Set(resolved.filter(path => !leavesFolder(path) && !/^(plans|research)\//.test(path)))];
}

/** A file named for `source`: the source's name without its extension, then a dot, as `refunds.test.ts` or `refunds.def.lean` for `refunds.ts`. */
export const namedFor = (source: string, name: string) => {
  const stem = posix.basename(source).replace(/\.[^.]+$/, "");
  return name !== posix.basename(source) && name.startsWith(`${stem}.`);
};

/** A file that proves the code, as opposed to one that states or checks its contract: `*.proof.*`, but not a test's proof. */
export const provesCode = (path: string) => /\.proof\.[^./]+$/.test(path) && !/\.test\.proof\.[^./]+$/.test(path);

const besideKinds: readonly [RegExp, string][] = [
  [/\.test\.[^./]+$/, "SPOTs: exact answers the contracts must imply"],
  [/\.test\.proof\.[^./]+$/, "Proofs that the SPOTs follow from the contracts"],
  [/\.spec\.[^./]+$/, "Spec helpers"],
  [/\.proof\.[^./]+$/, "Proof"],
  [/\.(?:types|def)\.lean$/, "Generated from the source, never edited"],
];

/** What a file beside the source holds, from its name, and its place in the list. */
export function besideKind(path: string): { label: string; order: number } {
  const at = besideKinds.findIndex(([pattern]) => pattern.test(path));
  return at < 0 ? { label: "Beside the source", order: besideKinds.length } : { label: besideKinds[at]![1], order: at };
}

const byKind = (paths: readonly string[]) => [...paths].sort((a, b) => besideKind(a).order - besideKind(b).order || (a < b ? -1 : a > b ? 1 : 0));

interface Unit { sources: string[]; beside: string[] }

/** The unit the plan specifies: the source files its plan links, and the files named for them beside them. */
async function unitOf(root: string, plan: string | undefined, planPath: string, signal?: AbortSignal): Promise<Unit> {
  if (plan === undefined) return { sources: [], beside: [] };
  const planFolder = projectPath(root, dirname(planPath));
  const formal = await linkedFiles(planFormalLinks(plan), { repo: root, planDir: dirname(planPath), planPath }, signal).catch(() => undefined);
  const sources = [...new Set([...sourceLinks(plan, planFolder), ...Array.isArray(formal) ? formal : []])];
  const files = await containedFolder(root);
  try {
    const found: string[] = [];
    for (const source of sources) if (await files.kind(join(root, source)) === "file") found.push(source);
    const beside: string[] = [];
    for (const source of found) {
      const folder = posix.dirname(source);
      const entries = await files.list(join(root, folder)) ?? [];
      for (const entry of entries) {
        const path = folder === "." ? entry.name : `${folder}/${entry.name}`;
        if (entry.kind === "file" && namedFor(source, entry.name) && !found.includes(path) && !beside.includes(path)) beside.push(path);
      }
    }
    return { sources: found, beside };
  } finally {
    files.close();
  }
}

async function present(root: string, paths: readonly string[]): Promise<string[]> {
  const files = await containedFolder(root);
  try {
    const found: string[] = [];
    for (const path of paths) if (await files.kind(join(root, path)) === "file") found.push(path);
    return found;
  } finally {
    files.close();
  }
}

/** The files of `folder` (from the project's top) whose text `keep` accepts, sorted by name. */
async function filesIn(root: string, folder: string, keep: (text: string) => boolean = () => true): Promise<string[]> {
  const files = await containedFolder(root);
  try {
    const entries = await files.list(join(root, folder)) ?? [];
    const kept: string[] = [];
    for (const entry of entries) {
      if (entry.kind !== "file") continue;
      const path = `${folder}/${entry.name}`;
      const read = await files.read(join(root, path)).catch(() => undefined);
      if (read !== undefined && keep(read.text)) kept.push(path);
    }
    return kept;
  } finally {
    files.close();
  }
}

async function evidenceOf(root: string, record: ProgressRecord, claim: StepClaim, holds: string, signal?: AbortSignal): Promise<StepEvidence> {
  const refusal = await evidenceRefusal(root, record, claim, signal).catch((error: unknown) => `pdd-kit couldn't check: ${(error as Error).message}`);
  return refusal === undefined ? { holds: true, text: holds } : { holds: false, text: refusal.charAt(0).toUpperCase() + refusal.slice(1) };
}

/** What the step `open` opens shows of the project, or undefined for an answered question, which shows its own words. */
export async function stepFiles(root: string, open: Openable, signal?: AbortSignal): Promise<StepFiles | undefined> {
  if (open.kind !== "step") return undefined;
  const record = await readProgress(root).catch(() => undefined);
  if (record === undefined) return undefined;
  const setup = /^setup:(.+)$/.exec(open.key)?.[1];
  if (setup !== undefined) return { files: [], evidence: await evidenceOf(root, record, { target: { kind: "setup", backend: setup }, step: "setup.ready" }, `${setup}'s ready check passed`, signal) };
  const planKey = /^plan:(.+):(\d+)$/.exec(open.key);
  if (planKey === null) return undefined;
  const [, slug, at] = planKey as unknown as [string, string, string];
  const milestone = Number(at);
  const planPath = planFile(root, slug);
  const researchPath = researchFile(root, slug);
  const plan = await readProjectFile(root, planPath).catch(() => undefined);
  const research = await readProjectFile(root, researchPath).catch(() => undefined);
  const planAnchors = plan === undefined ? new Set<string>() : headingAnchors(plan);
  const researchAnchors = research === undefined ? new Set<string>() : headingAnchors(research);
  const planShown = projectPath(root, planPath);
  const researchShown = projectPath(root, researchPath);
  const planAt = (label: string, anchor?: string): StepFile => ({ path: planShown, ...anchor !== undefined && planAnchors.has(anchor) ? { anchor } : {}, label, exists: plan !== undefined });
  const researchAt = (label: string, anchor?: string): StepFile => ({ path: researchShown, ...anchor !== undefined && researchAnchors.has(anchor) ? { anchor } : {}, label, exists: research !== undefined });
  const file = (path: string, label: string): StepFile => ({ path, label, exists: true });
  const target = { kind: "plan" as const, slug };
  const unit = milestone === 1 || milestone === 5 || milestone === 6 ? await unitOf(root, plan, planPath, signal) : { sources: [], beside: [] };
  const contractFiles = [...unit.sources.map(path => file(path, "Source with its contracts")), ...byKind(unit.beside.filter(path => !provesCode(path))).map(path => file(path, besideKind(path).label))];
  const proofFiles = unit.beside.filter(provesCode).map(path => file(path, besideKind(path).label));
  const proved = () => evidenceOf(root, record, { target, step: "proved" }, "The proof passed on the files as they are now", signal);
  switch (milestone) {
    case 0:
      return { files: [planAt("Decisions and assumptions", "decisions"), researchAt("Observations and the backend chosen", researchAnchors.has("proof-strategy") ? "proof-strategy" : "observations")] };
    case 1:
      return { files: contractFiles.length > 0 ? [...contractFiles, ...planAnchors.has("formal-spec") ? [planAt("The contracts as the plan quotes them", "formal-spec")] : []] : [planAt("Links the source once its contracts are written")] };
    case 2:
      return { files: [researchAt("Reviewers' verdicts", researchAnchors.has("review") ? "review" : "proof-strategy"), planAt("Decisions", "decisions")] };
    case 3: {
      const indexes = await present(root, [posix.join(posix.dirname(planShown), "__plan__.md"), posix.join(posix.dirname(researchShown), "__research__.md")]);
      return { files: [planAt("The plan for you to read"), researchAt("Evidence and proof strategy", "proof-strategy"), ...indexes.map(path => file(path, "Module index"))] };
    }
    case 4:
      return {
        files: [planAt(plan === undefined ? "The plan" : `The plan, ${/^Status:[ \t]*(.+)$/m.exec(plan)?.[1]?.trim() ?? "with no status line"}`)],
        evidence: await evidenceOf(root, record, { target, step: "plan.ready" }, "The plan passes its check and is ready to prove", signal),
      };
    case 5:
      return { files: [...contractFiles.filter(entry => unit.sources.includes(entry.path)), ...proofFiles], evidence: await proved() };
    case 6:
      return { files: [researchAt("Attacks and what they found", researchAnchors.has("attacks") ? "attacks" : "proof-strategy"), ...proofFiles], evidence: await proved() };
    case 7: {
      const gate = await filesIn(root, ".github/pdd-kit");
      const workflows = await filesIn(root, ".github/workflows", text => text.includes("pdd-kit"));
      return {
        files: [...gate.map(path => file(path, "Trust gate")), ...workflows.map(path => file(path, "CI workflow"))],
        evidence: await evidenceOf(root, record, { target, step: "ship.done" }, "CI's trust gate is current", signal),
      };
    }
    default:
      return undefined;
  }
}
