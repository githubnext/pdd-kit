import { finishesMilestone, milestoneOf, milestones, stages, tryCaps, waitingOn, type PlanStep, type WaitingOn } from "./progress-rules.ts";
import type { PlanProgress, ProgressRecord, SetupProgress } from "./progress-record.ts";

/** A backend's name as people know it, such as Verus for verus; the id when no title is given. */
export type BackendTitles = Readonly<Record<string, string>>;

const titleOf = (titles: BackendTitles, backend: string) => titles[backend] ?? backend;

const tries = (plan: PlanProgress, kind: "review" | "attack") => `try ${plan.tries[kind]} of ${tryCaps[kind]}`;

/** What `plan`'s current step says, and what comes after it. Plain words: no stage, round or adversary. */
function planWords(plan: PlanProgress, step: PlanStep): { now: string; next?: string } {
  switch (step) {
    case "plan.intent": return { now: "Working out what it should do", next: "choose how to check it" };
    case "plan.backend": return { now: "Choosing how to check it", next: "write the contracts" };
    case "plan.spec": return { now: "Writing the contracts", next: "check them" };
    case "plan.check": return { now: "Checking the contracts", next: "reviewers check them" };
    case "plan.review": return { now: `Reviewers are checking the contracts (${tries(plan, "review")})`, next: "write the plan" };
    case "plan.write": return { now: "Writing the plan for you to read", next: "you check it says what you meant" };
    case "plan.intent-review": return { now: "Waiting for you: does the plan say what you meant?" };
    case "plan.ready": return { now: `Waiting for you: approve the plan to start proving (.pdd-kit/plans/${plan.slug}/plan.md)` };
    case "approved": return { now: "You approved the plan", next: "write the code and its proof" };
    case "prove.implement": return { now: "Writing the code and its proof", next: "try to break the proof" };
    case "prove.attack": return { now: `Trying to break the proof (${tries(plan, "attack")})`, next: "fix what it finds, or finish" };
    case "prove.repair": return { now: "Fixing what the last try found", next: "try to break it again" };
    case "proved": return { now: "Proved", next: "make the build and CI check the proof" };
    case "blocked": return { now: `Blocked: ${plan.note ?? "see the chat"}` };
    case "failed": return { now: `Couldn't prove it: ${plan.note ?? "see the chat"}` };
    case "ship.build": return { now: "Wiring the proof into the build", next: "add it to CI" };
    case "ship.ci": return { now: "Adding the proof to CI", next: "check that CI runs it" };
    case "ship.done": return { now: "Done: CI checks the proof" };
  }
}

function setupWords(setup: SetupProgress, titles: BackendTitles): string {
  const title = titleOf(titles, setup.backend);
  if (setup.step === "setup.install") return `Setting up ${title}: installing it`;
  if (setup.step === "setup.connect") return `Setting up ${title}: connecting it to the project`;
  return `${title} is set up`;
}

/** The plan the person is most likely looking at: the active one, else the one that moved last, else the first. */
export function focusPlan(record: ProgressRecord): PlanProgress | undefined {
  const active = record.active;
  if (active?.kind === "plan") return record.plans.find(plan => plan.slug === active.slug);
  const moved = record.plans.filter(plan => plan.history.length > 0);
  const lastAt = (plan: PlanProgress) => plan.history.at(-1)!.at;
  const last = moved.reduce<PlanProgress | undefined>((latest, plan) => latest === undefined || lastAt(plan) > lastAt(latest) ? plan : latest, undefined);
  return last ?? record.plans[0];
}

const ofPlans = (record: ProgressRecord, plan: PlanProgress) =>
  record.plans.length > 1 ? ` (${record.plans.indexOf(plan) + 1} of ${record.plans.length})` : "";

/** `text` cut to `width` characters, ending in an ellipsis when cut. */
function fit(text: string, width: number | undefined): string {
  if (width === undefined || width < 2 || [...text].length <= width) return text;
  return `${[...text].slice(0, width - 1).join("")}…`;
}

/** What starts every status line: the turnstile, logic's "proves", and PDD, so the line reads as PDD Kit's among an agent's statuses. */
export const linePrefix = "⊢ PDD";

/** Who the progress waits on now: the active entry's step decides. */
export function progressWaitingOn(record: ProgressRecord): WaitingOn {
  const active = record.active;
  if (active?.kind === "quick") return record.quick === undefined ? "nobody" : waitingOn(record.quick.step);
  if (active?.kind === "setup") {
    const setup = record.setup.find(entry => entry.backend === active.backend);
    return setup === undefined ? "nobody" : waitingOn(setup.step);
  }
  const plan = focusPlan(record);
  return plan?.step === undefined ? "nobody" : waitingOn(plan.step);
}

/** The progress as one status line, cut to `width` characters when given. */
export function progressLine(record: ProgressRecord, titles: BackendTitles = {}, width?: number): string {
  const active = record.active;
  if (active?.kind === "quick" && record.quick !== undefined) return fit(`${linePrefix} · quick check · ${record.quick.note ?? "checking"}`, width);
  if (active?.kind === "setup") {
    const setup = record.setup.find(entry => entry.backend === active.backend);
    if (setup !== undefined) return fit(`${linePrefix} · ${setupWords(setup, titles)}`, width);
  }
  const plan = focusPlan(record);
  if (plan === undefined) return fit(`${linePrefix} · No verification in progress`, width);
  const head = `${linePrefix} ${plan.slug}${ofPlans(record, plan)} ${progressBar(plan.step)}`;
  if (plan.step === undefined) return fit(`${head} · Not started`, width);
  const words = planWords(plan, plan.step);
  return fit(`${head} · ${words.now}${words.next === undefined ? "" : ` · Next: ${words.next}`}`, width);
}

export type Mark = "✓" | "●" | "○" | "✗";

function milestoneMarks(step: PlanStep | undefined): Mark[] {
  if (step === undefined) return milestones.map(() => "○");
  const at = milestoneOf(step);
  return milestones.map((_, index) => {
    if (index < at) return "✓";
    if (index > at) return "○";
    if (finishesMilestone(step)) return "✓";
    return step === "blocked" || step === "failed" ? "✗" : "●";
  });
}

/**
 * How far a plan is, from 0 to 100: each of its eight milestones counts the same, and the one it is on counts half
 * done until its last step. Tries don't move it.
 */
export function progressPercent(step: PlanStep | undefined): number {
  if (step === undefined) return 0;
  const done = milestoneOf(step) + (finishesMilestone(step) ? 1 : 0.5);
  return Math.round((done / milestones.length) * 100);
}

const barCells = 12;

/** A plan's progress as a bar of twelve cells and its percentage, as `▓▓▓▓░░░░░░░░ 31%`, with ✗ when it is blocked or failed. */
export function progressBar(step: PlanStep | undefined): string {
  const percent = progressPercent(step);
  const filled = Math.round((percent / 100) * barCells);
  const stopped = step === "blocked" || step === "failed" ? " ✗" : "";
  return `${"▓".repeat(filled)}${"░".repeat(barCells - filled)}${stopped} ${percent}%`;
}

/** What a panel's title says after PDD Kit: the plan, of how many, and how far it is; or the inline or setup work. */
export function progressTitle(record: ProgressRecord): string | undefined {
  if (record.active?.kind === "quick" && record.quick !== undefined) return "Quick check";
  const plan = focusPlan(record);
  if (plan !== undefined) return `${plan.slug}${ofPlans(record, plan)} · ${progressPercent(plan.step)}%`;
  return record.setup.length > 0 ? "Setup" : undefined;
}

/** A plan's milestones as one mark each, and the milestone it is on of how many, as `✓✓●○○○○○ 3/8`. */
export function progressStrip(step: PlanStep | undefined): string {
  const at = step === undefined ? 0 : milestoneOf(step) + 1;
  return `${milestoneMarks(step).join("")} ${at}/${milestones.length}`;
}

/** One step of a group: its mark, its label, and its tries while it counts them. */
export interface ProgressItem { mark: Mark; label: string; tries?: string }

/**
 * One stage of the checklist: Set up, Plan, Prove or Ship (or the inline Quick check), its mark, its items, and how
 * many of them are done of how many. Set up and Quick check count nothing.
 */
export interface ProgressGroup { label: string; mark: Mark; items: ProgressItem[]; done?: number; total?: number }

/** A stage's mark from its items': ✗ when one stopped, ✓ when all are done, ○ when none started, else ●. */
function stageMark(items: readonly ProgressItem[]): Mark {
  if (items.some(item => item.mark === "✗")) return "✗";
  if (items.every(item => item.mark === "✓")) return "✓";
  if (items.every(item => item.mark === "○")) return "○";
  return "●";
}

/** The progress as stages: the backends' setup, then the focused plan's Plan, Prove and Ship, each with its steps. */
export function progressGroups(record: ProgressRecord, titles: BackendTitles = {}): ProgressGroup[] {
  const setupItems: ProgressItem[] = record.setup.map(entry => entry.step === "setup.ready"
    ? { mark: "✓", label: titleOf(titles, entry.backend) }
    : { mark: "●", label: setupWords(entry, titles).replace(/^Setting up /, "") });
  const setup: ProgressGroup[] = setupItems.length === 0 ? [] : [{ label: "Set up", mark: stageMark(setupItems), items: setupItems }];
  if (record.active?.kind === "quick" && record.quick !== undefined) return [...setup, { label: "Quick check", mark: "●", items: [{ mark: "●", label: record.quick.note ?? "Checking" }] }];
  const plan = focusPlan(record);
  if (plan === undefined) return setup;
  const marks = milestoneMarks(plan.step);
  const counting = plan.step === "plan.review" ? "review" : plan.step === "prove.attack" ? "attack" : undefined;
  return [...setup, ...stages.map(stage => {
    const items: ProgressItem[] = milestones.flatMap((milestone, index) => milestone.stage !== stage ? [] : [{
      mark: marks[index]!, label: milestone.label,
      ...marks[index] === "●" && counting !== undefined ? { tries: tries(plan, counting) } : {},
    }]);
    return { label: stage, mark: stageMark(items), items, done: items.filter(item => item.mark === "✓").length, total: items.length };
  })];
}

/** The progress as text: the plan's title, then each stage with its count and its steps indented below it. */
export function progressChecklist(record: ProgressRecord, titles: BackendTitles = {}): string[] {
  const groups = progressGroups(record, titles);
  if (groups.length === 0) return [];
  const plan = focusPlan(record);
  const quick = record.active?.kind === "quick" && record.quick !== undefined;
  const title = quick ? "Quick check" : plan === undefined ? "Setup"
    : record.plans.length > 1 ? `${plan.slug}, plan ${record.plans.indexOf(plan) + 1} of ${record.plans.length}` : plan.slug;
  return [title, ...groups.flatMap(group => [
    `${group.mark} ${group.label}${group.total === undefined ? "" : ` (${group.done} of ${group.total})`}`,
    ...group.items.map(item => `    ${item.mark} ${item.label}${item.tries === undefined ? "" : ` (${item.tries})`}`),
  ])];
}
