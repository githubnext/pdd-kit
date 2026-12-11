/**
 * The progress rules: the steps a verification run goes through, which step may follow which, how many tries a step
 * may take, and what each step is waiting on. Only rules: progress-record.ts reads and writes the record, evidence.ts
 * checks a step's evidence and render.ts words it.
 */

export const planSteps = ["plan.intent", "plan.backend", "plan.spec", "plan.check", "plan.review", "plan.write", "plan.intent-review", "plan.ready"] as const;
export const proveSteps = ["prove.implement", "prove.attack", "prove.repair"] as const;
export const resultSteps = ["proved", "blocked", "failed"] as const;
export const shipSteps = ["ship.build", "ship.ci", "ship.done"] as const;
export const setupSteps = ["setup.install", "setup.connect", "setup.ready"] as const;
export const quickSteps = ["quick.checking", "quick.done"] as const;

export type PlanStep = (typeof planSteps)[number] | "approved" | (typeof proveSteps)[number] | (typeof resultSteps)[number] | (typeof shipSteps)[number];
export type SetupStep = (typeof setupSteps)[number];
export type QuickStep = (typeof quickSteps)[number];
export type Step = PlanStep | SetupStep | QuickStep;

/** Who the run is waiting on at a step. Derived from the step, never claimed. */
export type WaitingOn = "agent" | "reviewers" | "attackers" | "you" | "tools" | "nobody";

/** The tries a step may take before the skills stop and ask the person: pdd-plan's reviewers and pdd-prove's attackers. */
export const tryCaps = { review: 5, attack: 10 } as const;
export type TryKind = keyof typeof tryCaps;

const planStepSet: ReadonlySet<string> = new Set<string>([...planSteps, "approved", ...proveSteps, ...resultSteps, ...shipSteps]);

export const isPlanStep = (word: string): word is PlanStep => planStepSet.has(word);
export const isSetupStep = (word: string): word is SetupStep => (setupSteps as readonly string[]).includes(word);
export const isQuickStep = (word: string): word is QuickStep => (quickSteps as readonly string[]).includes(word);
export const isStep = (word: string): word is Step => isPlanStep(word) || isSetupStep(word) || isQuickStep(word);

const inPlanning = (step: PlanStep | undefined) => step !== undefined && (planSteps as readonly string[]).includes(step);
const inProving = (step: PlanStep | undefined) => step !== undefined && (proveSteps as readonly string[]).includes(step);
const inShipping = (step: PlanStep | undefined) => step !== undefined && (shipSteps as readonly string[]).includes(step);
const isResult = (step: PlanStep | undefined) => step !== undefined && (resultSteps as readonly string[]).includes(step);

/** The kind of try a step counts, if it counts one. */
export function tryKindOf(step: Step): TryKind | undefined {
  if (step === "plan.review") return "review";
  if (step === "prove.attack") return "attack";
  return undefined;
}

/**
 * Why a plan can't move from `current` to `next`, or undefined when it can. Planning steps may follow any step, since
 * a contract can change at any time and changing it sends the plan back to planning, which needs approval again.
 */
export function transitionRefusal(current: PlanStep | undefined, next: PlanStep): string | undefined {
  if (inPlanning(next)) return undefined;
  if (next === "approved") {
    return current === "plan.ready" ? undefined
      : `the plan isn't waiting for approval: record plan.ready first, which needs the plan to pass pdd-kit tool plan check and decisions.md to say Status: ready to prove`;
  }
  if (inProving(next)) {
    return current === "approved" || inProving(current) ? undefined
      : `proving starts only after the person approves the plan: record approved once they say to prove it`;
  }
  if (isResult(next)) {
    return inProving(current) ? undefined : `a proof's result follows proving: record prove.implement first`;
  }
  if (inShipping(next)) {
    return current === "proved" || inShipping(current) ? undefined : `shipping follows a passing proof: record proved first`;
  }
  return `pdd-kit has no step ${next}`;
}

/**
 * Why try `count` of `kind` can't follow `previous` tries, or undefined when it can. A try may start over at 1, repeat
 * the last one, or be the next one, up to the cap.
 */
export function tryRefusal(kind: TryKind, previous: number, count: number): string | undefined {
  const cap = tryCaps[kind];
  if (!Number.isInteger(count) || count < 1) return `--try takes a whole number from 1, not ${count}`;
  if (count > cap) return `${kind === "review" ? "reviewers" : "attempts to break the proof"} get at most ${cap} tries, and this is try ${count}: stop and ask the person how to go on`;
  if (count !== 1 && count !== previous && count !== previous + 1) return `try ${count} doesn't follow try ${previous}: the next try is ${previous + 1}`;
  return undefined;
}

/** Who the run waits on at `step`. */
export function waitingOn(step: Step): WaitingOn {
  switch (step) {
    case "plan.review": return "reviewers";
    case "prove.attack": return "attackers";
    case "plan.intent-review":
    case "plan.ready":
    case "blocked":
    case "failed": return "you";
    case "setup.install": return "tools";
    case "ship.done":
    case "quick.done": return "nobody";
    default: return "agent";
  }
}

/**
 * The milestones a plan's checklist shows, in order, and the steps each one covers. Eight, so the checklist with its
 * title and setup line stays within ten lines.
 */
export type Stage = "Plan" | "Prove" | "Ship";

export const milestones: readonly { label: string; stage: Stage; steps: readonly PlanStep[] }[] = [
  { label: "What it should do, and how to check it", stage: "Plan", steps: ["plan.intent", "plan.backend"] },
  { label: "Contracts written and checked", stage: "Plan", steps: ["plan.spec", "plan.check"] },
  { label: "Reviewers agree with the contracts", stage: "Plan", steps: ["plan.review"] },
  { label: "Plan written for you to read", stage: "Plan", steps: ["plan.write", "plan.intent-review"] },
  { label: "You approve the plan", stage: "Plan", steps: ["plan.ready", "approved"] },
  { label: "Code and its proof", stage: "Prove", steps: ["prove.implement"] },
  { label: "Proof survives attempts to break it", stage: "Prove", steps: ["prove.attack", "prove.repair", "proved", "blocked", "failed"] },
  { label: "Build and CI check the proof", stage: "Ship", steps: ["ship.build", "ship.ci", "ship.done"] },
];

export const stages: readonly Stage[] = ["Plan", "Prove", "Ship"];

/** The index of the milestone `step` belongs to. */
export const milestoneOf = (step: PlanStep): number => milestones.findIndex(milestone => milestone.steps.includes(step));

/** Whether the milestone holding `step` is finished once the plan reaches `step`. */
export function finishesMilestone(step: PlanStep): boolean {
  return step === "approved" || step === "proved" || step === "ship.done";
}
