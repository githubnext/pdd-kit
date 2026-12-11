import { unwatchFile, watchFile } from "node:fs";

import { registry } from "../backends/registry.ts";
import type { ProofBackend } from "../backends/types.ts";
import { progressFile, progressRoot, readProgress, RecordUnreadable } from "./progress-record.ts";
import { focusPlan, linePrefix, progressChecklist, progressGroups, progressLine, progressPercent, progressTitle, type BackendTitles, type ProgressGroup } from "./render.ts";

/** The short name people know each backend by: its title up to the first comma, such as Verus. */
export const backendTitles = (backends: readonly ProofBackend[] = registry): BackendTitles =>
  Object.fromEntries(backends.map(backend => [backend.id, backend.title.split(",")[0]!.trim()]));

/** What an agent integration draws: the status line and the checklist. */
export interface ProgressView { root: string; line: string; checklist: string[]; groups: ProgressGroup[]; title?: string; percent?: number }

/**
 * The progress of the project `cwd` is in, as an integration draws it, or undefined when the project records none: an
 * integration then shows nothing. A record it can't read is shown as such, never hidden.
 */
export async function progressView(cwd: string, width?: number): Promise<ProgressView | undefined> {
  return await progressViewAt(await progressRoot(cwd), width);
}

/** The same, for a project whose root is already known: it reads one file and starts no program. */
export async function progressViewAt(root: string, width?: number): Promise<ProgressView | undefined> {
  try {
    const record = await readProgress(root);
    if (record.plans.length === 0 && record.setup.length === 0 && record.quick === undefined) return undefined;
    const titles = backendTitles();
    const plan = focusPlan(record);
    const title = progressTitle(record);
    return {
      root, line: progressLine(record, titles, width), checklist: progressChecklist(record, titles), groups: progressGroups(record, titles),
      ...title === undefined ? {} : { title },
      ...plan === undefined || record.active?.kind === "quick" ? {} : { percent: progressPercent(plan.step) },
    };
  } catch (error) {
    if (!(error instanceof RecordUnreadable)) throw error;
    return { root, line: `${linePrefix} · The progress record can't be read: run pdd-kit tool progress show for why`, checklist: [], groups: [] };
  }
}

/** Calls `onChange` each time the project's progress record changes, until the returned function is called. */
export function watchProgress(root: string, onChange: () => void, intervalMs = 1000): () => void {
  const file = progressFile(root);
  const listener = () => onChange();
  watchFile(file, { interval: intervalMs, persistent: false }, listener);
  return () => unwatchFile(file, listener);
}

/** Where an agent's terminal shows PDD Kit's status line: a keyed status, cleared with undefined. */
export interface ProgressSurface {
  setStatus(key: string, text: string | undefined): void;
}

/** Keeps one agent session's status line in step with the project's progress record. */
export interface ProgressDisplay {
  /** Draws the progress of the project `cwd` is in on `surface`, and redraws it whenever the record changes. */
  start(cwd: string, surface: ProgressSurface): Promise<void>;
  /** Draws it again now, as after a tool ran. */
  refresh(): Promise<void>;
  /** Stops redrawing and clears what it drew. */
  stop(): void;
}

export const progressKey = "pdd-kit";

export function progressDisplay(): ProgressDisplay {
  let current: { root: string; surface: ProgressSurface; unwatch: () => void; line?: string } | undefined;
  const draw = async () => {
    const shown = current;
    if (shown === undefined) return;
    const view = await progressViewAt(shown.root).catch(() => undefined);
    if (current !== shown || (view?.line === shown.line && "line" in shown)) return;
    shown.line = view?.line;
    shown.surface.setStatus(progressKey, view?.line);
  };
  const stop = () => {
    if (current === undefined) return;
    current.unwatch();
    current.surface.setStatus(progressKey, undefined);
    current = undefined;
  };
  return {
    async start(cwd, surface) {
      stop();
      const root = await progressRoot(cwd).catch(() => cwd);
      current = { root, surface, unwatch: watchProgress(root, () => void draw()) };
      await draw();
    },
    refresh: draw,
    stop,
  };
}

/** What a progress panel needs from the agent's terminal: how to redraw, close, read a key, and measure and style text. */
export interface ProgressPanelHost {
  requestRender(): void;
  close(): void;
  /** Whether a key the panel received closes it: Esc. */
  isClose(data: string): boolean;
  /** How many columns `text` takes on screen. */
  measure(text: string): number;
  /** `text` cut to `width` columns. */
  fit(text: string, width: number): string;
  dim?(text: string): string;
}

/** A panel over the chat that shows the whole checklist, follows the record while open, and closes on Esc. */
export interface ProgressPanel {
  render(width: number): string[];
  invalidate(): void;
  handleInput(data: string): boolean;
  dispose(): void;
}

export const panelCloseCue = "Esc to close";

/**
 * The progress in a box titled PDD Kit and `heading` (the plan and how far it is), with the cue to close it in its
 * bottom edge. Each stage is a line with its mark and, at the right, how many of its steps are done; its steps are
 * indented below it, each try count beside its step when it fits and on a line of its own when it doesn't.
 */
export function panelRows(heading: string | undefined, groups: readonly ProgressGroup[], width: number, host: Pick<ProgressPanelHost, "measure" | "fit" | "dim">): string[] {
  const dim = host.dim ?? (text => text);
  const lines: { left: string; right?: string }[] = groups.length === 0 ? [{ left: "No verification in progress in this project." }] : groups.flatMap(group => [
    { left: `${group.mark} ${group.label}`, ...group.total === undefined ? {} : { right: `${group.done} of ${group.total}` } },
    ...group.items.flatMap(item => {
      const step = `    ${item.mark} ${item.label}`;
      if (item.tries === undefined) return [{ left: step }];
      const together = `${step} (${item.tries})`;
      return host.measure(together) + 4 <= width ? [{ left: together }] : [{ left: step }, { left: `        (${item.tries})` }];
    }),
  ]);
  const title = ` PDD Kit${heading === undefined ? "" : ` · ${heading}`} `;
  const cue = ` ${panelCloseCue} `;
  const natural = Math.max(...lines.map(line => host.measure(line.left) + (line.right === undefined ? 0 : host.measure(line.right) + 3)), host.measure(title) + 2, host.measure(cue) + 2);
  const inner = Math.max(1, Math.min(natural + 2, width - 2));
  const edge = (left: string, label: string, right: string) => `${left}─${label}${"─".repeat(Math.max(0, inner - host.measure(label) - 1))}${right}`;
  const row = (line: { left: string; right?: string }) => {
    const room = inner - 2;
    const right = line.right === undefined ? "" : dim(line.right);
    const rightWidth = line.right === undefined ? 0 : host.measure(line.right) + 1;
    const left = host.fit(line.left, Math.max(1, room - rightWidth));
    const gap = Math.max(0, room - host.measure(left) - (line.right === undefined ? 0 : host.measure(line.right)));
    return `│ ${left}${" ".repeat(gap)}${right} │`;
  };
  return [edge("╭", title, "╮"), ...lines.map(row), edge("╰", dim(cue), "╯")];
}

/** The panel for the project `cwd` is in: it reads the record now, and again each time the record changes while open. */
export function progressPanel(cwd: string, host: ProgressPanelHost): ProgressPanel {
  let groups: ProgressGroup[] = [];
  let heading: string | undefined;
  let unwatch: (() => void) | undefined;
  let closed = false;
  const root = progressRoot(cwd).catch(() => cwd);
  const load = async () => {
    const view = await progressViewAt(await root).catch(() => undefined);
    if (closed) return;
    groups = view?.groups ?? [];
    heading = view?.title;
    host.requestRender();
  };
  void root.then(found => {
    if (!closed) unwatch = watchProgress(found, () => void load());
  });
  void load();
  const dispose = () => {
    closed = true;
    unwatch?.();
  };
  return {
    render: width => panelRows(heading, groups, width, host),
    invalidate() {},
    handleInput(data) {
      if (!host.isClose(data)) return false;
      dispose();
      host.close();
      return true;
    },
    dispose,
  };
}
