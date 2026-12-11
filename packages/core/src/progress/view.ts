import { unwatchFile, watchFile } from "node:fs";

import { registry } from "../backends/registry.ts";
import type { ProofBackend } from "../backends/types.ts";
import { progressFile, progressRoot, readProgress, RecordUnreadable } from "./progress-record.ts";
import { progressChecklist, progressLine, type BackendTitles } from "./render.ts";

/** The short name people know each backend by: its title up to the first comma, such as Verus. */
export const backendTitles = (backends: readonly ProofBackend[] = registry): BackendTitles =>
  Object.fromEntries(backends.map(backend => [backend.id, backend.title.split(",")[0]!.trim()]));

/** What an agent integration draws: the status line and the checklist. */
export interface ProgressView { root: string; line: string; checklist: string[] }

/**
 * The progress of the project `cwd` is in, as an integration draws it, or undefined when the project records none: an
 * integration then shows nothing. A record it can't read is shown as such, never hidden.
 */
export async function progressView(cwd: string, width?: number): Promise<ProgressView | undefined> {
  const root = await progressRoot(cwd);
  try {
    const record = await readProgress(root);
    if (record.plans.length === 0 && record.setup.length === 0 && record.quick === undefined) return undefined;
    const titles = backendTitles();
    return { root, line: progressLine(record, titles, width), checklist: progressChecklist(record, titles) };
  } catch (error) {
    if (!(error instanceof RecordUnreadable)) throw error;
    return { root, line: "PDD · The progress record can't be read: run pdd-kit tool progress show for why", checklist: [] };
  }
}

/** Calls `onChange` each time the project's progress record changes, until the returned function is called. */
export function watchProgress(root: string, onChange: () => void, intervalMs = 1000): () => void {
  const file = progressFile(root);
  const listener = () => onChange();
  watchFile(file, { interval: intervalMs, persistent: false }, listener);
  return () => unwatchFile(file, listener);
}

/** Where an agent's terminal shows PDD Kit's progress: a keyed status line and a keyed block of lines, each cleared with undefined. */
export interface ProgressSurface {
  setStatus(key: string, text: string | undefined): void;
  setWidget(key: string, lines: string[] | undefined): void;
}

/** Keeps one agent session's status line and checklist in step with the project's progress record. */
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
  let current: { cwd: string; surface: ProgressSurface; unwatch: () => void } | undefined;
  const draw = async () => {
    const shown = current;
    if (shown === undefined) return;
    const view = await progressView(shown.cwd).catch(() => undefined);
    if (current !== shown) return;
    shown.surface.setStatus(progressKey, view?.line);
    shown.surface.setWidget(progressKey, view?.checklist.length ? view.checklist : undefined);
  };
  const stop = () => {
    if (current === undefined) return;
    current.unwatch();
    current.surface.setStatus(progressKey, undefined);
    current.surface.setWidget(progressKey, undefined);
    current = undefined;
  };
  return {
    async start(cwd, surface) {
      stop();
      const root = await progressRoot(cwd).catch(() => cwd);
      current = { cwd, surface, unwatch: watchProgress(root, () => void draw()) };
      await draw();
    },
    refresh: draw,
    stop,
  };
}
