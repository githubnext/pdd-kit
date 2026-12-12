/**
 * PDD Kit's status line in an agent whose own settings take a status line command: Claude Code, Copilot CLI and Droid.
 * Setup adds it only after a yes, and uninstall puts back what was there.
 */
import { lstatSync, readdirSync, readFileSync, rmdirSync, rmSync } from "node:fs";
import { dirname, join } from "node:path";

import { shQuote } from "../../core/src/shell-words.ts";
import { jsonLike, writeAtomically } from "./json-file.ts";
import { type Machine, saveState, type SetupState, sha256 } from "./machine.ts";
import { present, readRegularFile, realPath } from "./programs.ts";
import { printedPath } from "./printed-path.ts";

/** How one agent takes a status line command in its settings. */
export interface StatusLine {
  /** The agent's user settings file, which holds statusLine. */
  settings(machine: Machine): string;
  /** The shell the agent runs the command with on `platform`: sh, or cmd.exe. */
  shell(platform: NodeJS.Platform): "sh" | "cmd";
  /** The statusLine setting that runs `command`, beside `original`, the command status line the agent had, if any. */
  setting(command: string, original: Record<string, unknown> | undefined): Record<string, unknown>;
}

/** An agent setup can add PDD Kit's status line to. */
export interface StatusLineAgent {
  readonly id: string;
  readonly label: string;
  readonly statusLine: StatusLine;
}

/** The --status-line answer: given for the run, or undefined to ask. */
export type StatusLineChoice = "yes" | "no" | undefined;

/** What became of a status line: done, with what changed (undefined when setup couldn't ask), or failed, with why. */
type Offered = { ok: true; done: string | undefined } | { ok: false; why: string };

const isObject = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value);

/** `value` as JSON with each object's keys sorted, so two settings compare equal whatever order their keys are in. */
function canonical(value: unknown): string {
  if (Array.isArray(value)) return `[${value.map(canonical).join(",")}]`;
  if (isObject(value)) return `{${Object.keys(value).sort().map(key => `${JSON.stringify(key)}:${canonical(value[key])}`).join(",")}}`;
  return JSON.stringify(value) ?? "undefined";
}

const same = (a: unknown, b: unknown) => canonical(a) === canonical(b);

/**
 * The command PDD Kit's status line runs in `agent`: the pdd-kit command, quoted for the agent's shell. A Windows path
 * holds no `"`, so double quotes keep it one word for cmd.exe.
 */
function statusLineCommand(agent: StatusLineAgent, machine: Machine): string {
  const program = agent.statusLine.shell(machine.platform) === "cmd" ? `"${machine.command}"` : shQuote(machine.command);
  return `${program} tool progress status-line ${agent.id}`;
}

/** Whether `setting` runs PDD Kit's status line for `agent`, from this pdd-kit command or another. */
const runsPddKit = (setting: unknown, agent: StatusLineAgent) =>
  isObject(setting) && typeof setting.command === "string" && setting.command.endsWith(` tool progress status-line ${agent.id}`);

/** Where setup keeps the command of the status line `agent` had, which PDD Kit's status line runs first. */
const originalFile = (machine: Machine, agent: { id: string }) => join(machine.dataHome, "statusline", `${agent.id}.json`);

type Settings = { path: string; text: string | null; config: Record<string, unknown> } | { problem: string };

/** The settings file at `path`, read through a link to the file it names: its text (null when there is none) and settings. */
function readSettings(file: string): Settings {
  const path = realPath(file);
  let text: string;
  try {
    text = readFileSync(path, "utf8");
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === "ENOENT") return { path, text: null, config: {} };
    return { problem: `couldn't read ${printedPath(file)}: ${(error as Error).message}` };
  }
  if (text.trim() === "") return { path, text, config: {} };
  try {
    const config = JSON.parse(text) as unknown;
    return isObject(config) ? { path, text, config } : { problem: `${printedPath(file)} doesn't hold a JSON object` };
  } catch {
    return { problem: `${printedPath(file)} isn't valid JSON; fix it, then run setup again` };
  }
}

/** The question setup asks before it adds the status line. */
const question = (agent: StatusLineAgent, settings: string, wraps: boolean) =>
  `  Show PDD Kit's verification progress in ${agent.label}'s status line? Setup sets statusLine in ${printedPath(settings)}` +
  `${wraps ? ", and your status line keeps showing above PDD Kit's" : ""}. [y/N] `;

/** The edit that adds PDD Kit's status line to `agent`'s settings as they are now, or why there is none to make. */
type Edit =
  | { set: true }
  | { keep: string }
  | { problem: string }
  | { path: string; created: boolean; before: unknown; after: string; setting: Record<string, unknown>; kept?: { file: string; text: string } };

function editFor(agent: StatusLineAgent, machine: Machine): Edit {
  const file = agent.statusLine.settings(machine);
  const command = statusLineCommand(agent, machine);
  const settings = readSettings(file);
  if ("problem" in settings) return settings;
  const current = settings.config.statusLine;
  if (isObject(current) && current.command === command) return { set: true };
  const wrapped = current !== undefined && !runsPddKit(current, agent);
  // PDD Kit's status line runs the agent's own command through bash, which it starts only off Windows.
  if (wrapped && machine.platform === "win32") return { keep: "kept your status line: PDD Kit can't run it beside its own on Windows" };
  if (wrapped && (!isObject(current) || (current.type !== undefined && current.type !== "command") || typeof current.command !== "string")) {
    return { problem: `the statusLine in ${printedPath(file)} isn't a command, so PDD Kit's status line can't show it too` };
  }
  const original = wrapped ? (current as Record<string, unknown>) : undefined;
  const setting = agent.statusLine.setting(command, original);
  return {
    path: settings.path,
    created: settings.text === null,
    before: current,
    after: jsonLike(settings.text ?? "", { ...settings.config, statusLine: setting }),
    setting,
    ...(original ? { kept: { file: originalFile(machine, agent), text: `${JSON.stringify({ command: original.command })}\n` } } : {}),
  };
}

/**
 * Adds PDD Kit's status line to `agent` after a yes: `choice`, else the person's answer to `ask`, else none. A no the
 * person gave is saved in `state`, so a later run doesn't ask again. A status line the agent had keeps showing: setup
 * writes its command where PDD Kit's status line runs it first. Setup records the statusLine setting it found and the one
 * it wrote, and a hash of the file it wrote, never the file's text, so uninstall can put back what was there.
 */
export async function offerStatusLine(
  agent: StatusLineAgent,
  machine: Machine,
  state: SetupState,
  choice: StatusLineChoice,
  ask: ((question: string) => Promise<string>) | undefined,
): Promise<Offered> {
  const file = agent.statusLine.settings(machine);
  let edit = editFor(agent, machine);
  if ("set" in edit) return { ok: true, done: "status line already set" };
  if ("keep" in edit) return { ok: true, done: edit.keep };
  const record = state.statusLine?.[agent.id];
  if (choice === "no" || (choice === undefined && record !== undefined && "declined" in record)) return { ok: true, done: "no status line, as you chose" };
  if (choice === undefined && ask === undefined) return { ok: true, done: undefined };
  if ("problem" in edit) return { ok: false, why: edit.problem };
  if (machine.dryRun) {
    if (edit.kept) machine.say(`  would write ${edit.kept.text.trim()} to ${printedPath(edit.kept.file)}, which PDD Kit's status line runs first`);
    machine.say(`  ${choice === "yes" ? "would set" : "after a yes, would set"} statusLine in ${printedPath(file)} to ${JSON.stringify(edit.setting)}`);
    return { ok: true, done: choice === "yes" ? "status line would be added" : "would ask about the status line" };
  }
  if (choice === undefined) {
    const answer = await ask!(question(agent, file, edit.kept !== undefined));
    if (!/^y(es)?$/i.test(answer.trim())) {
      state.statusLine = { ...state.statusLine, [agent.id]: { declined: true } };
      saveState(machine, state);
      return { ok: true, done: "no status line, as you chose" };
    }
    // The settings as they are once the person answered.
    edit = editFor(agent, machine);
    if ("set" in edit) return { ok: true, done: "status line already set" };
    if ("keep" in edit) return { ok: true, done: edit.keep };
    if ("problem" in edit) return { ok: false, why: edit.problem };
  }
  if (edit.kept) {
    machine.say(`  writing ${edit.kept.text.trim()} to ${printedPath(edit.kept.file)}, which PDD Kit's status line runs first`);
    writeAtomically(edit.kept.file, edit.kept.text);
  }
  // The record goes first: a run stopped before the edit leaves a record whose settings uninstall finds as they were.
  state.statusLine = {
    ...state.statusLine,
    [agent.id]: {
      settings: file,
      created: edit.created,
      ...(edit.before === undefined ? {} : { before: edit.before }),
      wrote: edit.setting,
      written: sha256(edit.after),
      ...(edit.kept ? { original: edit.kept } : {}),
    },
  };
  saveState(machine, state);
  machine.say(`  setting statusLine in ${printedPath(file)} to ${JSON.stringify(edit.setting)}`);
  writeAtomically(edit.path, edit.after);
  return { ok: true, done: "status line added" };
}

/** What uninstall would put back in `agent`'s settings: a line for its list, or undefined when setup changed nothing there. */
export function statusLineToRestore(agent: { id: string; label: string }, state: SetupState): string | undefined {
  const record = state.statusLine?.[agent.id];
  if (record === undefined || "declined" in record) return undefined;
  return `PDD Kit's status line in ${printedPath(record.settings)}, putting back what ${agent.label} had`;
}

/**
 * Puts back the status line setting setup found in `agent`'s settings, while the file's statusLine is still the one setup
 * wrote: the setting as it was, or no setting; and no file, when setup made it and it is still byte for byte what setup
 * wrote. A setting someone changed since stays, and is named; so does the original command's file, unless it is still
 * what setup wrote. Undefined when setup changed nothing there.
 */
export function restoreStatusLine(agent: { id: string; label: string }, machine: Machine, state: SetupState): { ok: true; done: string } | { ok: false; why: string } | undefined {
  const record = state.statusLine?.[agent.id];
  if (record === undefined || "declined" in record) return undefined;
  const { settings: path, created, before, wrote, written, original } = record;
  const verb = (doing: string, would: string) => (machine.dryRun ? would : doing);
  const now = readSettings(path);
  if ("problem" in now) return { ok: false, why: `couldn't put back ${agent.label}'s status line: ${now.problem}` };
  let done: string;
  if (same(now.config.statusLine, wrote) && created && now.text !== null && sha256(now.text) === written) {
    machine.say(`  ${verb("removing", "would remove")} ${printedPath(path)}, which setup made`);
    if (!machine.dryRun) rmSync(now.path, { force: true });
    done = "removed the settings file setup made";
  } else if (same(now.config.statusLine, wrote)) {
    machine.say(`  ${verb("putting back", "would put back")} the statusLine setting in ${printedPath(path)} as it was before setup`);
    if (!machine.dryRun) {
      const { statusLine: _, ...rest } = now.config;
      writeAtomically(now.path, jsonLike(now.text ?? "", before === undefined ? rest : { ...now.config, statusLine: before }));
    }
    done = "put back the status line setting as it was";
  } else if (same(now.config.statusLine, before)) {
    done = "the status line setting is as it was before setup";
  } else {
    done = `kept the statusLine setting in ${printedPath(path)}: it changed since setup set it`;
  }
  if (original !== undefined && present(original.file)) {
    const folder = dirname(original.file);
    // Through a ~/.pdd-kit that is a link, the file would be somewhere else: uninstall removes nothing there.
    const ownFolders = [machine.dataHome, folder].every(path => lstatSync(path, { throwIfNoEntry: false })?.isDirectory() === true);
    if (!ownFolders) {
      done += `; kept ${printedPath(original.file)}: its folder is a link`;
    } else if (readRegularFile(original.file)?.toString("utf8") === original.text) {
      machine.say(`  ${verb("removing", "would remove")} ${printedPath(original.file)}`);
      if (!machine.dryRun) {
        rmSync(original.file, { force: true });
        if (readdirSync(folder).length === 0) rmdirSync(folder);
      }
    } else {
      done += `; kept ${printedPath(original.file)}: it changed since setup wrote it`;
    }
  }

  if (!machine.dryRun) {
    const others = Object.fromEntries(Object.entries(state.statusLine ?? {}).filter(([id]) => id !== agent.id));
    if (Object.keys(others).length) state.statusLine = others;
    else delete state.statusLine;
  }
  return { ok: true, done };
}
