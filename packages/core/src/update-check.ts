/**
 * Whether a newer stable PDD Kit is out, and the one-line notice an agent shows for it. The latest release is looked up
 * at most once a day, in the background, and kept in ~/.pdd-kit/state/update-check.json with when the notice was last
 * shown, so every agent and session on the machine shares one lookup and one notice a day.
 */
import { mkdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { spawnProgram, thisNode } from "./program-launch.ts";

/** Where GitHub names PDD Kit's latest stable release: never a draft or a prerelease. */
export const latestReleaseUrl = "https://api.github.com/repos/githubnext/pdd-kit/releases/latest";

const dayMs = 24 * 60 * 60 * 1000;
const lookupTimeoutMs = 10_000;
const releaseTag = /^v?(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-([0-9A-Za-z]+(?:\.[0-9A-Za-z]+)*))?$/;

/**
 * How release `a` orders against release `b`, by number, as SemVer orders them: -1, 0 or 1, or undefined when either
 * isn't a release tag such as 0.0.9 or 0.0.9-rc.1. A prerelease comes before its release.
 */
export function compareVersions(a: string, b: string): number | undefined {
  const [x, y] = [releaseTag.exec(a), releaseTag.exec(b)];
  if (!x || !y) return undefined;
  for (const part of [1, 2, 3]) {
    const difference = Number(x[part]) - Number(y[part]);
    if (difference !== 0) return Math.sign(difference);
  }
  if (x[4] === y[4]) return 0;
  if (x[4] === undefined) return 1;
  if (y[4] === undefined) return -1;
  const [left, right] = [x[4].split("."), y[4].split(".")];
  for (let index = 0; index < Math.max(left.length, right.length); index++) {
    const [l, r] = [left[index], right[index]];
    if (l === undefined) return -1;
    if (r === undefined) return 1;
    const [ln, rn] = [/^\d+$/.test(l), /^\d+$/.test(r)];
    if (ln && rn && Number(l) !== Number(r)) return Math.sign(Number(l) - Number(r));
    if (ln !== rn) return ln ? -1 : 1;
    if (!ln && l !== r) return l < r ? -1 : 1;
  }
  return 0;
}

/** Whether `version` is a stable release, such as 0.0.9: not 0.0.0, which a source checkout carries, nor a prerelease. */
export const isStableRelease = (version: string): boolean => version !== "0.0.0" && compareVersions(version, version) === 0 && !version.includes("-");

/** The latest stable release GitHub names, such as 0.0.9; rejects when GitHub can't be reached or names no release tag. */
export async function latestStableRelease(fetchRelease: typeof fetch = fetch): Promise<string> {
  const response = await fetchRelease(latestReleaseUrl, {
    headers: { accept: "application/vnd.github+json", "user-agent": "pdd-kit" },
    signal: AbortSignal.timeout(lookupTimeoutMs),
  });
  if (response.status === 404) throw new Error("GitHub names no stable release of PDD Kit yet, or needs a sign-in to show it");
  if (!response.ok) throw new Error(`GitHub answered ${response.status} for PDD Kit's latest release`);
  const tag = ((await response.json()) as { tag_name?: unknown }).tag_name;
  const version = typeof tag === "string" ? tag.replace(/^v/, "") : "";
  if (!isStableRelease(version)) throw new Error(`PDD Kit's latest release names no stable release tag: ${JSON.stringify(tag)}`);
  return version;
}

/** Whether the person turned update checks off, with PDD_KIT_NO_UPDATE_CHECK or PDD_KIT_OFFLINE set to anything but 0. */
export const updateChecksOff = (env: NodeJS.ProcessEnv): boolean =>
  [env.PDD_KIT_NO_UPDATE_CHECK, env.PDD_KIT_OFFLINE].some(value => value !== undefined && value !== "" && value !== "0");

/** What update-check.json keeps: when the latest release was last looked up, what it was, and the notice last shown. */
interface UpdateState {
  checkedAt?: number;
  latest?: string;
  shown?: string;
  shownAt?: number;
}

const statePath = (env: NodeJS.ProcessEnv) => join(env.HOME || env.USERPROFILE || homedir(), ".pdd-kit", "state", "update-check.json");

function readState(path: string): UpdateState {
  try {
    const state = JSON.parse(readFileSync(path, "utf8")) as unknown;
    return typeof state === "object" && state !== null && !Array.isArray(state) ? state as UpdateState : {};
  } catch {
    return {};
  }
}

/** Replaces update-check.json whole: staged privately under a name of its own, then renamed into place. */
function writeState(path: string, state: UpdateState): void {
  mkdirSync(dirname(path), { recursive: true, mode: 0o700 });
  const staged = `${path}.${process.pid}.${Math.random().toString(36).slice(2)}`;
  try {
    writeFileSync(staged, `${JSON.stringify(state)}\n`, { flag: "wx", mode: 0o600 });
    renameSync(staged, path);
  } catch (error) {
    rmSync(staged, { force: true });
    throw error;
  }
}

const within = (since: number | undefined, now: number) => since !== undefined && since <= now && now - since < dayMs;

/** Looks up the latest stable release and keeps it; rejects, keeping nothing new, when the lookup fails. */
export async function refreshLatestRelease(env: NodeJS.ProcessEnv = process.env, fetchRelease: typeof fetch = fetch): Promise<void> {
  const latest = await latestStableRelease(fetchRelease);
  const path = statePath(env);
  writeState(path, { ...readState(path), latest });
}

/**
 * Looks up the latest release in a detached node, so the agent's hook returns at once: the pdd-kit command runs on
 * node, while an agent that loads PDD Kit in its own process, which may not be node, looks it up in that process.
 */
export function refreshInBackground(env: NodeJS.ProcessEnv): void {
  const loader = fileURLToPath(new URL("../register-typescript.mjs", import.meta.url));
  const child = spawnProgram(thisNode, ["--import", loader, fileURLToPath(import.meta.url)], { detached: true, stdio: "ignore", windowsHide: true, env });
  child.on("error", () => {});
  child.unref();
}

/** This PDD Kit's version, from its package.json: 0.0.0 in a source checkout, the release's own in a release. */
export const pddKitVersion = (JSON.parse(readFileSync(new URL("../package.json", import.meta.url), "utf8")) as { version: string }).version;

export interface UpdateNoticeOptions {
  env?: NodeJS.ProcessEnv;
  /** The installed version: this PDD Kit's own unless a test names another. */
  installed?: string;
  now?: number;
  /** Looks the latest release up in this process, for an agent that loads PDD Kit in its own, rather than in a detached node. */
  inProcess?: boolean;
  /** Starts the lookup that keeps the latest release for the next notice, without holding up the caller; for a test. */
  refresh?: (env: NodeJS.ProcessEnv) => unknown;
}

/**
 * The notice to show now, when the last lookup found a stable release newer than the installed one, or undefined. It is
 * shown at most once a day for a release, across every agent and session, and never for a source checkout (0.0.0) or
 * when update checks are off. When the last lookup is a day old, it starts the next one and doesn't wait for it.
 */
export function updateNotice(options: UpdateNoticeOptions = {}): string | undefined {
  const installed = options.installed ?? pddKitVersion;
  const env = options.env ?? process.env;
  const now = options.now ?? Date.now();
  if (updateChecksOff(env) || installed === "0.0.0" || compareVersions(installed, installed) === undefined) return undefined;
  try {
    const path = statePath(env);
    const state = readState(path);
    const next = { ...state };
    if (!within(state.checkedAt, now)) {
      // Claimed before the lookup starts, so the sessions that start meanwhile don't each start one.
      next.checkedAt = now;
      writeState(path, next);
      const refresh = options.refresh ?? (options.inProcess ? refreshLatestRelease : refreshInBackground);
      Promise.resolve().then(() => refresh(env)).catch(() => {});
    }
    const { latest } = state;
    if (latest === undefined || !isStableRelease(latest) || compareVersions(latest, installed) !== 1) return undefined;
    if (state.shown === latest && within(state.shownAt, now)) return undefined;
    writeState(path, { ...readState(path), shown: latest, shownAt: now });
    return `PDD Kit ${latest} is available (installed: ${installed}). Run \`pdd-kit update\` to update.`;
  } catch {
    return undefined;
  }
}

if (import.meta.main) await refreshLatestRelease().catch(() => {});
