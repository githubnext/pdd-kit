import { lstat } from "node:fs/promises";
import { dirname, join } from "node:path";

import { containedFolder, NativeModuleMissing, type ContainedWrites } from "../../backends/contained-writes.ts";
import { printedPath } from "../../workflows/lib/printed-path.ts";

import type { Agent, ChatPlace, SessionClaim } from "../chat-place.ts";

/** One message of a chat as the preview shows it: who said it, when, and its words. A tool's run counts as a message. */
export interface ChatMessage { who: "you" | "agent" | "tool"; text: string; at?: string }

/** The messages around a place's marker in one agent's chat, and which of them holds the marker. */
export interface ChatExcerpt { agent: Agent; session?: string; messages: ChatMessage[]; marked: number }

/** Why a place's chat can't be shown. Each says what was tried, so the preview can say why and what to run instead. */
export type ChatUnreachable =
  | { kind: "no-place" }
  | { kind: "no-agent" }
  | { kind: "online"; agent: Agent; session?: string }
  | { kind: "history-not-found"; agent: Agent; session?: string }
  | { kind: "marker-not-found"; agent: Agent; session?: string }
  | { kind: "read-refused"; agent: Agent; session?: string; reason: string };

export type ChatFound = { excerpt: ChatExcerpt } | { unreachable: ChatUnreachable };

/** How much a search may read before it gives up: files opened, and bytes read in all. */
export interface ReadBudget { files: number; bytes: number }
export const defaultBudget: ReadBudget = { files: 8, bytes: 64 * 1024 * 1024 };

/** What a reader may use: the home folder agents keep their chats under, the project, the environment, and how much to read. */
export interface ReaderContext {
  home: string;
  /** The root of the project whose progress named the place: where an agent that keys chats by folder looks. */
  project?: string;
  env: Readonly<Record<string, string | undefined>>;
  budget: ReadBudget;
  signal?: AbortSignal;
}

/**
 * One agent's chat reader. It uses that agent's most stable public way to read its chats, an export command or a
 * published file format, and names the release it was checked against: a record it doesn't recognise is refused, never
 * guessed at. It only searches one session's chat for one marker and returns the messages around it.
 */
export interface ChatReader {
  agent: Agent;
  checkedAt: string;
  /** The command that reopens `session` in the agent, for the person to run. */
  resume(session: string | undefined): string | undefined;
  find(claim: SessionClaim, place: ChatPlace, context: ReaderContext): Promise<ChatFound>;
}

/** A reader for each agent. */
export type ChatReaders = Readonly<Record<Agent, ChatReader>>;

/** How many messages the preview shows before and after the marked one. */
export const messagesBefore = 6;
export const messagesAfter = 4;

const longest = 600;
/** A message's words as the preview keeps them: trimmed, and cut at `longest` characters with an ellipsis. */
export const messageText = (text: string): string => {
  const trimmed = text.trim();
  return [...trimmed].length <= longest ? trimmed : `${[...trimmed].slice(0, longest - 1).join("")}…`;
};

/** The text parts of a message's content, as most agents store it: a string, or a list of `{ type: "text", text }` parts. */
export function textOf(content: unknown): string {
  if (typeof content === "string") return content;
  if (!Array.isArray(content)) return "";
  return content.flatMap(part => typeof part === "object" && part !== null && (part as { type?: unknown }).type === "text" && typeof (part as { text?: unknown }).text === "string" ? [(part as { text: string }).text] : []).join("\n");
}

/** A folder of an agent's chats, bound once: every read and list below it refuses a link, so no link can hand it a file from elsewhere. */
async function boundFolder(folder: string): Promise<ContainedWrites | undefined> {
  return await containedFolder(folder).catch((error: unknown) => {
    if (error instanceof NativeModuleMissing) throw error;
    return undefined;
  });
}

/** Where a marker is: the lines of the file that holds it, and the index of the first line that does. */
export interface MarkerHit { file: string; lines: string[]; index: number }

/**
 * The first of `files`, all below `root`, that holds `marker`, within `budget`, which it spends as it reads. A file read
 * through a link, or one that would take the budget past its end, ends the search with the reason.
 */
export async function searchFiles(root: string, files: readonly string[], marker: string, budget: ReadBudget, signal?: AbortSignal): Promise<MarkerHit | { refused: string } | undefined> {
  const folder = await boundFolder(root);
  if (folder === undefined) return undefined;
  try {
    for (const file of files) {
      signal?.throwIfAborted();
      if (budget.files <= 0) return { refused: "the search read as many files as it may" };
      const size = (await lstat(file).catch(() => undefined))?.size;
      if (size === undefined) continue;
      if (size > budget.bytes) return { refused: `${printedPath(file)} is larger than the search may read` };
      budget.files -= 1;
      budget.bytes -= size;
      let read: { text: string } | undefined;
      try {
        read = await folder.read(file);
      } catch {
        return { refused: `${printedPath(file)} is a link, or leads through one, so it isn't read` };
      }
      if (read === undefined || !read.text.includes(marker)) continue;
      const lines = read.text.split("\n");
      return { file, lines, index: lines.findIndex(line => line.includes(marker)) };
    }
    return undefined;
  } finally {
    folder.close();
  }
}

/** Each line of `lines` from `from` to `to` that is a JSON object, with its line's index. */
export function jsonLines(lines: readonly string[], from: number, to: number): { index: number; value: Record<string, unknown> }[] {
  const out: { index: number; value: Record<string, unknown> }[] = [];
  for (let index = Math.max(0, from); index < Math.min(lines.length, to); index++) {
    const line = lines[index]!.trim();
    if (!line.startsWith("{")) continue;
    try {
      const value: unknown = JSON.parse(line);
      if (typeof value === "object" && value !== null && !Array.isArray(value)) out.push({ index, value: value as Record<string, unknown> });
    } catch {
      continue;
    }
  }
  return out;
}

/**
 * The messages around a hit: the JSON lines near the marker's, each made into messages by `messages`, cut to
 * {@link messagesBefore} before the marked message and {@link messagesAfter} after it. Undefined when no line near the
 * marker is one `messages` recognises, so the reader refuses rather than shows something else.
 */
export function excerptAround(hit: MarkerHit, messages: (record: Record<string, unknown>) => ChatMessage[], marker: string, span = 200): { messages: ChatMessage[]; marked: number } | undefined {
  return excerptOf(jsonLines(hit.lines, hit.index - span, hit.index + span).map(({ value }) => value), messages, marker);
}

/**
 * The messages around `marker` in `records`, a chat's records in order, each made into messages by `messages`, cut to
 * {@link messagesBefore} before the marked message and {@link messagesAfter} after it; undefined when no message holds it.
 */
export function excerptOf(records: readonly Record<string, unknown>[], messages: (record: Record<string, unknown>) => ChatMessage[], marker: string): { messages: ChatMessage[]; marked: number } | undefined {
  const all: { message: ChatMessage; holdsMarker: boolean }[] = records.flatMap(value => messages(value).map(message => ({ message, holdsMarker: message.text.includes(marker) })));
  const at = all.findIndex(entry => entry.holdsMarker);
  if (at < 0) return undefined;
  const from = Math.max(0, at - messagesBefore);
  const shown = all.slice(from, at + messagesAfter + 1).map(entry => ({ ...entry.message, text: messageText(entry.message.text) }));
  return { messages: shown, marked: at - from };
}

/** The text of `file`, below `folder`, read through the folder's handle: undefined when it isn't there or is reached through a link. */
export async function readChatFile(folder: string, file: string): Promise<string | undefined> {
  const bound = await boundFolder(folder);
  if (bound === undefined) return undefined;
  try {
    return (await bound.read(file).catch(() => undefined))?.text;
  } finally {
    bound.close();
  }
}

/**
 * What is right inside `folder`, each name with its kind, links as themselves; none when it isn't a folder or can't be
 * read. The handle is bound at the folder above, since a bound folder lists what is below it, and a link at `folder` is refused.
 */
async function entriesOf(folder: string): Promise<{ name: string; kind: string }[]> {
  const bound = await boundFolder(dirname(folder));
  if (bound === undefined) return [];
  try {
    return await bound.list(folder).catch(() => undefined) ?? [];
  } finally {
    bound.close();
  }
}

/** The files right inside `folder` whose names `keep` accepts, newest first; none when it can't be read. A link is left out. */
export async function filesIn(folder: string, keep: (name: string) => boolean): Promise<string[]> {
  const names = (await entriesOf(folder)).filter(entry => entry.kind === "file" && keep(entry.name)).map(entry => entry.name);
  const dated = await Promise.all(names.map(async name => ({ file: join(folder, name), at: (await lstat(join(folder, name)).catch(() => undefined))?.mtimeMs ?? 0 })));
  return dated.sort((a, b) => b.at - a.at).map(entry => entry.file);
}

/** The folders right inside `folder`. A link is left out. */
export async function foldersIn(folder: string): Promise<string[]> {
  return (await entriesOf(folder)).filter(entry => entry.kind === "folder").map(entry => join(folder, entry.name));
}

/**
 * A reader's search for `marker` in `files` under `root`, made into what `find` returns: the excerpt, or why there is none.
 * `messages` turns one of the agent's records into messages.
 */
export async function findInFiles(agent: Agent, claim: SessionClaim, root: string, files: readonly string[], place: ChatPlace, context: ReaderContext, messages: (record: Record<string, unknown>) => ChatMessage[], checkedAt: string): Promise<ChatFound> {
  const session = claim.session === undefined ? {} : { session: claim.session };
  if (files.length === 0) return { unreachable: { kind: "history-not-found", agent, ...session } };
  const hit = await searchFiles(root, files, place.marker, context.budget, context.signal);
  if (hit === undefined) return { unreachable: { kind: "marker-not-found", agent, ...session } };
  if ("refused" in hit) return { unreachable: { kind: "read-refused", agent, ...session, reason: hit.refused } };
  const excerpt = excerptAround(hit, messages, place.marker);
  if (excerpt === undefined) return { unreachable: { kind: "read-refused", agent, ...session, reason: `its chat isn't in a form pdd-kit reads: pdd-kit reads ${checkedAt}` } };
  return { excerpt: { agent, ...session, ...excerpt } };
}
