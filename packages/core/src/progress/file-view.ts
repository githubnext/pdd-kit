/**
 * A step's file opened inside the /pdd-status panel: its text from the section the step points into, as Markdown the
 * host renders or as numbered lines, and the way out to the person's editor at that line.
 */
import { join } from "node:path";

import { resolveProgram, spawnProgram } from "../program-launch.ts";
import { printedText } from "../workflows/lib/printed-path.ts";
import { readProjectFile } from "./progress-record.ts";
import type { StepFile } from "./step-files.ts";

/** The anchor GitHub gives a heading: lowercase, punctuation dropped, spaces as dashes. */
export const headingAnchor = (heading: string) => heading.trim().toLowerCase().replace(/[^\p{L}\p{N}\s-]/gu, "").replace(/\s/g, "-");

/** The anchors of a Markdown file's headings, outside its code fences. */
export const headingAnchors = (markdown: string): Set<string> => new Set(headingLines(markdown).map(heading => heading.anchor));

/** Each heading of a Markdown file outside its code fences: its anchor and the line it is on, from 0. */
export function headingLines(markdown: string): { anchor: string; line: number }[] {
  const headings: { anchor: string; line: number }[] = [];
  let fence: string | undefined;
  markdown.split(/\r?\n/).forEach((line, at) => {
    const marks = /^\s*(`{3,}|~{3,})/.exec(line)?.[1];
    if (marks !== undefined) {
      if (fence === undefined) fence = marks;
      else if (marks[0] === fence[0] && marks.length >= fence.length) fence = undefined;
      return;
    }
    if (fence !== undefined) return;
    const heading = /^#{1,6}\s+(.+?)\s*#*\s*$/.exec(line)?.[1];
    if (heading !== undefined) headings.push({ anchor: headingAnchor(heading), line: at });
  });
  return headings;
}

/** A file read for the panel: from the line its anchor's heading is on (1 when it has none), to its end. */
export interface FileView { path: string; anchor?: string; text: string; firstLine: number }

const largest = 1 << 20;

export const isMarkdown = (path: string) => /\.(md|markdown)$/i.test(path);

/** `file` read from the project, from its anchor's heading on; undefined when it isn't there or can't be read. */
export async function readFileView(root: string, file: StepFile): Promise<FileView | undefined> {
  const text = await readProjectFile(root, join(root, file.path)).catch(() => undefined);
  if (text === undefined) return undefined;
  const whole = text.length > largest ? text.slice(0, largest) : text;
  const at = file.anchor === undefined || !isMarkdown(file.path) ? undefined : headingLines(whole).find(heading => heading.anchor === file.anchor)?.line;
  const shown = at === undefined ? whole : whole.split(/\r?\n/).slice(at).join("\n");
  return { path: file.path, ...file.anchor === undefined ? {} : { anchor: file.anchor }, text: shown, firstLine: (at ?? 0) + 1 };
}

/**
 * A file view as lines `width` wide: Markdown through the host's renderer when it has one, any other text with its
 * line numbers, each line wrapped, and every control character shown as text so a file can't drive the terminal.
 */
export function fileViewLines(view: FileView, width: number, renderMarkdown?: (text: string, width: number) => readonly string[]): readonly string[] {
  if (renderMarkdown !== undefined && isMarkdown(view.path)) return renderMarkdown(view.text, width);
  const lines = view.text.replace(/\n$/, "").split(/\r?\n/);
  const gutter = String(view.firstLine + lines.length - 1).length;
  return lines.flatMap((line, index) => {
    const [first = "", ...rest] = cut(printedText(line.replaceAll("\t", "  ")), Math.max(8, width - gutter - 2));
    return [[String(view.firstLine + index).padStart(gutter), first].join("  "), ...rest.map(more => [" ".repeat(gutter), more].join("  "))];
  });
}

/** `line` cut into pieces of at most `room` characters, keeping its spaces, as code is read. */
function cut(line: string, room: number): string[] {
  const characters = [...line];
  if (characters.length === 0) return [""];
  const pieces: string[] = [];
  for (let at = 0; at < characters.length; at += room) pieces.push(characters.slice(at, at + room).join(""));
  return pieces;
}

/** Opens `path` at `line` in VS Code when its `code` command is on PATH, or undefined when it isn't. */
export function vsCodeOpener(env: NodeJS.ProcessEnv = process.env): ((path: string, line: number) => void) | undefined {
  const code = resolveProgram("code", env);
  if (code === undefined) return undefined;
  return (path, line) => {
    const child = spawnProgram(code, ["--goto", `${path}:${line}`], { detached: true, stdio: "ignore" });
    child.on("error", () => undefined);
    child.unref();
  };
}
