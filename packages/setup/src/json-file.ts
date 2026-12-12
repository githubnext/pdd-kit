import { chmodSync, mkdirSync, renameSync, statSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";

/** A JSON file's text with its own indentation, line endings and final newline, so an edit changes only what it must. */
export function jsonLike(original: string, value: unknown): string {
  const indent = /^[ \t]+(?=")/m.exec(original)?.[0] ?? "  ";
  const newline = original.includes("\r\n") ? "\r\n" : "\n";
  const text = JSON.stringify(value, null, indent).replace(/\n/g, newline);
  return original === "" || /\r?\n$/.test(original) ? `${text}${newline}` : text;
}

/** Replaces `path` with `text` in one step, so a crash never leaves half of it, keeping the permissions the file had. */
export function writeAtomically(path: string, text: string): void {
  mkdirSync(dirname(path), { recursive: true });
  const mode = statSync(path, { throwIfNoEntry: false })?.mode;
  const staged = `${path}.${process.pid}.tmp`;
  writeFileSync(staged, text);
  if (mode !== undefined) chmodSync(staged, mode & 0o7777);
  renameSync(staged, path);
}
