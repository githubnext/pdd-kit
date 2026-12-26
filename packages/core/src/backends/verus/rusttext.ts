/**
 * Reading Rust source as rustc lexes it, enough for the checks that need to know where code, comments and strings are:
 * line and block comments (block comments nest), string, byte-string, C-string and raw-string literals (`r`, `br` and
 * `cr`) with any number of `#`s, and char literals as against lifetimes. Nothing here parses Rust; it only says which characters are code.
 */
import { attributeRanges, rustSpans, wordBefore } from "./rust-text-rules.ts";

/** One comment: where it starts and ends, the line it starts on, whether it is a line comment, and its text. */
export type RustComment = { start: number; end: number; line: number; lineComment: boolean; text: string };

/** `text` with every comment and literal blanked to spaces (newlines kept, so offsets and lines stay), the comments, and where each literal is. */
export function maskRust(text: string): { code: string; comments: RustComment[]; literals: { start: number; end: number }[] } {
  const chars = Array.from(text);
  const offsets: number[] = [0];
  for (const char of chars) offsets.push(offsets[offsets.length - 1]! + char.length);
  const out = text.split("");
  const comments: RustComment[] = [];
  const literals: { start: number; end: number }[] = [];
  for (const span of rustSpans(chars)) {
    const start = offsets[span.start]!;
    const end = offsets[span.end]!;
    for (let at = start; at < end; at++) if (out[at] !== "\n") out[at] = " ";
    if (span.comment) comments.push({ start, end, line: span.line, lineComment: span.lineComment, text: text.slice(start, end) });
    else literals.push({ start, end });
  }
  return { code: out.join(""), comments, literals };
}

/** Each outer attribute in masked code (`#[…]`, spaces allowed after `#`), with its offsets and its text. */
export function attributes(code: string): { start: number; end: number; inner: string }[] {
  return attributeRanges(code).map(attribute => ({ start: attribute.start, end: attribute.end, inner: code.slice(attribute.open + 1, attribute.end - 1) }));
}

/** The identifier of masked Rust `code` that ends at offset `end`, read backwards, or "" when none does. */
export function wordEndingAt(code: string, end: number): string {
  return end < 0 ? "" : wordBefore(code, Math.min(end + 1, code.length));
}

/** How many `{`, `[` and `(` are open after `char`, when `open` were before it. */
export const bracketsAfter = (open: number, char: string) => "{[(".includes(char) ? open + 1 : "}])".includes(char) ? Math.max(0, open - 1) : open;

/** Whether the character at `at` of `text` is a `>` that closes a `<`, not the end of a `->` or `=>`. */
export const closesGeneric = (text: string, at: number) => text[at] === ">" && text[at - 1] !== "-" && text[at - 1] !== "=";

/** Where the head of an impl, a struct, an enum or a union read from offset `at` of masked Rust `code` ends: at its body's `{` or its `;`, never at a brace a const argument or an array length holds. */
export function headEnd(code: string, at: number): number {
  let depth = 0;
  let brackets = 0;
  for (; at < code.length; at++) {
    const char = code[at]!;
    if (depth === 0 && brackets === 0 && (char === "{" || char === ";")) return at;
    brackets = bracketsAfter(brackets, char);
    if (brackets > 0) continue;
    if (char === "<") depth++;
    else if (closesGeneric(code, at)) depth = Math.max(0, depth - 1);
  }
  return at;
}

/** Whether the word `word` stands at offset `at` of masked Rust `code`. */
const wordAt = (code: string, at: number, word: string) => code.startsWith(word, at) && !/[A-Za-z0-9_']/.test(code[at - 1] ?? "") && !/[A-Za-z0-9_]/.test(code[at + word.length] ?? "");

/** The trait and the type an impl's head names, each as written, its `where` clause left out, or none for an inherent impl. The head is masked Rust, from its `impl` or what opens it. */
export function implParts(head: string): { trait: string; self: string } | undefined {
  const start = /^(?:(?:default|unsafe)\s+)*impl(?![A-Za-z0-9_])\s*/.exec(head)?.[0].length;
  if (start === undefined) return undefined;
  // The impl's own parameters, then the trait up to the first `for` in no bracket that opens no `for<'a>`, then the type.
  let trait = head[start] === "<" ? undefined : start;
  let split: { at: number; trait: number } | undefined;
  let depth = 0;
  let brackets = 0;
  for (let at = start; at < head.length; at++) {
    const char = head[at]!;
    brackets = bracketsAfter(brackets, char);
    if (brackets > 0) continue;
    if (char === "<") depth++;
    else if (closesGeneric(head, at)) {
      depth = Math.max(0, depth - 1);
      if (depth === 0) trait ??= at + 1;
    } else if (depth === 0 && trait !== undefined) {
      if (split === undefined && wordAt(head, at, "for") && !/^for\s*<\s*['>]/.test(head.slice(at, at + 64))) split = { at, trait };
      else if (split !== undefined && wordAt(head, at, "where")) return { trait: head.slice(split.trait, split.at), self: head.slice(split.at + 3, at) };
    }
  }
  return split === undefined ? undefined : { trait: head.slice(split.trait, split.at), self: head.slice(split.at + 3) };
}
