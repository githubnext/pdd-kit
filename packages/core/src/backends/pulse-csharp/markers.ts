import { withoutCComments } from "../fstar-kit/index.ts";
import type { SourceMarker } from "../types.ts";
import { palSymbol } from "./il.ts";

/**
 * pal-csharp's annotations that make F* take something on trust, by the name each is written with: `[Admit]` (an
 * assumed contract), raw Pulse (`[PulseBody]`, `[IncludePulse]`, `[IncludePulseFile]`, `[PulseType]`,
 * `Pal.InlinePulse`, `Pal.GhostStmt`, `Pal.GhostCall`), a specification binding the translator takes as given
 * (`[SpecBinding]`, `[SpecType]`, `[SpecOp]`, `[SpecCtor]`), the facts `[Plain]`, `[NonNull]` and `[Wrapping]` state about
 * a value, and `Pal.Assume` and `Pal.Unreachable`. palcs warns on only two of them (PALCS0900, PALCS0902).
 */
export const trustMarkers: readonly string[] = [
  "Admit", "PulseBody", "IncludePulse", "IncludePulseFile", "PulseType", "SpecBinding", "SpecType", "SpecOp", "SpecCtor", "Plain", "NonNull", "Wrapping",
  "Assume", "GhostStmt", "InlinePulse", "Unreachable", "GhostCall",
];

/**
 * An awk program over C# files that prints `<file>:<line>: …` and exits 1 for each `[Lemma]` member whose attributes
 * don't include `[Conditional("PAL")]`. pal-csharp's `[Lemma]` doesn't carry it (src/Pal.Annotations/Attributes.cs at
 * b569258c says to add it), and without it a normal build keeps every call to the lemma. Each line is read as C# reads
 * it, with its comments dropped and its string, verbatim, raw and character literals emptied, so none of them hides or
 * fakes an attribute: a block comment, a verbatim string and a raw string run on over lines, a verbatim string ends only
 * at a quote not doubled, and a literal that is exactly `PAL` stays the conditional's argument. The attributes are the
 * run of lines from one that starts with `[` until the member, an attribute's own lines included however many it spans.
 */
export const lemmaConditionalAwk = [
  "function count(text, pattern,   copy) { copy = text; return gsub(pattern, \"\", copy) }",
  "function literal(text) { return text == \"PAL\" ? \"__PAL__\" : \"\\\"\\\"\" }",
  "function clean(line,   out, i, j, n, c, k, prefix) {",
  "  out = \"\"; i = 1; n = length(line)",
  "  while (i <= n) {",
  "    c = substr(line, i, 1)",
  "    if (mode == \"block\") { if (substr(line, i, 2) == \"*/\") { mode = \"\"; out = out \" \"; i += 2 } else i++; continue }",
  "    if (mode == \"verbatim\") {",
  "      if (c == \"\\\"\" && substr(line, i + 1, 1) == \"\\\"\") { text = text c; i += 2 }",
  "      else if (c == \"\\\"\") { out = out literal(text); mode = \"\"; i++ }",
  "      else { text = text c; i++ }",
  "      continue",
  "    }",
  "    if (mode == \"raw\") { if (substr(line, i, length(raw)) == raw) { out = out \"\\\"\\\"\"; mode = \"\"; i += length(raw) } else i++; continue }",
  "    if (substr(line, i, 2) == \"//\") break",
  "    if (substr(line, i, 2) == \"/*\") { mode = \"block\"; i += 2; continue }",
  "    j = i; prefix = \"\"",
  "    while (substr(line, j, 1) == \"@\" || substr(line, j, 1) == \"$\") { prefix = prefix substr(line, j, 1); j++ }",
  "    if (substr(line, j, 1) == \"\\\"\") {",
  "      k = 0; while (substr(line, j + k, 1) == \"\\\"\") k++",
  "      if (k >= 3 && prefix !~ /@/) { raw = substr(line, j, k); mode = \"raw\"; i = j + k; continue }",
  "      if (prefix ~ /@/) { text = \"\"; mode = \"verbatim\"; i = j + 1; continue }",
  "      text = \"\"; i = j + 1",
  "      while (i <= n && substr(line, i, 1) != \"\\\"\") { if (substr(line, i, 1) == \"\\\\\") { text = text substr(line, i, 2); i += 2 } else { text = text substr(line, i, 1); i++ } }",
  "      out = out literal(text); i++; continue",
  "    }",
  "    if (c == \"\\047\") {",
  "      j = substr(line, i + 1, 1) == \"\\\\\" ? i + 3 : i + 2",
  "      while (j <= n && substr(line, j, 1) != \"\\047\") j++",
  "      if (j <= n) { out = out \"\\047 \\047\"; i = j + 1; continue }",
  "    }",
  "    out = out c; i++",
  "  }",
  "  if (mode == \"verbatim\") text = text \"\\n\"",
  "  return out",
  "}",
  "FNR == 1 { block = \"\"; start = 0; open = 0; mode = \"\" }",
  "{ line = clean($0) }",
  "open > 0 { block = block \" \" line; open += count(line, \"\\\\[\") - count(line, \"\\\\]\"); next }",
  "line ~ /^[[:space:]]*$/ { next }",
  "line ~ /^[[:space:]]*\\[/ {",
  "  if (block == \"\") start = FNR",
  "  block = block \" \" line",
  "  open = count(line, \"\\\\[\") - count(line, \"\\\\]\")",
  "  if (open > 0 || line !~ /\\][[:space:]]*(public|private|internal|protected|static|void|extern|unsafe|override|virtual|abstract|sealed|async|partial|new)[[:space:]]/) next",
  "}",
  "{",
  "  if (block ~ /[[,][[:space:]]*(PalLang\\.)?Lemma(Attribute)?[[:space:]]*[],(]/ && block !~ /Conditional(Attribute)?[[:space:]]*\\([[:space:]]*__PAL__[[:space:]]*\\)/) {",
  "    print FILENAME \":\" start \": a [Lemma] without [Conditional(\\\"PAL\\\")], so a normal build keeps every call to it\"; bad = 1",
  "  }",
  "  block = \"\"",
  "}",
  "END { exit bad }",
].join("\n");

/**
 * The lines of C# a reader should look at, with the reason: a trust marker, a mention of the PAL symbol or a conditional
 * on a symbol (what palcs translates may not be what a Release build compiles), a name spelled with a Unicode escape, and a
 * hidden character. A plain scan with comments removed, for an agent to read; a hit isn't a verdict.
 */
export function csharpMarkers(source: string): SourceMarker[] {
  const found: SourceMarker[] = [];
  const stripped = withoutCComments(source).split("\n");
  const original = source.split("\n");
  for (const [index, line] of stripped.entries()) {
    const note = (marker: string) => found.push({ line: index + 1, marker, text: (original[index] ?? "").trim().slice(0, 160) });
    for (const word of new Set(line.match(/@?[A-Za-z_\\][\w\\]*/g) ?? [])) {
      const plain = word.startsWith("@") ? word.slice(1) : word;
      const marker = plain.endsWith("Attribute") ? plain.slice(0, -"Attribute".length) : plain;
      if (plain.includes("\\")) note(`${plain}: a name spelled with a Unicode escape`);
      else if (trustMarkers.includes(marker)) note(`${marker} (F* takes what it states on trust)`);
      else if (plain === palSymbol) note(`the ${palSymbol} symbol: annotations compiled into what ships, or code hidden from palcs`);
    }
    if (/^\s*#\s*(?:if|elif|define|undef)\b/.test(line)) note("a preprocessor conditional or definition: the branch palcs translates may not be the one a build compiles");
    if (/[\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069\u0085\u00a0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000\ufeff]/.test(original[index] ?? "")) note("hidden or non-ASCII whitespace character");
  }
  return found;
}
