const escapes: Readonly<Record<string, string>> = { b: "\b", t: "\t", n: "\n", f: "\f", r: "\r", e: "\u001b", '"': '"', "\\": "\\" };

/** A basic string's text with TOML's escapes undone; one TOML doesn't have is left as written. */
const unescaped = (text: string) => text.replace(/\\(?:x([0-9A-Fa-f]{2})|u([0-9A-Fa-f]{4})|U([0-9A-Fa-f]{8})|[ \t]*\r?\n\s*|([^\s]))/g, (whole, x?: string, u?: string, U?: string, one?: string) => {
  const code = x ?? u ?? U;
  if (code !== undefined) return Number.parseInt(code, 16) <= 0x10ffff ? String.fromCodePoint(Number.parseInt(code, 16)) : whole;
  return one === undefined ? "" : escapes[one] ?? whole;
});

/**
 * The strings in `text`, TOML, in order, each as TOML reads it: a basic one with its escapes undone, a literal one as
 * written, and either over several lines. A key in quotes and a quoted word in a comment are listed too, so it is for a
 * caller that a string too many does no harm.
 */
export function readTomlStrings(text: string): string[] {
  const strings = /"""(?:\r?\n)?((?:[^\\]|\\[\s\S])*?)"""|'''(?:\r?\n)?([\s\S]*?)'''|"((?:[^"\\\r\n]|\\.)*)"|'([^'\r\n]*)'/g;
  return [...text.matchAll(strings)].map(([, basicLines, literalLines, basic, literal]) => literalLines ?? literal ?? unescaped(basicLines ?? basic ?? ""));
}
