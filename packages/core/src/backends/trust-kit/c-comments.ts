/**
 * Which characters of a C source are comments, literal contents and preprocessor lines, as every C dialect gcc and clang
 * lex reads them alike. Dialects disagree on what decides a comment: GNU C reads raw strings (`R"x(...)x"`), ISO C
 * before C23 reads trigraphs (`??/` is a backslash), and C23 reads a quote inside a number as a digit separator
 * (`1'000`) where C before it reads a character constant. The gates can't tell which dialect a build compiles, so the
 * source is read once as each of ISO C17, GNU C17, ISO C23 and GNU C23, and a comment counts only where all four read
 * the same one: a TRUSTED comment can't be forged in a literal one dialect sees, nor hidden in one. It imports nothing,
 * since the committed trust gate carries it.
 */

/** A C dialect, by its `-std` name, and what it reads differently from the others. */
export type CDialect = { std: string; trigraphs: boolean; rawStrings: boolean; digitSeparators: boolean };

/** ISO C17, GNU C17, ISO C23 and GNU C23, as gcc and clang read them. */
export const cDialects: CDialect[] = [
  { std: "c17", trigraphs: true, rawStrings: false, digitSeparators: false },
  { std: "gnu17", trigraphs: false, rawStrings: true, digitSeparators: false },
  { std: "c23", trigraphs: false, rawStrings: false, digitSeparators: true },
  { std: "gnu23", trigraphs: false, rawStrings: true, digitSeparators: true },
];

/** One dialect's reading: per character, whether the code blanks it and whether the uncommented text does; and each line comment, from its first slash to the newline that ends it. */
export type CReading = { code: boolean[]; comment: boolean[]; comments: { start: number; end: number }[] };

const trigraphs: Record<string, string> = { "=": "#", "/": "\\", "'": "^", "(": "[", ")": "]", "!": "|", "<": "{", ">": "}", "-": "~" };
const identifierChar = (char: string | undefined) => char !== undefined && /[A-Za-z0-9_]/.test(char);

/**
 * `text` after translation phases 1 and 2 as `dialect` performs them: each trigraph one character where the dialect
 * reads trigraphs, and each backslash before a newline gone with the newline. `at[k]` is where logical character k starts
 * in `text`, and `at[chars.length]` is the text's length.
 */
function logicalChars(text: string, dialect: CDialect): { chars: string[]; at: number[] } {
  const chars: string[] = [];
  const at: number[] = [];
  let index = 0;
  while (index < text.length) {
    const replaced = dialect.trigraphs && text.startsWith("??", index) ? trigraphs[text[index + 2] ?? ""] : undefined;
    const char = replaced ?? text[index]!;
    const width = replaced === undefined ? 1 : 3;
    if (char === "\\" && text[index + width] === "\n") {
      index += width + 1;
      continue;
    }
    chars.push(char);
    at.push(index);
    index += width;
  }
  at.push(text.length);
  return { chars, at };
}

/**
 * `text` as `dialect` lexes it. A preprocessor line (a `#` first on its logical line, block comments aside) is blanked in
 * the code to the newline that ends it, and its comments are neither recorded nor blanked in the uncommented text, as
 * the gates have always read it.
 */
export function readC(text: string, dialect: CDialect): CReading {
  const code = new Array<boolean>(text.length).fill(false);
  const comment = new Array<boolean>(text.length).fill(false);
  const comments: { start: number; end: number }[] = [];
  const { chars, at } = logicalChars(text, dialect);
  const blank = (from: number, to: number, isComment: boolean) => {
    for (let index = from; index < to; index++) {
      if (text[index] === "\n") continue;
      code[index] = true;
      if (isComment) comment[index] = true;
    }
  };
  // Where the contents of a literal that opened just before `k` on `quote` end, at its closing quote, or at the newline
  // (or the text's end) where no quote closes it; and where the literal ends. A backslash escapes the next character.
  const closeQuote = (k: number, quote: string): { contents: number; end: number } => {
    while (k < chars.length && chars[k] !== "\n") {
      if (chars[k] === "\\") k += 2;
      else if (chars[k] === quote) return { contents: k, end: k + 1 };
      else k++;
    }
    const end = Math.min(k, chars.length);
    return { contents: end, end };
  };
  let k = 0;
  let lineStart = true;
  let directive = -1;
  const endDirective = (end: number) => {
    if (directive >= 0) blank(at[directive]!, end, false);
    directive = -1;
  };
  while (k < chars.length) {
    const char = chars[k]!;
    const next = chars[k + 1];
    if (char === "\n") {
      endDirective(at[k]!);
      lineStart = true;
      k++;
      continue;
    }
    if (char === " " || char === "\t" || char === "\r" || char === "\v" || char === "\f") {
      k++;
      continue;
    }
    if (char === "/" && next === "/") {
      let end = k;
      while (end < chars.length && chars[end] !== "\n") end++;
      if (directive < 0) {
        comments.push({ start: at[k]!, end: at[end]! });
        blank(at[k]!, at[end]!, true);
      }
      k = end;
      continue;
    }
    if (char === "/" && next === "*") {
      let end = k + 2;
      while (end < chars.length && !(chars[end] === "*" && chars[end + 1] === "/")) end++;
      end = Math.min(end + 2, chars.length);
      if (directive < 0) blank(at[k]!, at[end]!, true);
      k = end;
      continue; // a block comment is white space: a # after it still opens a preprocessor line
    }
    if (lineStart && char === "#") {
      directive = k;
      lineStart = false;
      k++;
      continue;
    }
    lineStart = false;
    const raw = dialect.rawStrings && !identifierChar(chars[k - 1]) ? /^(?:u8|u|U|L)?R"([^ ()\\\t\n\v\f]{0,16})\(/.exec(chars.slice(k, k + 24).join("")) : null;
    if (raw !== null) {
      // A raw string undoes phases 1 and 2: it ends at the first `)delimiter"` in the text as written.
      const quote = at[k + raw[0].indexOf("\"")]!;
      const closing = text.indexOf(`)${raw[1]}"`, at[k + raw[0].length]!);
      const end = closing < 0 ? text.length : closing + raw[1]!.length + 2;
      blank(quote + 1, closing < 0 ? end : end - 1, false);
      while (k < chars.length && at[k]! < end) k++;
      continue;
    }
    if (char === "\"" || char === "'") {
      const { contents, end } = closeQuote(k + 1, char);
      blank(at[k + 1]!, at[contents]!, false);
      k = end;
      continue;
    }
    // A number: a digit outside an identifier, or a dot and a digit; in C23 a quote between its characters is a separator.
    if ((/[0-9]/.test(char) && !identifierChar(chars[k - 1])) || (char === "." && /[0-9]/.test(next ?? ""))) {
      k++;
      for (;;) {
        const c = chars[k];
        if (c === undefined) break;
        if (/[eEpP]/.test(c) && (chars[k + 1] === "+" || chars[k + 1] === "-")) k += 2;
        else if (/[0-9A-Za-z_.]/.test(c)) k++;
        else if (dialect.digitSeparators && c === "'" && identifierChar(chars[k + 1])) k += 2;
        else break;
      }
      continue;
    }
    k++;
  }
  endDirective(text.length);
  return { code, comment, comments };
}

/**
 * `text` with comments and literal contents blanked to spaces (newlines kept) and C's preprocessor lines blanked too;
 * the same with only the comments blanked; and its line comments, each with the 1-based line it starts on. A character is
 * blanked only where every dialect blanks it, and a line comment counts only where every dialect reads it from the
 * same slash to the same newline.
 */
export function maskC(text: string): { code: string; uncommented: string; comments: { line: number; text: string }[] } {
  const readings = cDialects.map(dialect => readC(text, dialect));
  // One UTF-16 code unit at a time, as the readings index the text.
  const blanked = (blank: (reading: CReading) => boolean[]) => Array.from({ length: text.length }, (_, index) => readings.every(reading => blank(reading)[index]) ? " " : text[index]!).join("");
  const code = blanked(reading => reading.code);
  const uncommented = blanked(reading => reading.comment);
  const agreed = readings[0]!.comments.filter(one => readings.every(reading => reading.comments.some(other => other.start === one.start && other.end === one.end)));
  let line = 1;
  let counted = 0;
  const comments = agreed.map(({ start, end }) => {
    for (; counted < start; counted++) if (text[counted] === "\n") line++;
    return { line, text: text.slice(start, end) };
  });
  return { code, uncommented, comments };
}
