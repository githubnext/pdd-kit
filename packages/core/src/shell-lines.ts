import { shQuote } from "./shell-words.ts";

/**
 * Shell lines built from a template, where every value is one sh word with its exact characters. `sh` quotes each
 * string it is given with the proved `shQuote`, so no value becomes syntax, a glob, a split or an expansion. Text that
 * `sh`, `sh.raw` or `sh.path` built is inserted as it is, never quoted twice.
 *
 * `sh` reads the template as a POSIX shell does, as far as quoting goes, so a value only ever lands where the shell reads
 * a word: never inside quotes, a comment, backticks, an arithmetic or parameter expansion, or a here-document.
 */

const shellTextBrand: unique symbol = Symbol("shell text");
const shellArgumentBrand: unique symbol = Symbol("shell argument");

/** Shell text that `sh`, `sh.raw` or `sh.path` built. Another `sh` template inserts it as it is. */
export interface ShellText {
  readonly [shellTextBrand]: true;
  readonly text: string;
  toString(): string;
}

/** A value that starts with `-` on purpose, such as a flag, which `sh` quotes but doesn't refuse. */
interface ShellArgument {
  readonly [shellArgumentBrand]: true;
  readonly value: string;
}

type ShellWord = string | ShellText | ShellArgument;

/**
 * Where the shell reader is. A command frame is the top level or the inside of `$(…)` or `(…)`, where the shell reads
 * words. Of the word it is reading, it keeps whether the word has started, its unquoted text (to tell a `--` word),
 * whether any of it was quoted, whether it is a redirection's operand, and how many literal characters it holds since
 * its last expansion: a parameter, a command substitution or a glob can be empty or split the word, so only literal
 * characters after the last one keep a value from starting a word. Of the simple command, it keeps whether a `--` word
 * ended its options.
 */
type CommandFrame = {
  kind: "command"; nested: boolean; started: boolean; word: string; quoted: boolean; literal: number; redirect: boolean; optionsEnded: boolean;
};
type Frame =
  | CommandFrame
  | { kind: "single" | "double"; owner: CommandFrame }
  | { kind: "backtick" | "comment" | "parameter" | "escape" }
  | { kind: "arithmetic"; depth: number };

/** How many characters the parameter expansion `$name`, `$1` or `$@` at `text[i]` takes; a lone `$` counts as one. */
function parameterLength(text: string, i: number): number {
  const name = /^[A-Za-z_][A-Za-z0-9_]*|^[0-9@*#?$!-]/.exec(text.slice(i + 1));
  return 1 + (name?.[0].length ?? 0);
}

/** A POSIX shell's reading of quotes, comments and expansions, fed the line's text piece by piece. */
class ShellReader {
  private readonly frames: Frame[] = [this.command(false)];

  private command(nested: boolean): CommandFrame {
    return { kind: "command", nested, started: false, word: "", quoted: false, literal: 0, redirect: false, optionsEnded: false };
  }

  private get top(): Frame {
    return this.frames[this.frames.length - 1]!;
  }

  /** The command frame where the next character would be read as part of a word, or undefined inside quotes and the like. */
  wordFrame(): CommandFrame | undefined {
    return this.top.kind === "command" ? this.top : undefined;
  }

  /** Whether every quote, expansion, comment and escape the text opened is closed. */
  balanced(): boolean {
    return this.frames.length === 1;
  }

  private endWord(frame: CommandFrame) {
    if (!frame.started) return;
    if (frame.redirect) frame.redirect = false;
    else if (frame.word === "--" && !frame.quoted) frame.optionsEnded = true;
    Object.assign(frame, { started: false, word: "", quoted: false, literal: 0 });
  }

  private endCommand(frame: CommandFrame) {
    this.endWord(frame);
    frame.redirect = false;
    frame.optionsEnded = false;
  }

  /** Reads the expansion `$…` at `text[i]`, opening `$(`, `$((` or `${`; returns how many characters it read. */
  private expansion(text: string, i: number): number {
    if (text[i + 1] === "(" && text[i + 2] === "(") {
      this.frames.push({ kind: "arithmetic", depth: 2 });
      return 3;
    }
    if (text[i + 1] === "(") {
      this.frames.push(this.command(true));
      return 2;
    }
    if (text[i + 1] === "{") {
      this.frames.push({ kind: "parameter" });
      return 2;
    }
    return parameterLength(text, i);
  }

  feed(text: string): void {
    for (let i = 0; i < text.length;) {
      const c = text[i]!;
      const frame = this.top;
      switch (frame.kind) {
        case "escape":
          this.frames.pop();
          i++;
          break;
        case "single":
          if (c === "'") this.frames.pop();
          else frame.owner.literal++;
          i++;
          break;
        case "double":
          if (c === "\"") this.frames.pop();
          else if (c === "$") {
            frame.owner.literal = 0;
            i += this.expansion(text, i);
            break;
          } else if (c === "`") {
            frame.owner.literal = 0;
            this.frames.push({ kind: "backtick" });
          } else {
            frame.owner.literal++;
            if (c === "\\") this.frames.push({ kind: "escape" });
          }
          i++;
          break;
        case "backtick":
          if (c === "\\") this.frames.push({ kind: "escape" });
          else if (c === "`") this.frames.pop();
          i++;
          break;
        case "comment":
          if (c === "\n") this.frames.pop();
          else i++;
          break;
        case "arithmetic":
          if (c === "(") frame.depth++;
          else if (c === ")" && --frame.depth === 0) this.frames.pop();
          i++;
          break;
        case "parameter":
          if (c === "}") this.frames.pop();
          else if (c === "\\") this.frames.push({ kind: "escape" });
          else if (c === "'" || c === "\"") this.frames.push({ kind: c === "'" ? "single" : "double", owner: this.command(true) });
          else if (c === "$") {
            i += this.expansion(text, i);
            break;
          }
          i++;
          break;
        case "command":
          i += this.readCommand(frame, text, i);
          break;
      }
    }
  }

  /** Reads one character, or one operator or expansion, at `text[i]` in a command frame; returns how many it read. */
  private readCommand(frame: CommandFrame, text: string, i: number): number {
    const c = text[i]!;
    const next = text[i + 1];
    if (c === "'" || c === "\"") {
      Object.assign(frame, { started: true, quoted: true });
      this.frames.push({ kind: c === "'" ? "single" : "double", owner: frame });
    } else if (c === "\\") {
      // A backslash before a newline joins the lines; before any other character, it makes that character literal.
      if (next !== "\n") Object.assign(frame, { started: true, word: `${frame.word}\\`, literal: frame.literal + 1 });
      this.frames.push({ kind: "escape" });
    } else if (c === "`") {
      Object.assign(frame, { started: true, literal: 0 });
      this.frames.push({ kind: "backtick" });
    } else if (c === "$") {
      Object.assign(frame, { started: true, word: `${frame.word}$`, literal: 0 });
      return this.expansion(text, i);
    } else if (c === "#" && !frame.started) {
      this.frames.push({ kind: "comment" });
    } else if (c === " " || c === "\t") {
      this.endWord(frame);
    } else if (c === "\n" || c === ";" || c === "&" || c === "|") {
      this.endCommand(frame);
    } else if (c === "(") {
      this.endCommand(frame);
      this.frames.push(this.command(true));
    } else if (c === ")") {
      this.endCommand(frame);
      if (frame.nested) this.frames.pop();
    } else if (c === "<" && next === "<") {
      throw new Error("sh doesn't build here-documents: a value in one would be read as the document's text, not as a word. Pass the text through a file or printf '%s' instead.");
    } else if (c === "<" || c === ">") {
      // A redirection: the word after it is its operand, never an option or a `--`. `>&`, `<&`, `>>`, `>|` and `<>` are one operator.
      this.endWord(frame);
      frame.redirect = true;
      if (next === "&" || next === ">" || next === "|") return 2;
    } else {
      // A glob or a tilde can expand to a name that starts with `-`, as a parameter can.
      Object.assign(frame, { started: true, word: frame.word + c, literal: "*?[~".includes(c) ? 0 : frame.literal + 1 });
    }
    return 1;
  }
}

const shellText = (text: string): ShellText => Object.freeze({ [shellTextBrand]: true as const, text, toString: () => text });

const isShellText = (value: unknown): value is ShellText => typeof value === "object" && value !== null && shellTextBrand in value;
const isShellArgument = (value: unknown): value is ShellArgument => typeof value === "object" && value !== null && shellArgumentBrand in value;

/** Text that leaves nothing open, checked as a POSIX shell reads it. */
function balancedText(text: string): ShellText {
  const reader = new ShellReader();
  reader.feed(text);
  if (!reader.balanced()) throw new Error(`Shell text must close every quote, expansion, comment and escape it opens: ${JSON.stringify(text)}`);
  return shellText(text);
}

/** The text that puts `value` into the line at `reader`'s position, where the shell reads a word. */
function word(value: ShellWord, reader: ShellReader): string {
  const frame = reader.wordFrame();
  if (!frame) {
    throw new Error(`sh puts a value only where the shell reads a word, never inside quotes, a comment, backticks, or an arithmetic or parameter expansion: ${JSON.stringify(isShellText(value) ? value.text : isShellArgument(value) ? value.value : value)}`);
  }
  if (isShellText(value)) return value.text;
  if (isShellArgument(value)) return shQuote(value.value);
  if (value.startsWith("-") && frame.literal === 0 && !(frame.optionsEnded && !frame.redirect)) {
    throw new Error(`The value ${JSON.stringify(value)} starts with "-", so a program would read it as an option. Put it after a "--" word, pass a path through sh.path, or mark a flag with sh.arg.`);
  }
  return shQuote(value);
}

/**
 * A shell line from a template. Each interpolated string becomes one quoted sh word, and each array one word per item,
 * separated by spaces. A value that `sh`, `sh.raw` or `sh.path` built goes in as it is. A value goes only where the
 * shell reads a word, and the template must close every quote and expansion it opens. A string that starts with `-` is
 * refused where it would start a word, since a program would read it as an option, unless a `--` word came before it in
 * the same command. A word starts again after an expansion or a glob, which can be empty or split it, and a redirection's
 * operand is never a `--`.
 */
export function sh(strings: TemplateStringsArray, ...values: readonly (ShellWord | readonly ShellWord[])[]): ShellText {
  const reader = new ShellReader();
  let text = "";
  const add = (piece: string) => {
    reader.feed(piece);
    text += piece;
  };
  add(strings[0]!);
  values.forEach((value, index) => {
    const items: readonly ShellWord[] = Array.isArray(value) ? value : [value as ShellWord];
    items.forEach((item, at) => {
      if (at > 0) add(" ");
      add(word(item, reader));
    });
    add(strings[index + 1]!);
  });
  if (!reader.balanced()) throw new Error(`An sh template must close every quote, expansion, comment and escape it opens: ${JSON.stringify(text)}`);
  return shellText(text);
}

/** Shell syntax inserted as it is. It takes a literal only, which the shell-lines class guard checks at each call. */
sh.raw = (literal: string): ShellText => balancedText(literal);

/** A path as an operand, quoted. A relative path that starts with `-` gets `./` before it, so no program reads it as an option. */
sh.path = (path: string): ShellText => shellText(shQuote(path.startsWith("-") ? `./${path}` : path));

/** A value that starts with `-` on purpose, such as a flag a caller passes on. It's still quoted. */
sh.arg = (value: string): ShellArgument => Object.freeze({ [shellArgumentBrand]: true as const, value });
