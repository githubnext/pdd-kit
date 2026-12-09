import { shQuote } from "./shell-words.ts";

/**
 * Shell lines built from a template, where every value is one sh word with its exact characters. `sh` quotes each
 * string it is given with the proved `shQuote`, so no value becomes syntax, a glob, a split or an expansion. Text that
 * `sh`, `sh.raw` or `sh.path` built is inserted as it is, never quoted twice.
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

const shellText = (text: string): ShellText => Object.freeze({ [shellTextBrand]: true as const, text, toString: () => text });

const isShellText = (value: unknown): value is ShellText => typeof value === "object" && value !== null && shellTextBrand in value;
const isShellArgument = (value: unknown): value is ShellArgument => typeof value === "object" && value !== null && shellArgumentBrand in value;

/** Whether the template text before a value lets the value start with `-`: right after `--`, or after an `=`. */
const afterOptionsEnd = (before: string) => /(?:^|\s)--\s+$/.test(before) || before.endsWith("=");

function word(value: ShellWord, before: string): string {
  if (isShellText(value)) return value.text;
  if (isShellArgument(value)) return shQuote(value.value);
  if (value.startsWith("-") && !afterOptionsEnd(before)) {
    throw new Error(`The value ${JSON.stringify(value)} starts with "-", so a program would read it as an option. Put it right after "--", pass a path through sh.path, or mark a flag with sh.arg.`);
  }
  return shQuote(value);
}

/**
 * A shell line from a template. Each interpolated string becomes one quoted sh word, and each array one word per item,
 * separated by spaces. A value that `sh`, `sh.raw` or `sh.path` built goes in as it is. A string that starts with `-`
 * is refused, since a program would read it as an option, unless it comes right after `--` or after an `=`.
 */
export function sh(strings: TemplateStringsArray, ...values: readonly (ShellWord | readonly ShellWord[])[]): ShellText {
  let text = strings[0]!;
  values.forEach((value, index) => {
    const before = text;
    const items: readonly ShellWord[] = Array.isArray(value) ? value : [value as ShellWord];
    text += items.map(item => word(item, before)).join(" ") + strings[index + 1]!;
  });
  return shellText(text);
}

/** Shell syntax inserted as it is. It takes a literal only, which the shell-lines class guard checks at each call. */
sh.raw = (literal: string): ShellText => shellText(literal);

/** A path as an operand, quoted. A relative path that starts with `-` gets `./` before it, so no program reads it as an option. */
sh.path = (path: string): ShellText => shellText(shQuote(path.startsWith("-") ? `./${path}` : path));

/** A value that starts with `-` on purpose, such as a flag a caller passes on. It's still quoted. */
sh.arg = (value: string): ShellArgument => Object.freeze({ [shellArgumentBrand]: true as const, value });
