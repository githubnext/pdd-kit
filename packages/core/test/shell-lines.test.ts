import "./support/setup.ts";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

import { sh } from "../src/shell-lines.ts";

/**
 * Values a caller can pass that a shell would read as something else unquoted: quotes, `$`, a backtick, a backslash,
 * a newline, glob characters, a leading `-`, `=` (a command lookup in zsh), `~`, braces, operators, non-ASCII text
 * with the Turkish dotted and dotless i, and the empty value.
 */
const values = ["", " ", "a b", "'", "it's", "\"", "$x", "${x}", "$(echo x)", "`echo x`", "\\", "a\\nb", "\n", "a\nb", "\t", "*", "?", "[a]", "-x", "--x", "=Z", "=", "~", "~root", "{a,b}", "!", "#c", ";", "&", "|", "<", ">", "(", ")", "\u00e9", "\u0130", "\u0131", "\u{1F600}", "%s", "-n"];

const posix = process.platform === "win32" ? "the lines run in a POSIX shell" : false;
/** The shells here, each with the arguments that keep its startup files out. zsh runs in its own mode, not as sh. */
const shells = [["/bin/sh"], ["/usr/bin/dash"], ["/bin/bash", "--norc", "--noprofile"], ["/bin/bash", "--posix", "--norc", "--noprofile"], ["/bin/zsh", "-f"], ["/usr/bin/busybox", "sh"]]
  .filter(([program, ...rest]) => spawnSync(program!, [...rest, "-c", "exit 0"]).status === 0);

/** The words `shell` passes to a program for `line`, read back with printf from the positional parameters. */
function argv(shell: string[], line: string): string[] {
  const script = `${line}\nfor a do printf '%s\\000' "$a"; done\n`;
  const result = spawnSync(shell[0]!, [...shell.slice(1), "-s"], { input: script, env: { PATH: "/usr/bin:/bin", LC_ALL: "C" }, encoding: "utf8" });
  assert.equal(result.status, 0, `${shell.join(" ")}: ${result.error ?? result.stderr}`);
  return result.stdout.split("\0").slice(0, -1);
}

test("each shell passes every value sh interpolates as exactly one word with its exact text, zsh included", { skip: posix }, () => {
  assert.ok(shells.length > 0);
  if (process.platform === "darwin") assert.ok(shells.some(([program]) => program === "/bin/zsh"), "macOS has zsh, so its = and ~ readings are checked");
  for (const shell of shells) {
    for (const value of values) assert.deepEqual(argv(shell, `${sh`set -- ${value}`}`), [value], `${shell.join(" ")} ${JSON.stringify(value)}`);
    assert.deepEqual(argv(shell, `${sh`set -- ${values}`}`), values, `${shell.join(" ")}, one word per array item`);
  }
});

test("a value that starts with - is refused unless it comes right after -- or after =, sh.path makes a relative path start with ./, and sh.arg passes a flag on", () => {
  assert.throws(() => sh`rm ${"-rf"}`, /starts with "-"/);
  assert.throws(() => sh`grep x ${["a", "-v"]}`, /starts with "-"/);
  assert.equal(sh`rm -- ${"-rf"}`.text, "rm -- '-rf'");
  assert.equal(sh`tool --out=${"-o"}`.text, "tool --out='-o'");
  assert.equal(sh`rm ${sh.path("-rf")} ${sh.path("/a b")}`.text, "rm './-rf' '/a b'");
  assert.equal(sh`cc ${sh.arg("-O2")}`.text, "cc '-O2'");
});

test("text sh, sh.raw or sh.path built goes into another sh template as it is, never quoted twice", () => {
  const inner = sh`cd ${"a b"}`;
  assert.equal(sh`(${inner} && make) ${sh.raw("2>/dev/null")}`.text, "(cd 'a b' && make) 2>/dev/null");
  assert.equal(sh`for f in ${[sh.path("x.ts"), "y z"]}; do :; done`.text, "for f in 'x.ts' 'y z'; do :; done");
  assert.equal(String(sh`echo ${"it's"}`), "echo 'it'\\''s'");
});
