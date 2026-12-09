import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";

import { testCommand } from "./test-plan.ts";

/** One runner's part of a list: the items at positions `shard - 1`, `shard - 1 + total`, and so on. */
export function part<T>(items: readonly T[], shard: number, total: number): T[] {
  return items.filter((_, index) => index % total === shard - 1);
}

const escapes: Record<string, string> = { n: "\n", t: "\t", r: "\r", b: "\b", f: "\f", v: "\v", "0": "\0" };

/** A string literal's text with its escapes decoded, or undefined for an escape this doesn't decode. */
function decoded(raw: string): string | undefined {
  let text = "";
  for (let index = 0; index < raw.length; index++) {
    const character = raw[index]!;
    if (character !== "\\") {
      text += character;
      continue;
    }
    const escaped = raw[++index];
    if (escaped === undefined) return undefined;
    const hex = escaped === "u" ? /^[0-9a-fA-F]{4}/.exec(raw.slice(index + 1)) : escaped === "x" ? /^[0-9a-fA-F]{2}/.exec(raw.slice(index + 1)) : null;
    if (hex) {
      text += String.fromCharCode(Number.parseInt(hex[0], 16));
      index += hex[0].length;
    } else if (escaped === "u" || escaped === "x" || /[1-9]/.test(escaped)) {
      return undefined;
    } else {
      text += escapes[escaped] ?? escaped;
    }
  }
  return text;
}

/** The names of a test file's top-level tests and suites, when each is written as a string literal. */
export function topLevelNames(text: string): string[] {
  const names: string[] = [];
  for (const match of text.matchAll(/^(?:test|it|describe|suite)(?:\.(?:skip|todo|only))?\(\s*(["'])((?:\\.|(?!\1)[^\\\n])*)\1/gm)) {
    const name = decoded(match[2]!);
    if (name !== undefined) names.push(name);
  }
  return names;
}

function exactly(names: readonly string[]): string {
  return `^(?:${names.map(name => name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("|")})$`;
}

/**
 * The node --test arguments that run one runner's part of some files' top-level tests. Every test runs on exactly one
 * runner: the last one runs whatever the others don't, so a test whose name isn't a string literal still runs there.
 */
export function byName(files: ReadonlyMap<string, readonly string[]>, shard: number, total: number): string[] {
  const named = [...files].flatMap(([file, names]) => names.map(name => ({ file, name })));
  if (total === 1) return [...files.keys()];
  if (shard < total) {
    const names = new Set(part(named, shard, total).map(entry => entry.name));
    const holding = [...files].filter(([, own]) => own.some(name => names.has(name))).map(([file]) => file);
    return names.size === 0 ? [] : [`--test-name-pattern=${exactly([...names])}`, ...holding];
  }
  const others = named.filter((_, index) => index % total !== total - 1).map(entry => entry.name);
  return [...(others.length === 0 ? [] : [`--test-skip-pattern=${exactly([...new Set(others)])}`]), ...files.keys()];
}

function main(argv: readonly string[]): number {
  const [mode, spec, ...files] = argv;
  const [shard, total] = (spec ?? "").split("/").map(Number);
  if (!shard || !total || shard > total || (mode !== "--by-file" && mode !== "--by-name")) {
    console.error("usage: test-shard.ts --by-file SHARD/TOTAL [FILE…] | --by-name SHARD/TOTAL FILE…; --by-file reads a JSON list from TESTS when no file is named");
    return 2;
  }
  const listed = files.length > 0 ? files : (JSON.parse(process.env.TESTS ?? "[]") as string[]);
  const args = mode === "--by-file"
    ? part(listed, shard, total)
    : byName(new Map(listed.map(file => [file, topLevelNames(readFileSync(file, "utf8"))])), shard, total);
  if (args.filter(arg => !arg.startsWith("--")).length === 0) {
    console.log(`Runner ${shard} of ${total} has no tests in its part.`);
    return 0;
  }
  const { flags } = testCommand(readFileSync("package.json", "utf8"));
  const run = spawnSync(process.execPath, [...flags, ...args], { stdio: "inherit" });
  return run.status ?? 1;
}

if (import.meta.main) process.exitCode = main(process.argv.slice(2));
