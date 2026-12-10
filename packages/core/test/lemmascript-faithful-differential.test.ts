import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readdirSync } from "node:fs";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";

import { families, notBuilt, regressionRows, type Call, type Value } from "./support/faithful-cases.ts";

/**
 * Node against Lean: each differential family's programs, and each regression row, run through Node and through the
 * Lean the pinned lsc generates from them, on the same inputs. A family backs the faithful subset's entries that name
 * it: any call whose answers differ fails the test, and so does a family whose Lean doesn't build. A row records what
 * the pinned lsc does with its mistranslation (diverges, agrees, or fails to build), and fails when a pin changes it,
 * so the subset is looked at again; a row whose mistranslation a pin fixed stays refused until a pull request of its
 * own admits it.
 *
 * It needs the pinned lsc and lake on PATH, and a LemmaScript checkout at the pin whose library is built:
 * PDD_KIT_REAL_LEMMASCRIPT=1, and PDD_KIT_LEMMASCRIPT_CHECKOUT naming the checkout. The proofs-lemmascript CI job runs
 * it after it builds the proofs.
 */

const subset = JSON.parse(await readFile(new URL("../src/backends/lemmascript/faithful-subset.json", import.meta.url), "utf8")) as { lsc: { version: string }; entries: { id: string; family: string }[]; minimumCases: number };
const checkout = process.env.PDD_KIT_LEMMASCRIPT_CHECKOUT;
// Asked for and unable to run is a failure, never a skip: a CI job that sets the variable must run the evidence.
const skip = process.env.PDD_KIT_REAL_LEMMASCRIPT === "1" ? false : "set PDD_KIT_REAL_LEMMASCRIPT=1 to run Node against the pinned lsc's Lean";

/** Fails unless the pinned lsc and a LemmaScript checkout are here. */
function needTools() {
    assert.ok(checkout && existsSync(join(checkout, "LemmaScript")), "PDD_KIT_LEMMASCRIPT_CHECKOUT names no LemmaScript checkout");
    const version = execFileSync("lsc", ["version"], { encoding: "utf8", timeout: 60_000 }).trim();
    assert.equal(version, subset.lsc.version, `lsc ${version} is on PATH, not ${subset.lsc.version}, the version faithful-subset.json was checked against`);
}

// ── Values: as Lean writes them, and as Lean prints them ─────────────────────────────────────────────────────────────

/** `value` as a Lean term. */
function leanTerm(value: Value): string {
    if (value === undefined) return "none";
    if (typeof value === "number") return value < 0 ? `(${value})` : String(value);
    if (typeof value === "boolean") return String(value);
    if (typeof value === "string") return leanString(value);
    if (Array.isArray(value)) return `#[${value.map(leanTerm).join(", ")}]`;
    if ("some" in value) return `(some ${leanTerm(value.some as Value)})`;
    if ("variant" in value && "of" in value && typeof value.variant === "string") return `${value.of as string}.${value.variant}`;
    return `{ ${Object.entries(value).map(([field, item]) => `${field} := ${leanTerm(item)}`).join(", ")} }`;
}

const leanString = (text: string) => `"${[...text].map(char => char === "\\" ? "\\\\" : char === "\"" ? "\\\"" : char === "\n" ? "\\n" : char === "\t" ? "\\t" : char).join("")}"`;

/** `value` as Node gets it: an optional's value or nothing, a union member's string. */
function nodeValue(value: Value): unknown {
    if (value === undefined || typeof value !== "object") return value;
    if (Array.isArray(value)) return value.map(nodeValue);
    if ("some" in value) return nodeValue(value.some as Value);
    if ("variant" in value && "of" in value && typeof value.variant === "string") return value.variant;
    return Object.fromEntries(Object.entries(value).map(([field, item]) => [field, nodeValue(item)]));
}

/** What Lean's `repr` prints, read back: numbers, strings, booleans, arrays, options, structures and constructors. */
export function readRepr(text: string): unknown {
    let at = 0;
    const space = () => { while (/\s/.test(text[at] ?? "")) at++; };
    const expect = (token: string) => {
        space();
        if (!text.startsWith(token, at)) throw new Error(`expected ${token} at ${at} in ${text}`);
        at += token.length;
    };
    const value = (): unknown => {
        space();
        const rest = text.slice(at);
        if (rest.startsWith("(")) { at++; const inner = value(); expect(")"); return inner; }
        if (rest.startsWith("#[")) {
            at += 2;
            const items: unknown[] = [];
            space();
            if (text[at] === "]") { at++; return items; }
            for (;;) { items.push(value()); space(); if (text[at] === ",") { at++; continue; } expect("]"); return items; }
        }
        if (rest.startsWith("{")) {
            at++;
            const record: Record<string, unknown> = {};
            for (;;) {
                space();
                const name = /^[A-Za-z_][\w']*/.exec(text.slice(at))?.[0];
                if (!name) throw new Error(`expected a field at ${at} in ${text}`);
                at += name.length;
                expect(":=");
                record[name] = value();
                space();
                if (text[at] === ",") { at++; continue; }
                expect("}");
                return record;
            }
        }
        if (rest.startsWith("\"")) {
            let out = "";
            at++;
            while (text[at] !== "\"") {
                if (at >= text.length) throw new Error(`an unclosed string in ${text}`);
                if (text[at] === "\\") {
                    const escape = text[at + 1]!;
                    const simple: Record<string, string> = { "\\": "\\", "\"": "\"", "n": "\n", "t": "\t", "r": "\r", "'": "'" };
                    if (escape in simple) { out += simple[escape]; at += 2; continue; }
                    if (escape === "x") { out += String.fromCharCode(parseInt(text.slice(at + 2, at + 4), 16)); at += 4; continue; }
                    if (escape === "u") { const close = text.indexOf("}", at); out += String.fromCodePoint(parseInt(text.slice(at + 3, close), 16)); at = close + 1; continue; }
                    throw new Error(`an escape \\${escape} in ${text}`);
                }
                const char = String.fromCodePoint(text.codePointAt(at)!);
                out += char;
                at += char.length;
            }
            at++;
            return out;
        }
        const number = /^-?\d+/.exec(rest)?.[0];
        if (number !== undefined) { at += number.length; return Number(number); }
        const name = /^[A-Za-z_«][\w'.«»-]*/.exec(rest)?.[0];
        if (name === undefined) throw new Error(`can't read ${rest} in ${text}`);
        at += name.length;
        if (name === "true" || name === "false") return name === "true";
        if (name === "none") return undefined;
        if (name === "some") return value();
        // A string-literal union's member, as `Type.member`: the member's string.
        return name.slice(name.lastIndexOf(".") + 1).replace(/[«»]/g, "");
    };
    const out = value();
    space();
    if (at !== text.length) throw new Error(`left over ${text.slice(at)} in ${text}`);
    return out;
}

// ── Running both ─────────────────────────────────────────────────────────────────────────────────────────────────────

type Program = { name: string; source: string; files?: Record<string, string>; file?: string; calls: readonly Call[]; leanArgs?: string };
type Answer = { node: unknown; lean?: unknown; leanError?: string };

/**
 * Runs `programs` through Node and through the Lean the pinned lsc generates: each in a folder of its own for `lsc gen`,
 * then all of them in one Lean file, each in a namespace of its own, with one `#eval` per call printing its method's
 * answer after a marker. Returns each call's two answers, by program and call, and what failed to generate.
 */
async function run(programs: readonly Program[]): Promise<{ answers: Map<string, Answer[]>; generation: Map<string, string> }> {
    const root = await mkdtemp(join(tmpdir(), "pdd-kit-faithful-"));
    try {
        const imports = new Set<string>(["import LemmaScript"]);
        const bodies: string[] = [];
        const generation = new Map<string, string>();
        const answers = new Map<string, Answer[]>();
        for (const [index, program] of programs.entries()) {
            const folder = join(root, `p${index}`);
            const file = program.file ?? "case.ts";
            execFileSync("mkdir", ["-p", folder]);
            for (const [name, text] of Object.entries(program.files ?? {})) await writeFile(join(folder, name), text);
            await writeFile(join(folder, file), program.source);
            const module = await import(pathToFileURL(join(folder, file)).href) as Record<string, (...args: unknown[]) => unknown>;
            answers.set(program.name, program.calls.map(([name, args]) => {
                try {
                    return { node: module[name]!(...args.map(nodeValue)) };
                } catch (error) {
                    return { node: `throws ${error instanceof Error ? error.constructor.name : "a value"}` };
                }
            }));
            try {
                execFileSync("lsc", ["gen", "--backend=lean", file], { cwd: folder, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 300_000 });
            } catch (error) {
                generation.set(program.name, String((error as { stderr?: string }).stderr ?? error).trim());
                continue;
            }
            const stem = basename(file, ".ts");
            const generated = [`${stem}.types.lean`, `${stem}.def.lean`].filter(name => existsSync(join(folder, name)));
            const text = (await Promise.all(generated.map(name => readFile(join(folder, name), "utf8")))).join("\n");
            const kept: string[] = [];
            for (const line of text.split("\n")) {
                if (/^import /.test(line)) { if (!line.includes(`«${stem}.`)) imports.add(line.trim()); }
                else kept.push(line);
            }
            const evals = program.calls.map(([name, args], call) => `#eval IO.println ("@@${index}:${call} " ++ (match (${name} ${program.leanArgs ?? args.map(leanTerm).join(" ")}) with | some v => Std.Format.pretty (repr v) 100000 | none => "<none>"))`);
            bodies.push(`namespace P${index}`, ...kept, ...evals, `end P${index}`, "");
        }
        const lean = join(root, "Faithful.lean");
        const text = [...imports, "", ...bodies].join("\n");
        await writeFile(lean, text);
        // Each program's lines in the file, so an error is told to the program it is in.
        const ranges = new Map<number, [number, number]>();
        text.split("\n").forEach((line, number) => {
            const open = /^namespace P(\d+)$/.exec(line);
            const close = /^end P(\d+)$/.exec(line);
            if (open) ranges.set(Number(open[1]), [number + 1, Infinity]);
            if (close) ranges.get(Number(close[1]))![1] = number + 1;
        });
        let output: string;
        try {
            output = execFileSync("lake", ["env", "lean", lean], { cwd: checkout, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 1_800_000, maxBuffer: 1 << 28 });
        } catch (error) {
            output = `${(error as { stdout?: string }).stdout ?? ""}\n${(error as { stderr?: string }).stderr ?? ""}`;
        }
        const printed = new Map<string, string>();
        for (const line of output.split("\n")) {
            const match = /^@@(\d+:\d+) (.*)$/.exec(line);
            if (match) printed.set(match[1]!, match[2]!);
        }
        // Lean that printed nothing at all didn't run: that is the harness failing, not evidence.
        if (printed.size === 0) throw new Error(`Lean answered no call, so the harness failed:\n${output.slice(-2000)}`);
        const errors = output.split("\n").map(line => /^.*Faithful\.lean:(\d+):\d+: error(.*)$/.exec(line)).filter(match => match !== null).map(match => ({ line: Number(match[1]), text: match[2]!.trim() }));
        for (const [index, program] of programs.entries()) {
            const list = answers.get(program.name)!;
            for (const [call, answer] of list.entries()) {
                const text = printed.get(`${index}:${call}`);
                const [from, to] = ranges.get(index) ?? [0, 0];
                if (text === undefined || text === "<none>") answer.leanError = text ?? errors.find(error => error.line >= from && error.line <= to)?.text ?? "no output";
                else answer.lean = readRepr(text);
            }
        }
        return { answers, generation };
    } finally {
        if (process.env.PDD_KIT_FAITHFUL_KEEP === undefined) await rm(root, { recursive: true, force: true });
        else process.stderr.write(`kept ${root}\n`);
    }
}

/** A call as the list of unbuilt calls names it: the function and its arguments as JSON. */
const callKey = ([name, args]: Call) => `${name}(${args.map(arg => JSON.stringify(arg) ?? "undefined").join(", ")})`;

/** JavaScript's -0, which Lean's integers don't have and `===` doesn't tell from 0, as 0. */
const noNegativeZero = (value: unknown): unknown => Object.is(value, -0) ? 0 : Array.isArray(value) ? value.map(noNegativeZero) : value !== null && typeof value === "object" ? Object.fromEntries(Object.entries(value).map(([field, item]) => [field, noNegativeZero(item)])) : value;

/**
 * The calls whose answers differ, each as one line. A call whose Lean doesn't build gave no answer and is no difference:
 * Lean that doesn't build proves nothing. A method that returns `none` is one, since Node returned.
 */
function differences(program: Program, answers: readonly Answer[]): string[] {
    const out: string[] = [];
    for (const [call, answer] of answers.entries()) {
        const [name, args] = program.calls[call]!;
        const shown = `${name}(${args.map(arg => JSON.stringify(nodeValue(arg))).join(", ")})`;
        if (answer.leanError === "<none>") out.push(`${shown}: Lean's method gave none, Node ${JSON.stringify(answer.node)}`);
        else if (answer.leanError !== undefined) continue;
        else {
            try {
                assert.deepStrictEqual(answer.lean, noNegativeZero(answer.node));
            } catch {
                out.push(`${shown}: Lean ${JSON.stringify(answer.lean)}, Node ${JSON.stringify(answer.node)}`);
            }
        }
    }
    return out;
}

/** Builds the checkout's LemmaScript library, every module of it, which generated Lean imports. */
function buildLibrary() {
    needTools();
    const modules = readdirSync(join(checkout!, "LemmaScript")).filter(name => name.endsWith(".lean")).map(name => `LemmaScript.${basename(name, ".lean")}`);
    execFileSync("lake", ["build", "LemmaScript", ...modules], { cwd: checkout, stdio: "ignore", timeout: 3_600_000 });
}

test("Node and the pinned lsc's Lean answer every call of every differential family the same", { skip, timeout: 3_600_000 }, async t => {
    buildLibrary();
    const programs = Object.entries(families).map(([name, family]) => ({ name, ...family }));
    const { answers, generation } = await run(programs);
    assert.deepEqual([...generation], [], "lsc gen refused a family");
    const found: string[] = [];
    for (const program of programs) for (const line of differences(program, answers.get(program.name)!)) found.push(`${program.name}: ${line}`);
    assert.deepEqual(found, []);
    // Every entry of the subset stands on a family whose Lean answered enough calls, all the same as Node. The programs
    // whose Lean doesn't build (lsc's translation of them is refused at build, so they prove nothing) are exactly the ones
    // listed, so a family's evidence never shrinks unseen.
    const answered = (family: string) => (answers.get(family) ?? []).filter(answer => answer.leanError === undefined).length;
    for (const [name] of Object.entries(families)) t.diagnostic(`${name}: ${answered(name)} of ${answers.get(name)!.length} calls answered by Lean`);
    const unbuilt: Record<string, string[]> = {};
    for (const [name, family] of Object.entries(families)) {
        const calls = family.calls.filter((_, index) => answers.get(name)![index]!.leanError !== undefined).map(callKey);
        if (calls.length) unbuilt[name] = calls;
    }
    assert.deepEqual(unbuilt, notBuilt);
    for (const entry of subset.entries) assert.ok(answered(entry.family) >= subset.minimumCases, `${entry.id}'s family ${entry.family} had only ${answered(entry.family)} calls answered by Lean`);
});

test("each regression row's mistranslation is what it records at the pinned lsc", { skip, timeout: 3_600_000 }, async () => {
    buildLibrary();
    const rows = Object.entries(regressionRows).filter(([, row]) => row.call !== undefined);
    const programs = rows.map(([name, row]) => ({ name, source: row.source, calls: [row.call!], ...row.leanArgs === undefined ? {} : { leanArgs: row.leanArgs } }));
    const { answers, generation } = await run(programs);
    const observed = Object.fromEntries(programs.map(program => {
        if (generation.has(program.name)) return [program.name, "fails"];
        const [answer] = answers.get(program.name)!;
        return [program.name, answer!.leanError !== undefined && answer!.leanError !== "<none>" ? "fails" : differences(program, [answer!]).length ? "diverges" : "agrees"];
    }));
    assert.deepEqual(observed, Object.fromEntries(rows.map(([name, row]) => [name, row.atPin])));
});
