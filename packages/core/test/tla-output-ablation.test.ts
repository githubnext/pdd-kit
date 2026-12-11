import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdir, readFile, rm, writeFile } from "node:fs/promises";
import { delimiter, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { describeTlcOutcome, parseTlcOutput, type TlcOutcome } from "../src/backends/tla/output.ts";
import { tlaToolsPin } from "../src/backends/tla/pins.ts";
import { tlcOverConfigs } from "../src/backends/tla/tlc.ts";

/**
 * An evidence-ablation suite for the TLA+ backend's two readings of a TLC run: parseTlcOutput, whose outcome
 * `pdd-kit tool tla tlc` prints, and the strict TLC command (tlcOverConfigs) that the backend's prove command and CI step
 * run, whose exit status is the backend's verdict. The run is a real one: tla2tools.jar 1.7.4 (TLC 2.19, rev 5a47802) on
 * Temurin 21.0.13.1, checking the Counter spec below with this configuration, captured whole, with the machine's paths,
 * host, cores, heap and process id written as neutral values. Each piece of evidence it holds is taken away in turn,
 * and an error, a violation or a mode that checks less is added in turn. Each must leave neither reading a pass.
 *
 * The verdict is read from the command's exit status, never from `pdd-kit tool tla tlc`'s, which prints the outcome and
 * exits 0 whatever it is.
 */

const counter = "---- MODULE Counter ----\nEXTENDS Naturals, TLC\nCONSTANT Max\nVARIABLE x\nInit == x = 0\nNext == x < Max /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nBounded == x <= Max\nReaches == <>(x = Max)\n====\n";
const config = "\\* Fairness the temporal properties rest on: WF_x(Next)\nCONSTANTS\n    Max = 3\nSPECIFICATION Spec\nINVARIANTS\n    Bounded\nPROPERTIES\n    Reaches\nCHECK_DEADLOCK FALSE\n";
const captured = await readFile(fileURLToPath(new URL("./fixtures/tla/outputs/real-pass.txt", import.meta.url)), "utf8");

const completion = "Model checking completed. No error has been found.\n";
const statistics = "4 states generated, 4 distinct states found, 0 states left on queue.\n";

/**
 * One variant: what TLC printed and how it exited, and the configuration it read, each as the captured run's unless the
 * variant changes it; the outcome parseTlcOutput must give; and the exit status and line the strict command must give.
 */
type Ablation = { name: string; output?: (text: string) => string; exit?: number; config?: (text: string) => string; outcome: TlcOutcome["kind"]; verdict: { exit: number; says?: RegExp } };

const unchecked = (what: string) => new RegExp(`^UNCHECKED: ${what}`, "m");
const printedError = /^FAILED: TLC printed an error or a violation for models\/tla\/Counter\/Counter\.tla with models\/tla\/Counter\/Counter\.cfg, though it exited 0$/m;
const searchedLess = unchecked("TLC ran a simulation or a depth-first search for models/tla/Counter/Counter\\.tla with models/tla/Counter/Counter\\.cfg, which never explores every reachable state$");
const ablations: Ablation[] = [
  // What TLC prints when it has explored every reachable state, taken away.
  { name: "the completion line taken away", output: text => text.replace(completion, ""), outcome: "unchecked", verdict: { exit: 1, says: unchecked("TLC didn't finish exploring the states of models/tla/Counter/Counter\\.tla with models/tla/Counter/Counter\\.cfg$") } },
  { name: "the final count of states taken away", output: text => text.replace(`${statistics}The depth`, "The depth").replace(/^Progress\(4\).*\n/m, ""), outcome: "unchecked", verdict: { exit: 1, says: unchecked("TLC stopped with an unknown number of states left on its queue") } },
  { name: "states left on the queue", output: text => text.replace(new RegExp(`^${statistics.trimEnd().replace(/\./g, "\\.")}$`, "m"), statistics.trimEnd().replace("0 states left", "2 states left")), outcome: "unchecked", verdict: { exit: 1, says: unchecked("TLC stopped with 2 states left on its queue") } },
  // How TLC exited, against what it printed.
  { name: "an exit code of 12, TLC's code for a violation", exit: 12, outcome: "unchecked", verdict: { exit: 1 } },
  { name: "an exit code of 150, TLC's code for a spec it can't parse", exit: 150, outcome: "unchecked", verdict: { exit: 125 } },
  { name: "an exit code of 137, as when TLC is killed", exit: 137, outcome: "unchecked", verdict: { exit: 1 } },
  // What TLC says against a pass, added where it prints its result.
  { name: "an invariant's violation added", output: text => text.replace(completion, "Error: Invariant Bounded is violated.\n"), exit: 12, outcome: "counterexample", verdict: { exit: 1 } },
  { name: "an error added", output: text => text.replace(completion, "Error: TLC threw an unexpected exception.\n"), exit: 75, outcome: "error", verdict: { exit: 1 } },
  { name: "TLC's count of errors added", output: text => `${text}*** Errors: 1\n`, exit: 75, outcome: "error", verdict: { exit: 1 } },
  { name: "a liveness check under symmetry warned of", output: text => text.replace(completion, `Warning: Declaring symmetry during liveness checking is dangerous. Please check liveness without symmetry defined.\n${completion}`), outcome: "unchecked", verdict: { exit: 1, says: unchecked(".*checks temporal properties under SYMMETRY") } },
  // The same, from a TLC that exited 0: what it printed still says it found something, or checked less, so neither
  // reading takes its exit code over its own words.
  { name: "an invariant's violation added, with an exit code of 0", output: text => text.replace(completion, `Error: Invariant Bounded is violated.\n${completion}`), outcome: "counterexample", verdict: { exit: 1, says: printedError } },
  { name: "an error added, with an exit code of 0", output: text => text.replace(completion, `Error: TLC threw an unexpected exception.\n${completion}`), outcome: "error", verdict: { exit: 1, says: printedError } },
  { name: "TLC's count of errors added, with an exit code of 0", output: text => `${text}*** Errors: 1\n`, outcome: "error", verdict: { exit: 1, says: printedError } },
  { name: "a simulation run, with an exit code of 0", output: text => text.replace("Running breadth-first search Model-Checking", "Running Random Simulation"), outcome: "unchecked", verdict: { exit: 1, says: searchedLess } },
  { name: "a depth-first run, with an exit code of 0", output: text => text.replace("Running breadth-first search Model-Checking", "Running depth-first search"), outcome: "unchecked", verdict: { exit: 1, says: searchedLess } },
  // What the configuration checks, read from the configuration itself.
  { name: "a configuration that checks nothing", config: () => "CONSTANTS\n    Max = 3\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n", outcome: "unchecked", verdict: { exit: 1, says: unchecked(".*names no invariant and no property and turns deadlock checking off") } },
  { name: "a configuration that checks a property under SYMMETRY", config: text => `${text}SYMMETRY Perms\n`, outcome: "unchecked", verdict: { exit: 1, says: unchecked(".*checks temporal properties under SYMMETRY") } },
];

test("TLC output ablation: the captured run passes both readings, and each piece of evidence taken away, or a violation, an error or a mode that checks less added, leaves parseTlcOutput's outcome and the strict TLC command's verdict short of a pass", { skip: process.platform === "win32" && "the strict TLC command and the stand-in java are POSIX shell scripts" }, async t => {
  const root = temporary("pdd-kit-tlc-ablation-");
  t.after(() => rm(root, { recursive: true, force: true }));
  // The project: the spec and its configuration where the command's glob finds them.
  const model = join(root, "models", "tla", "Counter");
  await mkdir(model, { recursive: true });
  await writeFile(join(model, "Counter.tla"), counter);
  // The pinned jar the command checks is there before it runs; the stand-in java never opens it.
  const tools = join(root, "tools");
  await mkdir(join(tools, tlaToolsPin.tool, tlaToolsPin.version), { recursive: true });
  await writeFile(join(tools, tlaToolsPin.tool, tlaToolsPin.version, "tla2tools.jar"), "");
  // A java that prints the variant's output and exits with its code, as TLC would have.
  const bin = join(root, "bin");
  await mkdir(bin);
  const replay = join(root, "replay.txt");
  await writeFile(join(bin, "java"), `#!/bin/sh\ncat ${JSON.stringify(replay)}\nexit "$PDD_KIT_TEST_TLC_EXIT"\n`, { mode: 0o755 });
  const command = tlcOverConfigs("models/tla/*/*.cfg", true);

  /** Both readings of a run that printed `output`, exited `exit` and read `cfg`. */
  const read = async (output: string, exit: number, cfg: string) => {
    await writeFile(replay, output);
    await writeFile(join(model, "Counter.cfg"), cfg);
    const outcome = parseTlcOutput(output, { exitCode: exit, config: cfg });
    const ran = spawnSync(command.argv[0]!, command.argv.slice(1), {
      cwd: root, encoding: "utf8",
      env: { ...process.env, PATH: `${bin}${delimiter}${process.env.PATH ?? ""}`, PDD_KIT_TOOLS_HOME: tools, PDD_KIT_TEST_TLC_EXIT: String(exit) },
    });
    return { outcome, verdict: { exit: ran.status, says: `${ran.stdout}${ran.stderr}` } };
  };

  const whole = await read(captured, 0, config);
  assert.deepEqual(whole.outcome, { kind: "pass", generated: 4, distinct: 4, depth: 4 });
  assert.match(describeTlcOutcome(whole.outcome), /^PASS: /);
  assert.equal(whole.verdict.exit, 0, whole.verdict.says);

  /** Each variant either reading took for a pass, or read otherwise than it must. */
  const held: string[] = [];
  for (const ablation of ablations) {
    const output = ablation.output?.(captured) ?? captured;
    assert.notEqual(output, ablation.output === undefined ? undefined : captured, `${ablation.name}: the variant changes what TLC printed`);
    const { outcome, verdict } = await read(output, ablation.exit ?? 0, ablation.config?.(config) ?? config);
    const described = describeTlcOutcome(outcome);
    if (outcome.kind !== ablation.outcome || /^PASS: /.test(described)) held.push(`${ablation.name}: parseTlcOutput gives ${JSON.stringify(outcome)}`);
    if (verdict.exit !== ablation.verdict.exit || (ablation.verdict.says !== undefined && !ablation.verdict.says.test(verdict.says))) held.push(`${ablation.name}: the strict TLC command exits ${verdict.exit}:\n${verdict.says}`);
  }
  assert.deepEqual(held, []);
});
