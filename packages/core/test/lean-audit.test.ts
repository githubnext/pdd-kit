import "./support/setup.ts";
import { leadingImplicits } from "../src/backends/lean-kit/audit-records.ts";
import assert from "node:assert/strict";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { delimiter, join } from "node:path";
import { test } from "node:test";

import { leanAuditProgram, parseLeanAudit, runLeanAudit, runLeanAudits, type LeanAudit } from "../src/backends/lean-kit/audit.ts";
import { temporary } from "./support/hermetic.ts";
import { fakeElanHome } from "./support/lemmascript-project.ts";
import { programFile, writeStandIn } from "./support/stand-in.ts";

const fixture = (name: string) => readFile(new URL(`./fixtures/lean-audit/${name}`, import.meta.url), "utf8");
const captured = await fixture("audit-output.jsonl");
const capturedAudit = (stdout = captured): LeanAudit => {
  const parsed = parseLeanAudit(stdout, ["Probe"]);
  return { command: "lake env lean --run PddKitAudit.lean Probe", exit_code: 0, output: "", timed_out: false, ...parsed, ok: !parsed.problems.length };
};
const scratch = () => temporary("pdd-kit-lean-audit-");

test("audit output that is cut short, garbled, repeated or missing a module is a problem", () => {
  const lines = captured.trimEnd().split("\n");
  assert.deepEqual(parseLeanAudit(lines.slice(0, -1).join("\n"), ["Probe"]).problems, ["the audit didn't finish: its closing count is missing"]);
  assert.deepEqual(parseLeanAudit([...lines.slice(0, 5), ...lines.slice(6)].join("\n"), ["Probe"]).problems, ["the audit printed 35 constants but counted 36"]);
  assert.match(parseLeanAudit(["not json", ...lines].join("\n"), ["Probe"]).problems[0]!, /^line 1 isn't JSON/);
  const repeated = parseLeanAudit([lines[3]!, ...lines.slice(0, -1), '{"constants":37}'].join("\n"), ["Probe"]).problems;
  assert.equal(repeated.length, 1);
  assert.match(repeated[0]!, /^the audit printed .+ twice$/);
  assert.deepEqual(parseLeanAudit(captured, ["Probe", "Mathlib"]).problems, ["Mathlib isn't one of this project's built modules, so the audit didn't read it"]);
  const states = (theorem: string, def: string) => JSON.stringify({ states: { theorem, def } });
  assert.deepEqual(parseLeanAudit([...lines.slice(0, -1), states("Probe.missing.spec", "Probe.missing.spec_triple"), lines.at(-1)!].join("\n"), ["Probe"]).problems, ["the audit says Probe.missing.spec states Probe.missing.spec_triple, but didn't print Probe.missing.spec"]);
  const twice = [...lines.slice(0, -1), states("Probe.x.spec", "Probe.x.spec_triple"), states("Probe.x.spec", "Probe.y.spec_triple"), lines.at(-1)!].join("\n");
  assert.match(parseLeanAudit(twice, ["Probe"]).problems.join("\n"), /isn't an audit record/, "a theorem states one def at most, across the lines the reader reads");
  const distinct = [...lines.slice(0, -1), states("Probe.x.spec", "Probe.x.spec_triple"), states("Probe.y.spec", "Probe.y.spec_triple"), lines.at(-1)!].join("\n");
  assert.deepEqual([...parseLeanAudit(distinct, ["Probe"]).states.keys()], ["Probe.x.spec", "Probe.y.spec"], "the reader takes each theorem's first states pair");
});

test("runLeanAudit reads the audit program's whole output and fails on a nonzero exit", async () => {
  const dir = await scratch();
  const bin = join(dir, "bin");
  await mkdir(bin);
  await writeFile(join(dir, "printed.txt"), captured);
  // A lake on PATH that isn't the pinned toolchain's, which the audit must pass over for the pinned toolchain's own.
  writeStandIn(join(bin, "lake"), `#!/bin/sh\necho "a lake on PATH" > ${JSON.stringify(join(dir, "args.txt"))}\nexit 1\n`);
  const options = { signal: AbortSignal.timeout(30_000), timeoutMs: 10_000, modules: ["Probe"] };
  const elanHome = await fakeElanHome(`#!/bin/sh\necho "$@" > ${JSON.stringify(join(dir, "args.txt"))}\ncat ${JSON.stringify(join(dir, "printed.txt"))}\nexit \${FAKE_EXIT:-0}\n`);
  await writeFile(join(dir, "lean-toolchain"), "leanprover/lean4:v4.30.0\n");
  const refused = await runLeanAudit(dir, { ...options, env: { ...process.env, ELAN_HOME: elanHome, PATH: `${bin}${delimiter}${process.env.PATH}` } });
  assert.equal(refused.ok, false);
  assert.match(refused.problems[0]!, /lean-toolchain names leanprover\/lean4:v4\.30\.0, not leanprover\/lean4:v4\.34\.0, the toolchain PDD Kit pins and checks, so elan didn't run and downloaded nothing/);
  assert.equal(await readFile(join(dir, "args.txt"), "utf8").catch(() => undefined), undefined, "lake never ran");
  await writeFile(join(dir, "lean-toolchain"), "leanprover/lean4:v4.34.0\n");
  const run = await runLeanAudit(dir, { ...options, env: { ...process.env, ELAN_HOME: elanHome, PATH: `${bin}${delimiter}${process.env.PATH}` } });
  assert.equal(run.ok, true, run.problems.join("\n"));
  assert.deepEqual(run.constants, capturedAudit().constants);
  assert.equal(run.output, "36 constants in Probe.Macros, Probe");
  // The pinned toolchain's own lean, by its absolute path: `lake env` puts the workspace's bin folders first on PATH.
  assert.equal((await readFile(join(dir, "args.txt"), "utf8")).trim(), `env ${join(elanHome, "toolchains", "leanprover--lean4---v4.34.0", "bin", programFile("lean"))} --run ${leanAuditProgram} Probe`);
  const failed = await runLeanAudit(dir, { ...options, env: { ...process.env, ELAN_HOME: elanHome, PATH: `${bin}${delimiter}${process.env.PATH}`, FAKE_EXIT: "1" } });
  assert.deepEqual([failed.ok, failed.problems], [false, ["the audit exited 1"]]);
});

test("runLeanAudits audits a package's files in one run, each as runLeanAudit would alone, and alone after a run it can't credit", async () => {
  const dir = await scratch();
  await writeFile(join(dir, "lean-toolchain"), "leanprover/lean4:v4.34.0\n");
  await writeFile(join(dir, "printed.txt"), captured);
  const frame = (request: number) => [JSON.stringify({ modules: ["Probe"], request }), captured.trimEnd(), JSON.stringify({ replayed: request })];
  await writeFile(join(dir, "batch.txt"), [...frame(0), ...frame(1), JSON.stringify({ requests: 2 }), ""].join("\n"));
  const runs = join(dir, "runs.txt");
  // lake env <lean> --run <program> <args>: the whole batch for --request, else one audit alone.
  const elanHome = await fakeElanHome(`#!/bin/sh\necho "$5" >> ${JSON.stringify(runs)}\nif [ "$5" = --request ]; then cat ${JSON.stringify(join(dir, "batch.txt"))}; exit \${BATCH_EXIT:-0}; fi\ncat ${JSON.stringify(join(dir, "printed.txt"))}\n`);
  const options = { signal: AbortSignal.timeout(30_000), timeoutMs: 10_000 };
  const env = { ...process.env, ELAN_HOME: elanHome };
  const alone = await runLeanAudit(dir, { ...options, modules: ["Probe"], env });
  assert.equal(alone.ok, true, alone.problems.join("\n"));
  await writeFile(runs, "");
  assert.deepEqual(await runLeanAudits(dir, { ...options, requests: [["Probe"], ["Probe"]], env }), [alone, alone]);
  assert.deepEqual((await readFile(runs, "utf8")).trim().split("\n"), ["--request"], "one run for both");
  await writeFile(runs, "");
  assert.deepEqual(await runLeanAudits(dir, { ...options, requests: [["Probe"], ["Probe"]], env: { ...env, BATCH_EXIT: "3" } }), [alone, alone]);
  assert.deepEqual((await readFile(runs, "utf8")).trim().split("\n"), ["--request", "Probe", "Probe"], "the run exited 3, so each audit ran alone");
});

test("the implicit binders a printed type starts with are read before its first explicit one, whatever brackets their types hold", () => {
  const read = (type: string) => leadingImplicits(type);
  assert.deepEqual(read("∀ (x : Int), @LE.le.{0} Int Int.instLEInt (up x) limt"), []);
  assert.deepEqual(read("@Eq.{1} Nat three (nat_lit 3)"), []);
  assert.deepEqual(read("∀ {limt other : Int} (x : Int), P"), [{ name: "limt", type: "Int" }, { name: "other", type: "Int" }]);
  assert.deepEqual(read("∀ {T : Type} (xs : Array.{0} T), P"), [{ name: "T", type: "Type" }]);
  assert.deepEqual(read("∀ {f : {n : Nat} → Fin n} {«a b» : Int}, P"), [{ name: "f", type: "{n : Nat} → Fin n" }, { name: "«a b»", type: "Int" }]);
  assert.deepEqual(read("∀ (x : Int) {y : Int}, P"), [], "only what comes before the parameters is Lean's own");
  assert.equal(read("∀ {limt"), undefined);
});
