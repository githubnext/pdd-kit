import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { load } from "js-yaml";

import { checkerChange, gateTargets, leanHeaderImports, provesEverything, runnerParts, runnerPlace, runnerUnits, touchedUnits, unitGroups, type Repository, type Targets } from "../.github/scripts/unit-shards.ts";
import { toolsHome } from "../packages/core/src/backends/install.ts";
import { lscPin } from "../packages/core/src/backends/lemmascript/lsc.ts";
import { lscTypeScript } from "../packages/core/src/backends/lemmascript/trust.ts";

const files: Record<string, string> = {
  "packages/core/src/folder-rules.ts": `export const inside = 1;\n`,
  "packages/core/src/folder-rules.test.ts": `import { inside } from "./folder-rules.ts";\n`,
  "packages/core/src/path-rules.ts": `import { inside } from "./folder-rules.ts";\nexport const path = inside;\n`,
  "packages/core/src/path-rules.test.ts": `import { path } from "./path-rules.ts";\n`,
  "packages/core/src/slug-rules.ts": `export const slug = 1;\n`,
  "packages/core/src/slug-rules.test.ts": `import { slug } from "./slug-rules.ts";\n`,
  "packages/core/src/plain.ts": `import { slug } from "./slug-rules.ts";\nexport const plain = slug;\n`,
  "packages/core/src/name-rules.ts": `import { plain } from "./plain.ts";\nexport const named = "slug-rules.ts";\n`,
};
const repository = { files: Object.keys(files), read: (path: string) => files[path] ?? "" };
const units = Object.keys(files).filter(path => path !== "packages/core/src/plain.ts");

/** A stand-in for the gate's resolution in these trees: each relative import of a tracked file by its own path. */
const relativeTargets = (repository: Repository): Targets => file => [...repository.read(file).matchAll(/from "(\.[^"]+)"/g)]
  .map(match => join(file, "..", match[1]!).split("\\").join("/"))
  .filter(path => repository.files.includes(path));

test("a unit shares a group with each unit it imports from, and theirs in turn, but not with one it reaches through another module or names", () => {
  const groups = unitGroups(repository, units, relativeTargets(repository)).map(group => [...group].sort()).sort((left, right) => left[0]!.localeCompare(right[0]!));
  assert.deepEqual(groups, [
    ["packages/core/src/folder-rules.test.ts", "packages/core/src/folder-rules.ts", "packages/core/src/path-rules.test.ts", "packages/core/src/path-rules.ts"],
    ["packages/core/src/name-rules.ts"],
    ["packages/core/src/slug-rules.test.ts", "packages/core/src/slug-rules.ts"],
  ]);
});

test("runners share the groups, every unit on exactly one runner, the largest group first to the runner with the fewest", () => {
  const groups = [["a", "b", "c"], ["d"], ["e", "f"], ["g"]];
  const parts = runnerParts(groups, 3);
  assert.deepEqual(parts, [["a", "b", "c"], ["e", "f"], ["d", "g"]]);
  assert.deepEqual(parts.flat().sort(), ["a", "b", "c", "d", "e", "f", "g"]);
  assert.deepEqual(runnerParts(groups, 6).filter(part => part.length === 0).length, 2);
});

test("the runners' parts hold every tracked .def.lean exactly once, one with no TypeScript file beside it included", () => {
  const generated = {
    ...files,
    "packages/core/src/folder-rules.def.lean": "",
    "packages/core/src/path-rules.def.lean": "",
    "packages/core/src/slug-rules.def.lean": "",
    "packages/core/src/orphan.def.lean": "",
  };
  const repository = { files: Object.keys(generated), read: (path: string) => generated[path as keyof typeof generated] ?? "" };
  for (const total of [1, 2, 3, 5]) {
    const parts = Array.from({ length: total }, (_, index) => [...runnerUnits(repository, index + 1, total, relativeTargets(repository)).mine]);
    assert.deepEqual(parts.flat().sort(), Object.keys(generated).filter(file => file.endsWith(".def.lean")).sort(), `${total} runners`);
  }
});

test("a runner's place is two whole numbers from 1, its own at most the total", () => {
  assert.deepEqual(runnerPlace("2/5"), { shard: 2, total: 5 });
  for (const text of ["-1/5", "0/5", "6/5", "1/0", "1.5/5", "2", "", "2/5/1"]) assert.equal(runnerPlace(text), undefined, text);
});

test("test.yml starts one LemmaScript runner for each place unit-shards.ts is given", () => {
  const workflow = load(readFileSync(join(import.meta.dirname, "..", ".github", "workflows", "test.yml"), "utf8")) as {
    jobs: Record<string, { strategy?: { matrix?: { shard?: number[] } }; steps: { run?: string }[] }>;
  };
  const job = workflow.jobs["proofs-lemmascript"]!;
  const step = job.steps.find(entry => entry.run?.startsWith("node .github/scripts/unit-shards.ts "));
  const total = Number(/\/(\d+)$/.exec(step?.run ?? "")?.[1]);
  assert.ok(total >= 1, "the unit-shards step names its total");
  assert.deepEqual(job.strategy?.matrix?.shard, Array.from({ length: total }, (_, index) => index + 1));
});

/** The TypeScript compiler the pinned lsc carries, where pdd-kit installed it, or why the test that needs it skips. */
const ts = lscTypeScript({ PATH: join(toolsHome(), "lemmascript", lscPin.version, "node_modules", ".bin") });

test("units group by their imports as the trust gate resolves them, with the pinned lsc's own TypeScript: a ./unit.js names unit.ts", { skip: ts === undefined ? `the pinned lsc ${lscPin.version} isn't installed in ${toolsHome()}` : false }, () => {
  const tree: Record<string, string> = {
    "tsconfig.json": JSON.stringify({ compilerOptions: { module: "nodenext", moduleResolution: "nodenext", allowImportingTsExtensions: true } }),
    "packages/core/src/folder-rules.ts": `export const inside = 1;\n`,
    "packages/core/src/path-rules.ts": `import { inside } from "./folder-rules.js";\nexport const path = inside;\n`,
    "packages/core/src/slug-rules.ts": `export const slug = 1;\n`,
    "packages/core/src/slug-rules.test.ts": `import { slug } from "./slug-rules.ts";\n`,
    "packages/core/src/loose.ts": `import { inside } from "../elsewhere/folder-rules.js";\nexport const loose = inside;\n`,
    "packages/lib/package.json": JSON.stringify({ name: "@example/lib", exports: { "./shared.ts": "./src/shared.ts" } }),
    "packages/lib/src/shared.ts": `export const shared = 1;\n`,
    "packages/core/src/uses-lib.ts": `import { shared } from "@example/lib/shared.ts";\nimport { readFileSync } from "node:fs";\nimport { gone } from "./computed-elsewhere.ts";\nconst later = await import(process.env.WHICH!);\nexport const both = [shared, readFileSync, gone, later];\n`,
  };
  const repository = { files: Object.keys(tree), read: (path: string) => tree[path] ?? "" };
  const units = ["packages/core/src/folder-rules.ts", "packages/core/src/path-rules.ts", "packages/core/src/slug-rules.ts", "packages/core/src/slug-rules.test.ts", "packages/core/src/loose.ts"];
  const targets = gateTargets(ts!, repository, "/repository");
  assert.deepEqual(targets("packages/core/src/uses-lib.ts"), ["packages/lib/src/shared.ts"], "a workspace package's name leads to the file its package.json exports");
  assert.deepEqual(targets.unresolved!("packages/core/src/uses-lib.ts"), ["a module named at run time", "node:fs", "./computed-elsewhere.ts"], "a module that leads to no tracked file is named, and so is one named at run time");

  const groups = unitGroups(repository, units, gateTargets(ts!, repository, "/repository")).map(group => [...group].sort()).sort((left, right) => left[0]!.localeCompare(right[0]!));
  assert.deepEqual(groups, [
    ["packages/core/src/folder-rules.ts", "packages/core/src/path-rules.ts"],
    ["packages/core/src/loose.ts"],
    ["packages/core/src/slug-rules.test.ts", "packages/core/src/slug-rules.ts"],
  ]);
});

test("a pull request proves every unit when it changes CI, the trust gate, the proof backends, a Lake package, the dependencies or tsconfig, or deletes a TypeScript or Lean file", () => {
  const change = (path: string, deleted = false) => [{ path, deleted }];
  for (const path of [".github/workflows/native-prebuilds.yml", ".github/pdd-kit/trust-gate.mjs", "packages/core/src/backends/trust-kit/body.mjs", "packages/core/src/backends/lemmascript/trust.ts", "packages/core/src/backends/lean/pins.ts", "packages/core/src/backends/lean-kit/audit.ts", "lakefile.lean", "verified/lemmascript/lakefile.toml", "lean-toolchain", "lake-manifest.json", "package.json", "package-lock.json", "tsconfig.json", "tsconfig.build.json"]) {
    assert.notEqual(provesEverything(change(path)), undefined, path);
  }
  assert.match(provesEverything(change("packages/core/src/old-rules.ts", true))!, /deletes packages\/core\/src\/old-rules\.ts/);
  assert.match(provesEverything(change("packages/core/src/old-rules.def.lean", true))!, /deletes/);
  for (const path of ["packages/core/src/slug-rules.ts", "packages/core/src/slug-rules.proof.lean", "README.md", "docs/guide.md", "packages/core/src/cli.ts"]) assert.equal(provesEverything(change(path)), undefined, path);
  assert.equal(provesEverything(change("docs/old.md", true)), undefined, "a deleted file no unit can import");
  for (const path of ["packages/core/src/old.js", "packages/core/src/old.mjs", "packages/core/src/old.cjs", "packages/core/src/view.tsx", "packages/core/src/view.jsx", "packages/core/src/old.cts"]) assert.match(provesEverything(change(path, true))!, /deletes/, path);
});

test("a change touches a unit through its own TypeScript or Lean files, or a module its imports reach, however deep; a Lean file named after no unit, such as a //@ lean-module's, touches every unit", () => {
  const tree: Record<string, string> = {
    ...files,
    "packages/core/src/helper.ts": `export const helper = 1;\n`,
    "packages/core/src/deep.ts": `import { helper } from "./helper.ts";\nexport const deep = helper;\n`,
    "packages/core/src/slug-rules.ts": `import { deep } from "./deep.ts";\nexport const slug = deep;\n`,
    "packages/core/src/slug-rules.def.lean": "", "packages/core/src/slug-rules.test.def.lean": "", "packages/core/src/slug-rules.test.proof.lean": "",
    "packages/core/src/name-rules.def.lean": "",
    "packages/core/src/folder-rules.test.ts": `//@ lean-module folderspots\nimport { inside } from "./folder-rules.ts";\n`,
    "packages/core/src/folderspots.proof.lean": "",
    "packages/core/src/stray.lean": "",
  };
  const repository = { files: Object.keys(tree), read: (path: string) => tree[path] ?? "" };
  const touched = (...changed: string[]) => { const result = touchedUnits(repository, units, changed, relativeTargets(repository)); return typeof result === "string" ? result : [...result].sort(); };
  assert.deepEqual(touched("packages/core/src/name-rules.ts"), ["packages/core/src/name-rules.ts"]);
  assert.deepEqual(touched("packages/core/src/name-rules.def.lean"), ["packages/core/src/name-rules.ts"]);
  assert.deepEqual(touched("packages/core/src/slug-rules.test.proof.lean"), ["packages/core/src/slug-rules.test.ts"], "a test's Lean file is the test unit's, not its code unit's");
  assert.match(touched("packages/core/src/folderspots.proof.lean") as string, /packages\/core\/src\/folderspots\.proof\.lean is a Lean file named after no unit/, "a //@ lean-module's files name no unit the steps below check by");
  assert.deepEqual(touched("packages/core/src/helper.ts"), ["packages/core/src/name-rules.ts", "packages/core/src/slug-rules.test.ts", "packages/core/src/slug-rules.ts"], "lsc reads what a unit imports, however deep: name-rules reaches it through plain.ts");
  assert.deepEqual(touched("README.md"), []);
  assert.match(touched("packages/core/src/stray.lean") as string, /src\/stray\.lean is a Lean file named after no unit/);
});

test("a pull request's runners share only the groups its change touches, each chosen generated file on one runner; one that needs every unit proves them all", () => {
  const generated = {
    ...files,
    "packages/core/src/folder-rules.def.lean": "",
    "packages/core/src/path-rules.def.lean": "",
    "packages/core/src/slug-rules.def.lean": "",
    "packages/core/src/slug-rules.test.def.lean": "",
    "packages/core/src/name-rules.def.lean": "",
  };
  const repository = { files: Object.keys(generated), read: (path: string) => generated[path as keyof typeof generated] ?? "" };
  const proved = (changed?: { path: string; deleted: boolean }[]) => Array.from({ length: 5 }, (_, index) => [...runnerUnits(repository, index + 1, 5, relativeTargets(repository), changed).mine]).flat().sort();
  const all = Object.keys(generated).filter(file => file.endsWith(".def.lean")).sort();
  assert.deepEqual(proved(), all, "a push proves every unit");
  assert.deepEqual(proved([{ path: "packages/core/src/path-rules.ts", deleted: false }]), ["packages/core/src/folder-rules.def.lean", "packages/core/src/path-rules.def.lean"], "the touched unit's whole group: path-rules imports folder-rules");
  assert.deepEqual(proved([{ path: "README.md", deleted: false }]), [], "a change no unit reads proves none");
  assert.deepEqual(proved([{ path: "packages/core/src/path-rules.ts", deleted: false }, { path: "lakefile.lean", deleted: false }]), all);
  assert.match(runnerUnits(repository, 1, 5, relativeTargets(repository), [{ path: "tsconfig.json", deleted: false }]).why, /^every unit: tsconfig\.json changes how TypeScript/);
});

test("a change to a file a check the runners make of each unit reads, however deep, proves every unit; a missing check proves every unit too", () => {
  const tree: Record<string, string> = {
    ...files,
    "packages/core/src/helper.ts": `export const helper = 1;\n`,
    "bin/check.mjs": `import { helper } from "../packages/core/src/helper.ts";\n`,
    "packages/core/src/folder-rules.def.lean": "", "packages/core/src/name-rules.def.lean": "",
  };
  const repository = { files: Object.keys(tree), read: (path: string) => tree[path] ?? "" };
  const change = (path: string) => [{ path, deleted: false }];
  assert.match(checkerChange(repository, relativeTargets(repository), change("packages/core/src/helper.ts"), ["bin/check.mjs"])!, /packages\/core\/src\/helper\.ts is read by bin\/check\.mjs/);
  assert.match(checkerChange(repository, relativeTargets(repository), change("bin/check.mjs"), ["bin/check.mjs"])!, /bin\/check\.mjs is read/);
  assert.equal(checkerChange(repository, relativeTargets(repository), change("README.md"), ["bin/check.mjs"]), undefined);
  assert.equal(checkerChange(repository, relativeTargets(repository), change("packages/core/src/helper.ts"), []), undefined, "no check, nothing to read");
  assert.match(checkerChange(repository, relativeTargets(repository), change("README.md"), ["bin/gone.mjs"])!, /bin\/gone\.mjs, a check the runners make, isn't there/);
  const proved = (path: string) => Array.from({ length: 5 }, (_, index) => [...runnerUnits(repository, index + 1, 5, relativeTargets(repository), change(path), ["bin/check.mjs"]).mine]).flat().sort();
  assert.deepEqual(proved("packages/core/src/helper.ts"), ["packages/core/src/folder-rules.def.lean", "packages/core/src/name-rules.def.lean"], "every unit");
  assert.deepEqual(proved("README.md"), []);
});

test("a check whose files name a module that leads to no tracked file, Node's own or a declared dependency aside, proves every unit", () => {
  const tree: Record<string, string> = {
    "package.json": JSON.stringify({ dependencies: { "js-yaml": "1.0.0" } }),
    "bin/check.mjs": "",
    "packages/core/src/name-rules.ts": "", "packages/core/src/name-rules.def.lean": "",
  };
  const repository = { files: Object.keys(tree), read: (path: string) => tree[path] ?? "" };
  const names = (unresolved: string[]): Targets => Object.assign((_file: string) => [], { unresolved: () => unresolved });
  const change = [{ path: "README.md", deleted: false }];
  assert.equal(checkerChange(repository, names(["node:fs", "fs", "js-yaml", "js-yaml/dist/js-yaml.mjs"]), change, ["bin/check.mjs"]), undefined);
  assert.match(checkerChange(repository, names(["./made-at-run-time.ts"]), change, ["bin/check.mjs"])!, /bin\/check\.mjs, which bin\/check\.mjs read, names \.\/made-at-run-time\.ts, and where it leads can't be told/);
  assert.match(checkerChange(repository, names(["left-pad"]), change, ["bin/check.mjs"])!, /names left-pad/);
});

test("a generated file with no TypeScript file beside it, such as one a //@ lean-module names, stands alone, and on a pull request proves every unit", () => {
  const tree: Record<string, string> = {
    "packages/core/src/clamp.ts": `export const clamp = 1;\n`, "packages/core/src/clamp.def.lean": "",
    "packages/core/src/clamp.test.ts": `//@ lean-module clampspots\nimport { clamp } from "./clamp.ts";\n`, "packages/core/src/clampspots.def.lean": "",
    "packages/core/src/name-rules.ts": `export const named = 1;\n`, "packages/core/src/name-rules.def.lean": "",
  };
  const repository = { files: Object.keys(tree), read: (path: string) => tree[path] ?? "" };
  const proved = (path?: string) => Array.from({ length: 2 }, (_, index) => [...runnerUnits(repository, index + 1, 2, relativeTargets(repository), path === undefined ? undefined : [{ path, deleted: false }]).mine]).flat().sort();
  const all = ["packages/core/src/clamp.def.lean", "packages/core/src/clampspots.def.lean", "packages/core/src/name-rules.def.lean"];
  assert.deepEqual(proved(), all);
  assert.deepEqual(proved("packages/core/src/name-rules.ts"), all, "the steps below find a unit's source beside its generated file, so a change can't be read against clampspots");
  assert.match(runnerUnits(repository, 1, 2, relativeTargets(repository), [{ path: "README.md", deleted: false }]).why, /clampspots\.def\.lean has no TypeScript file beside it/);
});

test("a change touches a unit a changed file imports, as the trust gate checks who imports a refuted test, and every unit whose Lean files import a touched unit's Lean modules, however deep", () => {
  const tree: Record<string, string> = {
    "packages/core/src/clamp.ts": `export const clamp = 1;\n`, "packages/core/src/clamp.def.lean": "",
    "packages/core/src/clamp.test.ts": `import { clamp } from "./clamp.ts";\n`, "packages/core/src/clamp.test.def.lean": "",
    "packages/core/src/cli.ts": `import { clamp } from "./clamp.test.ts";\n`,
    "packages/core/src/name-rules.ts": `export const named = 1;\n`, "packages/core/src/name-rules.def.lean": "",
    "packages/core/src/name-rules.proof.lean": "import «name-rules.def»\nimport «slug-rules.def»\n",
    "packages/core/src/slug-rules.ts": `export const slug = 1;\n`, "packages/core/src/slug-rules.def.lean": "",
    "packages/core/src/path-rules.ts": `export const path = 1;\n`, "packages/core/src/path-rules.def.lean": "",
    "packages/core/src/path-rules.proof.lean": "import «name-rules.proof»\n",
  };
  const repository = { files: Object.keys(tree), read: (path: string) => tree[path] ?? "" };
  const units = ["packages/core/src/clamp.ts", "packages/core/src/clamp.test.ts", "packages/core/src/name-rules.ts", "packages/core/src/slug-rules.ts", "packages/core/src/path-rules.ts"];
  const touched = (path: string) => [...touchedUnits(repository, units, [path], relativeTargets(repository)) as Set<string>].sort();
  assert.deepEqual(touched("packages/core/src/cli.ts"), ["packages/core/src/clamp.test.ts"], "cli.ts imports the test file, which the gate checks");
  assert.deepEqual(touched("packages/core/src/slug-rules.ts"), ["packages/core/src/name-rules.ts", "packages/core/src/path-rules.ts", "packages/core/src/slug-rules.ts"], "name-rules' proof imports slug-rules' def, and path-rules' proof imports name-rules' proof");
  assert.deepEqual(touched("packages/core/src/name-rules.def.lean"), ["packages/core/src/name-rules.ts", "packages/core/src/path-rules.ts"]);
});

test("a Lean file's header imports are read as Lean reads them, indented or with public, private, meta or all, past comments; an import after the header can't be told", () => {
  assert.deepEqual(leanHeaderImports("module\n\n/- a comment\n  /- nested -/ still -/\n-- a line\nimport «a.def»\n  public import «b.spec»\nmeta import c.proof\nprivate meta import all d\nimport e f\n\ntheorem t : True := trivial\n"), ["a.def", "b.spec", "c.proof", "d", "e", "f"]);
  assert.deepEqual(leanHeaderImports("theorem t : True := trivial\n"), []);
  assert.equal(leanHeaderImports("import a\ntheorem t : True := trivial\n  public import b\n"), undefined);
});
