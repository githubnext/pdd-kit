import { setVariables, temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { mkdir, realpath, rm, symlink, utimes, writeFile } from "node:fs/promises";
import { delimiter, dirname, join, sep } from "node:path";
import { test, type TestContext } from "node:test";

import { lemmascriptReads } from "../src/backends/lemmascript/read-files.ts";
import { modulesRead } from "../src/backends/tla/read-files.ts";
import type { CargoMetadata, RunCommand } from "../src/backends/verus/account.ts";
import { verusReads, watchBuilds } from "../src/backends/verus/read-files.ts";
import { palcsReads } from "../src/backends/pulse-csharp/read-files.ts";
import { resolveProgram } from "../src/program-launch.ts";
import { filesToBind } from "../src/progress/read-files.ts";
import { readIndexEntries } from "../src/readers/git-index.ts";
import { readLakeModules, readLeanPlaces } from "../src/readers/lake-modules.ts";
import { readMsbuildImports } from "../src/readers/msbuild-imports.ts";
import { readRustDepInfo } from "../src/readers/rust-dep-info.ts";
import { fakeTools, lemmascriptProject } from "./support/lemmascript-project.ts";
import { needsLinks } from "./support/links.ts";
import { needsNativeAddon } from "./support/native-addon.ts";

/** A folder by its real path, holding `files`, each empty unless a text is given. */
async function folderOf(t: TestContext, files: Record<string, string> | readonly string[]): Promise<string> {
  const root = await realpath(temporary("pdd-kit-read-files-"));
  t.after(() => rm(root, { recursive: true, force: true }));
  for (const [file, text] of Array.isArray(files) ? files.map(file => [file, ""] as const) : Object.entries(files)) {
    await mkdir(dirname(join(root, file)), { recursive: true });
    await writeFile(join(root, file), text);
  }
  return root;
}

test("a receipt binds the project's own files a gate read, never an installed tool's, and names one that is neither", async t => {
  const root = await folderOf(t, ["p/src/a.rs", "p/.pdd-kit/vendor/pal/pal.h", "tools/verus/vstd.rs", "cargo/registry/src/x/lib.rs", "other/b.rs"]);
  const env = { PDD_KIT_TOOLS_HOME: join(root, "tools"), CARGO_HOME: join(root, "cargo") };
  const bound = (...files: string[]) => filesToBind(join(root, "p"), files.map(file => join(root, file)), env);
  assert.deepEqual(bound("p/src/a.rs", "tools/verus/vstd.rs", "cargo/registry/src/x/lib.rs", "p/.pdd-kit/vendor/pal/pal.h"), { files: ["src/a.rs"], outside: [] });
  assert.deepEqual(bound("p/src/a.rs", "other/b.rs"), { files: ["src/a.rs"], outside: [join(root, "other", "b.rs")] });
  assert.deepEqual(bound("p/src/gone.rs"), { files: ["src/gone.rs"], outside: [] }, "a file that is gone is one git can't be reading");
});

test("a file of a dependency folder is bound by the lockfile that pins it, and by itself when none does", async t => {
  const root = await folderOf(t, ["node_modules/a/index.d.ts", "packages/b/node_modules/c/index.d.ts", "packages/b/.lake/packages/m/M.lean"]);
  const read = ["node_modules/a/index.d.ts", "packages/b/node_modules/c/index.d.ts", "packages/b/.lake/packages/m/M.lean"].map(file => join(root, file));
  assert.deepEqual(filesToBind(root, read).files, ["node_modules/a/index.d.ts", "packages/b/.lake/packages/m/M.lean", "packages/b/node_modules/c/index.d.ts"]);
  await writeFile(join(root, "package-lock.json"), "");
  await writeFile(join(root, "packages", "b", "lake-manifest.json"), "");
  assert.deepEqual(filesToBind(root, read).files, ["package-lock.json", "packages/b/lake-manifest.json"]);
  await writeFile(join(root, "packages", "b", "yarn.lock"), "");
  assert.deepEqual(filesToBind(root, read).files, ["package-lock.json", "packages/b/lake-manifest.json", "packages/b/yarn.lock"], "the nearest lockfile");
});

test("a file read through links is bound where it is and by each link of the project on the way, a .. taken from where a link leads", { skip: needsLinks }, async t => {
  const root = await folderOf(t, ["p/shared/deep/used.rs", "p/shared/beside.rs", "p/k/src/lib.rs", "out/made.rs"]);
  const project = join(root, "p");
  await symlink(join("..", "..", "shared", "deep"), join(project, "k", "src", "linked"), "dir");
  await symlink(join(root, "out"), join(project, "k", "src", "away"), "dir");
  await symlink(project, join(root, "alias"), "dir");
  assert.deepEqual(filesToBind(project, [`${project}${sep}k${sep}src${sep}linked${sep}used.rs`]), { files: ["k/src/linked", "shared/deep/used.rs"], outside: [] });
  assert.deepEqual(filesToBind(project, [["", "k", "src", "linked", "..", "beside.rs"].join(sep)].map(path => `${project}${path}`)), { files: ["k/src/linked", "shared/beside.rs"], outside: [] });
  assert.deepEqual(filesToBind(project, [join(project, "k", "src", "away", "made.rs")]), { files: ["k/src/away"], outside: [join(root, "out", "made.rs")] });
  assert.deepEqual(filesToBind(project, [join(root, "alias", "k", "src", "lib.rs")]), { files: ["k/src/lib.rs"], outside: [] }, "a link above the project is the person's own");
});

test("rustc's and Cargo's dependency files are read whole, a blank in a name escaped, and a file whose rules disagree isn't read", () => {
  const rustc = "/t/k.d: src/lib.rs src/my\\ mod.rs\n\n/t/libk.rmeta: src/lib.rs src/my\\ mod.rs\n\nsrc/lib.rs:\nsrc/my\\ mod.rs:\n\n# env-dep:CARGO_PKG_NAME=k\n";
  assert.deepEqual(readRustDepInfo(rustc), ["src/lib.rs", "src/my mod.rs"]);
  assert.deepEqual(readRustDepInfo("/t/libk.rlib: /p/src/lib.rs /p/proto\n"), ["/p/src/lib.rs", "/p/proto"], "Cargo's own holds one rule");
  assert.throws(() => readRustDepInfo("/t/k.d: src/lib.rs src/a.rs\n\nsrc/lib.rs:\n"), /can't be read whole: its rules don't agree on "src\/a\.rs"/);
  assert.throws(() => readRustDepInfo(""), /it holds no rule that names a file/);
  assert.throws(() => readRustDepInfo("/t/k.d: src/lib.rs\nnonsense\n"), /"nonsense" isn't a rule/);
});

test("Lake's modules, MSBuild's imports and git's tagged files are read by name, and what isn't one is never passed over", () => {
  assert.deepEqual(readLakeModules("LemmaScript.JSString\n«fees.def»\nA.«b.c».D\n"), [["LemmaScript", "JSString"], ["fees.def"], ["A", "b.c", "D"]]);
  assert.throws(() => readLakeModules("info: building\n"), /"info: building" isn't a module's name/);
  assert.deepEqual(readLeanPlaces(JSON.stringify([["/a", "/b", "/a"].join(delimiter), "/lean"])), { sources: ["/a", "/b"], toolchain: "/lean" });
  assert.throws(() => readLeanPlaces("[null,null]"), /no Lean toolchain/);
  const line = "=".repeat(140);
  const file = process.platform === "win32" ? "C:\\p\\app.csproj" : "/p/app.csproj";
  assert.deepEqual(readMsbuildImports(`<!--\n${line}\n${file}\n${line}\n-->\n<Project>\n<!--\n${line}\n  </Import>\n\n${line}\n-->\n`), [file]);
  assert.throws(() => readMsbuildImports(`<!--\n${line}\nnothing\n${line}\n-->\n`), /a header names no file: "nothing"; it names no file/);
  const entry = { mode: "100644", object: "a".repeat(40), stage: "0" };
  const listed = (tag: string, path: string) => `${tag} 100644 ${entry.object} 0\t${path}\0`;
  assert.deepEqual(readIndexEntries([listed("H", "a b"), listed("h", "c"), listed("S", "d"), listed("s", "e")].join("")), { records: [
    { ...entry, path: "a b" }, { ...entry, path: "c", assumed: true }, { ...entry, path: "d", skipped: true }, { ...entry, path: "e", assumed: true, skipped: true },
  ], unread: [] });
  assert.equal(readIndexEntries(listed("?", "a")).unread.length, 1);
});

/** A run of the account's commands that writes the dependency files `writes` gives for each, by their path in the target folder. */
const builder = (writes: (argv: readonly string[], cwd: string) => Record<string, readonly string[]>): RunCommand => async (argv, options) => {
  const target = argv[argv.indexOf("--target-dir") + 1]!;
  for (const [path, files] of Object.entries(writes(argv, options.cwd))) {
    await mkdir(dirname(join(target, path)), { recursive: true });
    await writeFile(join(target, path), [`${join(target, path)}: ${files.join(" ")}`, "", ...path.startsWith("debug/lib") ? [] : files.map(file => `${file}:`), ""].join("\n"));
  }
  return { exit_code: 0, stdout: "", stderr: "", timed_out: false };
};

test("a Verus account's files are those rustc names in each of its builds, a copy's by their place in the project, with what a build script watches and the manifests", { skip: needsNativeAddon }, async t => {
  const root = await folderOf(t, ["p/.git/HEAD", "p/Cargo.toml", "p/Cargo.lock", "p/k/Cargo.toml", "p/k/src/lib.rs", "p/k/src/deep/mod.rs", "p/k/proto/a.txt", "p/shared/out.rs", "p/real/glue.rs", "p/h/Cargo.toml", "p/h/src/lib.rs", "p/j/Cargo.toml", "p/j/src/lib.rs", "p/.cargo/config.toml", "target/keep"]);
  const project = join(root, "p");
  const crate = join(project, "k");
  const target = join(root, "target");
  const copy = join(root, "pdd-kit-verus-copy-x");
  const entry = (name: string) => ({ id: name, name, source: null, manifest_path: join(project, name, "Cargo.toml"), targets: [{ kind: ["lib"], name, src_path: join(project, name, "src", "lib.rs") }] });
  const metadata: CargoMetadata = {
    packages: [entry("k"), entry("h"), entry("j"), { id: "vstd", name: "vstd", source: "registry+x", manifest_path: join(root, "vstd", "Cargo.toml") }],
    workspace_members: ["k", "h", "j"], workspace_root: project,
    resolve: { nodes: [{ id: "k", deps: [{ name: "h", pkg: "h" }, { name: "vstd", pkg: "vstd" }] }, { id: "h" }, { id: "j" }] },
  };
  // Two crates' files as an earlier account of this checkout left them: k depends on h, and not on j.
  await builder(() => ({ "debug/deps/h-1.d": ["h/src/lib.rs"], "debug/deps/j-1.d": ["j/src/lib.rs"], "debug/deps/h-0.d": ["h/src/lib.rs", "h/src/gone.rs"] }))(["cargo", "--target-dir", target], { cwd: project });
  const { run, builds } = watchBuilds(builder((argv, cwd): Record<string, readonly string[]> => argv[1] === "verus" ? { "debug/deps/k-1.d": ["k/src/lib.rs", "k/src/deep/mod.rs", "k/src/../../shared/out.rs", join(target, "debug", "made.rs")] }
    : cwd.startsWith(copy) ? { "debug/deps/k-2.d": ["k/src/lib.rs", join(copy, "real", "glue.rs")], "debug/libk.d": [join(copy, "k", "proto")] } : {}));
  await run(["cargo", "verus", "verify", "--target-dir", target], { cwd: crate });
  await run(["cargo", "clean", "--target-dir", target], { cwd: crate });
  await run(["cargo", "rustc", "--target-dir", target], { cwd: join(copy, "k") });
  await run(["cargo", "verus", "new", "--target-dir", target], { cwd: join(root, "scratch") });
  const expected = [".cargo/config.toml", "Cargo.lock", "Cargo.toml", "h/Cargo.toml", "h/src/lib.rs", "k/Cargo.toml", "k/proto/a.txt", "k/src/deep/mod.rs", "k/src/lib.rs", "real/glue.rs", "shared/out.rs"];
  assert.deepEqual(filesToBind(project, await verusReads(builds, crate, metadata, project)), { files: expected, outside: [] });
  // A crate of the graph whose file is newer than what rustc left of it was compiled again, so that file is an older build's.
  const later = new Date(Date.now() + 60_000);
  await utimes(join(project, "h", "src", "lib.rs"), later, later);
  assert.deepEqual(filesToBind(project, await verusReads(builds, crate, metadata, project)).files, expected.filter(file => file !== "h/src/lib.rs"));
});

test("a Verus account whose builds left no dependency file, or one that can't be read, can't tell its files, and its run stands", { skip: needsNativeAddon }, async t => {
  const root = await folderOf(t, ["p/.git/HEAD", "p/Cargo.toml", "p/src/lib.rs"]);
  const crate = join(root, "p");
  const target = join(root, "target");
  const metadata: CargoMetadata = { packages: [{ id: "p", name: "p", source: null, manifest_path: join(crate, "Cargo.toml") }], workspace_members: ["p"], workspace_root: crate };
  const reads = async (write: () => Promise<void>) => {
    const { run, builds } = watchBuilds(async () => {
      await write();
      return { exit_code: 0, stdout: "said", stderr: "", timed_out: false };
    });
    assert.equal((await run(["cargo", "verus", "verify", "--target-dir", target], { cwd: crate })).stdout, "said");
    return () => verusReads(builds, crate, metadata, crate);
  };
  await assert.rejects(await reads(async () => {}), /rustc left no dependency file of a build Verus verified/);
  await mkdir(join(target, "debug", "deps"), { recursive: true });
  await assert.rejects(await reads(() => writeFile(join(target, "debug", "deps", "p-1.d"), "nonsense\n")), /can't be told: a dependency file of rustc's can't be read whole/);
  assert.deepEqual(await (await reads(() => writeFile(join(target, "debug", "deps", "p-1.d"), "x: src/lib.rs\n")))(), [join(crate, "src", "lib.rs"), join(crate, "Cargo.toml"), join(crate, "Cargo.toml")]);
});

test("a LemmaScript unit's files are what its TypeScript imports, what declares names for all of it, the Lean its proof imports and the settings that say which those are", { skip: process.platform === "win32" ? "the fake lake is a shell script" : needsNativeAddon }, async t => {
  const restore = await fakeTools();
  t.after(restore);
  const root = await realpath(await lemmascriptProject({ files: {
    "src/clamp.ts": `/// <reference path="./shapes.d.ts" />\nimport type { Low } from "./low.ts";\nexport { high } from "@app/high.ts";\nimport "dep";\nexport const low: Low = 1;\n`,
    "src/low.ts": `export type Low = import("./deep.ts").Deep;\n`, "src/deep.ts": "export type Deep = number;\n", "src/shapes.d.ts": "interface Shape { side: number }\n",
    "app/high.ts": "export const high = 2;\n", "node_modules/dep/index.d.ts": "export {};\n", "package-lock.json": "{}\n",
    "types/everywhere.d.ts": "declare const everywhere: number;\n", "types/augments.ts": "export {};\ndeclare global { interface Window { fees: number } }\n", "src/unrelated.ts": "export const unrelated = 3;\n",
    "tsconfig.json": `{ "extends": "./base.json", "include": ["src", "types"] }\n`, "base.json": `{ "compilerOptions": { "module": "preserve", "types": [], "paths": { "@app/*": ["./app/*"] } } }\n`,
    "src/clamp.def.lean": "import Helper\n", "src/clamp.proof.lean": "import «clamp.def»\n", "src/Helper.lean": "import Lemmas.Deep\n", "src/Lemmas/Deep.lean": "", "src/Unused.lean": "",
  } }));
  t.after(() => rm(root, { recursive: true, force: true }));
  assert.deepEqual(filesToBind(root, await lemmascriptReads([join(root, "src", "clamp.ts")], root)), { files: [
    "app/high.ts", "base.json", "lakefile.lean", "lean-toolchain", "package-lock.json", "src/Helper.lean", "src/Lemmas/Deep.lean", "src/clamp.def.lean", "src/clamp.proof.lean", "src/clamp.ts",
    "src/deep.ts", "src/low.ts", "src/shapes.d.ts", "tsconfig.json", "types/augments.ts", "types/everywhere.d.ts",
  ], outside: [] });
});

test("a TLC run's files are the modules it parsed but its jar's own, and what has a module's name beside the spec; output cut short tells none", async t => {
  const root = await folderOf(t, ["m/Main.tla", "m/Base.tla", "ext/Base.tla"]);
  const scratch = join(root, "scratch");
  const run = { command: "", exitCode: 0, timedOut: false, scratch, cut: false, output: [join(root, "m", "Main.tla"), join(root, "ext", "Base.tla"), join(scratch, "Naturals.tla")].map(file => `Parsing file ${file}`).join("\n") };
  const [spec, config] = [join(root, "m", "Main.tla"), join(root, "m", "Main.cfg")];
  assert.deepEqual([...new Set(modulesRead(run, spec, config))].sort(), [join(root, "ext", "Base.tla"), join(root, "m", "Base.tla"), config, spec].sort());
  assert.throws(() => modulesRead({ ...run, cut: true }, spec, config), /TLC printed more than pdd-kit keeps/);
  assert.throws(() => modulesRead({ ...run, output: "" }, spec, config), /TLC named no file it parsed/);
});

test("a C# run's files are its sources and every project file MSBuild imports, but what it generates", { skip: resolveProgram("dotnet") === undefined && "no dotnet on PATH" }, async t => {
  const csproj = `<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup></Project>\n`;
  const root = await folderOf(t, {
    "app/app.csproj": csproj, "app/A.cs": "class A {}\n", "app/obj/app.csproj.made.g.props": "<Project/>\n", "more.props": "<Project/>\n",
    "Directory.Build.props": `<Project><Import Project="more.props" /></Project>\n`,
  });
  // No MSBuild process outlives the test, whose temporary folder it would still use.
  setVariables(t, { MSBUILDDISABLENODEREUSE: "1", DOTNET_CLI_USE_MSBUILD_SERVER: "0" });
  const read = await palcsReads([join(root, "app", "A.cs")], root);
  assert.deepEqual(filesToBind(root, read), { files: ["Directory.Build.props", "app/A.cs", "app/app.csproj", "more.props"], outside: [] });
});
