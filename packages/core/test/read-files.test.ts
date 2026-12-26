import { setVariables, temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { mkdir, realpath, rm, symlink, utimes, writeFile } from "node:fs/promises";
import { delimiter, dirname, join, sep } from "node:path";
import { test, type TestContext } from "node:test";

import { lemmascriptReads } from "../src/backends/lemmascript/read-files.ts";
import { modulesRead } from "../src/backends/tla/read-files.ts";
import type { FilesRead } from "../src/backends/types.ts";
import type { CargoMetadata, RunCommand } from "../src/backends/verus/account.ts";
import { verusReads, watchBuilds } from "../src/backends/verus/read-files.ts";
import { palcsReads } from "../src/backends/pulse-csharp/read-files.ts";
import { resolveProgram } from "../src/program-launch.ts";
import { filesToBind } from "../src/progress/read-files.ts";
import { readIndexEntries } from "../src/readers/git-index.ts";
import { readLakeModules, readLeanPlaces } from "../src/readers/lake-modules.ts";
import { readMsbuildImports, readMsbuildProperty } from "../src/readers/msbuild-imports.ts";
import { readRustDepInfo } from "../src/readers/rust-dep-info.ts";
import { fakeTools, lemmascriptProject } from "./support/lemmascript-project.ts";
import { readTomlStrings } from "../src/readers/toml-strings.ts";
import { needsLinks } from "./support/links.ts";
import { needsNativeAddon } from "./support/native-addon.ts";

/** The files a receipt binds of a run that read `given`, and those that are neither the project's nor installed. */
const bound = (root: string, given: readonly string[] | FilesRead, git: readonly string[] = [], env?: NodeJS.ProcessEnv) => {
  const { files, outside } = filesToBind(root, "sought" in given ? given : { read: given, sought: [] }, git, env);
  return { files, outside };
};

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
  const binds = (...files: string[]) => bound(join(root, "p"), files.map(file => join(root, file)), [], env);
  assert.deepEqual(binds("p/src/a.rs", "tools/verus/vstd.rs", "cargo/registry/src/x/lib.rs", "p/.pdd-kit/vendor/pal/pal.h"), { files: ["src/a.rs"], outside: [] });
  assert.deepEqual(binds("p/src/a.rs", "other/b.rs"), { files: ["src/a.rs"], outside: [join(root, "other", "b.rs")] });
  assert.deepEqual(binds("p/src/gone.rs"), { files: ["src/gone.rs"], outside: [] }, "a file that is gone is one git can't be reading");
});

test("a tool's own file is bound to no receipt when PDD Kit's tools folder is inside the project, and the files beside it are", async t => {
  const root = await folderOf(t, ["src/a.ts", "tools/lean/Lemma.lean", "kept/Mine.lean"]);
  const read = ["src/a.ts", "tools/lean/Lemma.lean", "kept/Mine.lean"].map(file => join(root, file));
  assert.deepEqual(bound(root, read, [], { PDD_KIT_TOOLS_HOME: join(root, "tools") }), { files: ["kept/Mine.lean", "src/a.ts"], outside: [] });
  assert.deepEqual(bound(root, read, [], { PDD_KIT_TOOLS_HOME: join(root, "elsewhere") }).files, ["kept/Mine.lean", "src/a.ts", "tools/lean/Lemma.lean"]);
});

test("the folders of the tool that ran are its own, wherever a person installed it, and a project beside them there isn't", async t => {
  const root = await folderOf(t, ["dotnet/sdk/11/Sdk.props", "dotnet/packs/x.targets", "dotnet/mine/p/app.csproj", "dotnet/mine/shared.props", "dotnet/loose.props"]);
  const at = (...files: string[]) => files.map(file => join(root, "dotnet", file));
  const read = at("sdk/11/Sdk.props", "packs/x.targets", "mine/p/app.csproj", "mine/shared.props", "loose.props");
  assert.deepEqual(bound(join(root, "dotnet", "mine", "p"), { read, sought: [], tools: at("sdk/11", "packs") }), { files: ["app.csproj"], outside: at("loose.props", "mine/shared.props") });
  assert.deepEqual(bound(join(root, "dotnet", "mine", "p"), { read, sought: [], tools: [join(root, "dotnet")] }).outside.length, 4, "a folder that holds the project is no tool's");
});

test("git's own folders are never source, a worktree's shared one too, and a project inside one keeps its files", async t => {
  const root = await folderOf(t, ["p/.git/HEAD", "p/src/lib.rs", "bare/HEAD", "bare/worktrees/p/HEAD", "main/.git/worktrees/w/HEAD", "main/.git/HEAD", "main/.git/trees/w/src/lib.rs", "bared.rs"]);
  const project = join(root, "p");
  const read = ["p/src/lib.rs", "p/.git/HEAD", "bare/HEAD", "bare/worktrees/p/HEAD"].map(file => join(root, file));
  assert.deepEqual(bound(project, read, [join(root, "bare"), join(root, "bare", "worktrees", "p")]), { files: ["src/lib.rs"], outside: [] });
  assert.deepEqual(bound(project, [join(root, "bared.rs")], [join(root, "bare")]).outside, [join(root, "bared.rs")]);
  // In a worktree .git is a file, so what a path takes for a file in it isn't there, and can't even be looked at.
  await writeFile(join(root, "main", ".git", "trees", "w", ".git"), "gitdir: elsewhere\n");
  const inside = join(root, "main", ".git", "trees", "w");
  assert.deepEqual(filesToBind(inside, { read: [join(inside, ".git", "HEAD")], sought: [join(inside, ".git", "HEAD"), join(inside, "src", "lib.rs")] }), { files: ["src/lib.rs"], absent: [], outside: [] });
  assert.deepEqual(bound(inside, [join(inside, "src", "lib.rs"), join(root, "main", ".git", "worktrees", "w", "HEAD")], [join(root, "main", ".git")]), { files: ["src/lib.rs"], outside: [] });
});

test("a place a tool looks at is bound when it holds a file and absent when it holds none, but in a dependency folder, a folder, or outside the project", async t => {
  const root = await folderOf(t, ["p/tsconfig.json", "p/src/tsconfig.json/keep", "p/package-lock.json"]);
  const sought = ["p/tsconfig.json", "p/src/tsconfig.json", "p/src/deep/tsconfig.json", "p/node_modules/a.ts", "p/.pdd-kit/vendor/LemmaScript/lakefile.lean", "p/.git/x", "tsconfig.json"].map(file => join(root, file));
  assert.deepEqual(filesToBind(join(root, "p"), { read: [], sought }), { files: ["tsconfig.json"], absent: ["src/deep/tsconfig.json"], outside: [] });
});

test("a place below a file holds nothing, and one the system won't look at is named, never a throw", { skip: needsLinks }, async t => {
  const root = await folderOf(t, ["src/lib.rs"]);
  await symlink(join(root, "loop"), join(root, "loop"), "dir");
  await symlink(join(root, "round"), join(root, "about"), "file");
  await symlink(join(root, "about"), join(root, "round"), "file");
  await symlink(join(root, "gone"), join(root, "nowhere"), "dir");
  const at = (...files: string[]) => files.map(file => join(root, file));
  assert.deepEqual(filesToBind(root, { read: at("src/lib.rs"), sought: at("src/lib.rs/x.toml", "loop/x.toml", "round/x.toml", "nowhere/x.toml") }), { files: ["loop/x.toml", "round/x.toml", "src/lib.rs"], absent: ["nowhere/x.toml", "src/lib.rs/x.toml"], outside: [] });
});

test("a package linked from outside the project is pinned by its lockfile when its whole dependency folder is linked or a package manager's store keeps it, and a person's own folder isn't", { skip: needsLinks }, async t => {
  const store = "store/links/baz/1.0.0/hash/node_modules";
  const root = await folderOf(t, ["deps/foo/package.json", "deps/foo/index.d.ts", "deps/@s/foo/package.json", "deps/@s/foo/index.d.ts", "deps/loose.d.ts", "deps/plain/index.d.ts", "mine/bar/package.json", "mine/bar/index.d.ts", `${store}/baz/package.json`, `${store}/baz/index.d.ts`,
    "p/src/a.ts", "p/package-lock.json", "q/src/a.ts", "q/node_modules/keep", "q/package-lock.json", "r/src/a.ts", "up/src/a.ts", "up/package-lock.json"]);
  const at = (...files: string[]) => files.map(file => join(root, file));
  await symlink(join(root, "deps"), join(root, "p", "node_modules"), "dir");
  await symlink(join(root, "deps"), join(root, "r", "node_modules"), "dir");
  await symlink(root, join(root, "up", "node_modules"), "dir");
  await symlink(join(root, "mine", "bar"), join(root, "q", "node_modules", "bar"), "dir");
  await symlink(join(root, store, "baz"), join(root, "q", "node_modules", "baz"), "dir");
  const pinned = { files: ["package-lock.json", "src/a.ts"], outside: [] };
  // Named through the link, and as TypeScript names it, by where the link leads.
  assert.deepEqual(bound(join(root, "p"), at("p/src/a.ts", "p/node_modules/foo/index.d.ts", "deps/foo/index.d.ts", "deps/@s/foo/index.d.ts")), pinned);
  assert.deepEqual(bound(join(root, "p"), at("p/src/a.ts", "deps/loose.d.ts", "deps/plain/index.d.ts")).outside, at("deps/loose.d.ts", "deps/plain/index.d.ts"), "what is in no package");
  assert.deepEqual(bound(join(root, "up"), at("up/src/a.ts", "deps/foo/index.d.ts", "mine/bar/index.d.ts")).outside, at("deps/foo/index.d.ts", "mine/bar/index.d.ts"), "a folder around the project holds no packages");
  assert.deepEqual(bound(join(root, "r"), at("r/src/a.ts", "r/node_modules/foo/index.d.ts")), { files: ["node_modules", "src/a.ts"], outside: at("deps/foo/index.d.ts") }, "no lockfile");
  assert.deepEqual(bound(join(root, "q"), at("q/src/a.ts", "q/node_modules/baz/index.d.ts")), pinned, "a package manager's store");
  assert.deepEqual(bound(join(root, "q"), at("q/src/a.ts", "q/node_modules/bar/index.d.ts")).outside, at("mine/bar/index.d.ts"));
});

test("a file of a dependency folder is bound by the lockfile that pins it, and by itself when none does", async t => {
  const root = await folderOf(t, ["node_modules/a/index.d.ts", "packages/b/node_modules/c/index.d.ts", "packages/b/.lake/packages/m/M.lean"]);
  const read = ["node_modules/a/index.d.ts", "packages/b/node_modules/c/index.d.ts", "packages/b/.lake/packages/m/M.lean"].map(file => join(root, file));
  assert.deepEqual(bound(root, read).files, ["node_modules/a/index.d.ts", "packages/b/.lake/packages/m/M.lean", "packages/b/node_modules/c/index.d.ts"]);
  await writeFile(join(root, "package-lock.json"), "");
  await writeFile(join(root, "packages", "b", "lake-manifest.json"), "");
  assert.deepEqual(bound(root, read).files, ["package-lock.json", "packages/b/lake-manifest.json"]);
  await writeFile(join(root, "packages", "b", "yarn.lock"), "");
  assert.deepEqual(bound(root, read).files, ["package-lock.json", "packages/b/lake-manifest.json", "packages/b/yarn.lock"], "the nearest lockfile");
});

test("a file read through links is bound where it is and by each link of the project on the way, a .. taken from where a link leads, but on Windows, which settles it first", { skip: needsLinks }, async t => {
  const root = await folderOf(t, ["p/shared/deep/used.rs", "p/shared/beside.rs", "p/k/src/lib.rs", "p/k/src/beside.rs", "out/made.rs"]);
  const project = join(root, "p");
  await symlink(join("..", "..", "shared", "deep"), join(project, "k", "src", "linked"), "dir");
  await symlink(join(root, "out"), join(project, "k", "src", "away"), "dir");
  await symlink(project, join(root, "alias"), "dir");
  assert.deepEqual(bound(project, [`${project}${sep}k${sep}src${sep}linked${sep}used.rs`]), { files: ["k/src/linked", "shared/deep/used.rs"], outside: [] });
  assert.deepEqual(bound(project, [["", "k", "src", "linked", "..", "beside.rs"].join(sep)].map(path => `${project}${path}`)), { files: process.platform === "win32" ? ["k/src/beside.rs"] : ["k/src/linked", "shared/beside.rs"], outside: [] });
  assert.deepEqual(bound(project, [join(project, "k", "src", "away", "made.rs")]), { files: ["k/src/away"], outside: [join(root, "out", "made.rs")] });
  assert.deepEqual(bound(project, [join(root, "alias", "k", "src", "lib.rs")]), { files: ["k/src/lib.rs"], outside: [] }, "a link above the project is the person's own");
});

test("rustc's and Cargo's dependency files are read whole, a blank in a name escaped, and a file whose rules disagree isn't read", () => {
  const rustc = "/t/k.d: src/lib.rs src/my\\ mod.rs\n\n/t/libk.rmeta: src/lib.rs src/my\\ mod.rs\n\nsrc/lib.rs:\nsrc/my\\ mod.rs:\n\n# env-dep:CARGO_PKG_NAME=k\n";
  assert.deepEqual(readRustDepInfo(rustc), ["src/lib.rs", "src/my mod.rs"]);
  assert.deepEqual(readRustDepInfo("/t/libk.rlib: /p/src/lib.rs /p/proto\n"), ["/p/src/lib.rs", "/p/proto"], "Cargo's own holds one rule");
  assert.deepEqual(readRustDepInfo("/t/k.d: src/lib.rs src/a\u3000b\u00a0c.txt\n\nsrc/lib.rs:\nsrc/a\u3000b\u00a0c.txt:\n"), ["src/lib.rs", "src/a\u3000b\u00a0c.txt"], "only a space is escaped, so any other blank is part of a name");
  assert.throws(() => readRustDepInfo("/t/k.d: src/lib.rs src/a.rs\n\nsrc/lib.rs:\n"), /can't be read whole: its rules don't agree on "src\/a\.rs"/);
  assert.throws(() => readRustDepInfo(""), /it holds no rule that names a file/);
  assert.throws(() => readRustDepInfo("/t/k.d: src/lib.rs\nnonsense\n"), /"nonsense" isn't a rule/);
});

test("TOML's strings are read as TOML reads them: a basic one with its escapes undone, a literal one as written, each on one line or several", () => {
  assert.deepEqual(readTomlStrings(`a = "l\\u002etoml"\nb = 'c:\\u002e'\nc = ["\\U0001F600", "x\\"y", "\\x41\\t"] # it's "said"\nd = """\nin\\\n   e"""\ne = \'\'\'\nas\\n\'\'\'\nf = "\\q"`), ["l.toml", "c:\\u002e", "\u{1F600}", `x"y`, "A\t", "said", "ine", "as\\n", "\\q"]);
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
  assert.equal(readMsbuildProperty(`\nWelcome to .NET!\n----\n${file}\n`), file);
  assert.throws(() => readMsbuildProperty("nothing\n"), /MSBuild named no full path: "nothing"/);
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
  const entry = (name: string) => ({ id: name, name, source: null, manifest_path: join(project, name, "Cargo.toml"), targets: [{ kind: ["lib"], name, src_path: join(project, name, "src", "lib.rs") }], ...name === "k" ? { metadata: { verus: { verify: true } } } : {} });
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
  const expected = [".cargo/config.toml", "Cargo.lock", "Cargo.toml", "h/Cargo.toml", "h/src/lib.rs", "k/Cargo.toml", "k/src/deep/mod.rs", "k/src/lib.rs", "real/glue.rs", "shared/out.rs"];
  assert.deepEqual(bound(project, await verusReads(builds, crate, metadata, project)), { files: expected, outside: [] });
  // A crate of the graph whose file is newer than what rustc left of it was compiled again, so that file is an older
  // build's, and what this one read of the crate isn't known, unless it is one only some builds hold.
  const later = new Date(Date.now() + 60_000);
  await utimes(join(project, "h", "src", "lib.rs"), later, later);
  await assert.rejects(verusReads(builds, crate, metadata, project), /rustc left no dependency file of the package h, so the files the crate is compiled from can't be told/);
  metadata.resolve!.nodes[0]!.deps![0]!.dep_kinds = [{ kind: "dev", target: null }, { kind: null, target: "cfg(windows)" }];
  assert.deepEqual(bound(project, await verusReads(builds, crate, metadata, project)).files, expected.filter(file => file !== "h/src/lib.rs"));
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
  assert.deepEqual(bound(crate, await (await reads(() => writeFile(join(target, "debug", "deps", "p-1.d"), "x: src/lib.rs\n")))()), { files: ["Cargo.toml", "src/lib.rs"], outside: [] });
});

test("a Verus crate's settings are bound wherever Cargo and rustup find them: the workspace a path dependency inherits from, a file .cargo/config.toml includes, and each place that holds none yet", { skip: needsNativeAddon }, async t => {
  const root = await folderOf(t, {
    "p/.git/HEAD": "", "p/k/Cargo.toml": "", "p/k/src/lib.rs": "", "p/libs/Cargo.toml": "[workspace]\n", "p/libs/h/Cargo.toml": "version.workspace = true\n", "p/other/Cargo.toml": "[workspace]\n", "p/j/Cargo.toml": "[package]\nworkspace = \"..\\u002Fother\"\n",
    "p/.cargo/config.toml": "include = [\"shared.toml\", { path = '../ci/flags.toml', optional = true }, \"l\\u002etoml\"] # the person's own\n", "p/.cargo/shared.toml": "", "p/.cargo/l.toml": "", "p/ci/flags.toml": "include = \"none.toml\"\n",
  });
  const project = join(root, "p");
  const target = join(root, "target");
  const entry = (name: string) => ({ id: name, name, source: null, manifest_path: join(project, name, "Cargo.toml") });
  const metadata: CargoMetadata = {
    packages: [entry("k"), entry("libs/h"), entry("j")], workspace_members: ["k"], workspace_root: join(project, "k"),
    resolve: { nodes: [{ id: "k", deps: [{ name: "h", pkg: "libs/h" }, { name: "j", pkg: "j" }] }] },
  };
  const { run, builds } = watchBuilds(builder(() => ({ "debug/deps/k-1.d": ["src/lib.rs"] })));
  await run(["cargo", "verus", "verify", "--target-dir", target], { cwd: join(project, "k") });
  const { files, absent, outside } = filesToBind(project, await verusReads(builds, join(project, "k"), metadata, project));
  assert.deepEqual({ files, outside }, { files: [".cargo/config.toml", ".cargo/l.toml", ".cargo/shared.toml", "ci/flags.toml", "j/Cargo.toml", "k/Cargo.toml", "k/src/lib.rs", "libs/Cargo.toml", "libs/h/Cargo.toml", "other/Cargo.toml"], outside: [] });
  for (const place of ["k/.cargo/config.toml", "rust-toolchain.toml", "k/rust-toolchain", "Cargo.toml", "ci/none.toml", "libs/h/build.rs"]) assert.ok(absent.includes(place), `${place}: ${absent.join(" ")}`);
});

test("a build script's watched folder names no file in it, a file it watches is bound, and one that isn't there yet is absent, in a linked worktree too", { skip: needsNativeAddon }, async t => {
  // A linked worktree, whose .git is a file.
  const root = await folderOf(t, ["p/.git", "p/k/Cargo.toml", "p/k/src/lib.rs", "p/k/.env", "p/k/data.txt", "p/.idea/workspace.xml", "far/data.txt"]);
  const crate = join(root, "p", "k");
  const target = join(root, "target");
  const metadata: CargoMetadata = { packages: [{ id: "k", name: "k", source: null, manifest_path: join(crate, "Cargo.toml") }], workspace_members: ["k"], workspace_root: crate };
  const reads = async (...watched: string[]) => {
    const { run, builds } = watchBuilds(builder(() => ({ "debug/deps/k-1.d": ["src/lib.rs"], "debug/libk.d": watched })));
    await run(["cargo", "verus", "verify", "--target-dir", target], { cwd: crate });
    return filesToBind(join(root, "p"), await verusReads(builds, crate, metadata, join(root, "p")));
  };
  const own = ["k/Cargo.toml", "k/src/lib.rs"];
  for (const folder of [".", ".."]) assert.deepEqual([(await reads(`${crate}${sep}${folder}`)).files, (await reads(`${crate}${sep}${folder}`)).outside], [own, []], folder);
  const named = await reads(`${crate}${sep}..${sep}.git${sep}HEAD`, join(crate, "data.txt"), join(crate, "version.txt"));
  assert.deepEqual([named.files, named.outside], [["k/Cargo.toml", "k/data.txt", "k/src/lib.rs"], []]);
  assert.ok(named.absent.includes("k/version.txt") && !named.absent.some(place => place.startsWith(".git")), named.absent.join(" "));
  assert.deepEqual((await reads(join(root, "far"))).outside, [join(root, "far")], "a folder outside the project");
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
  const { files, absent, outside } = filesToBind(root, await lemmascriptReads([join(root, "src", "clamp.ts")], root));
  assert.deepEqual({ files, outside }, { files: [
    "app/high.ts", "base.json", "lakefile.lean", "lean-toolchain", "package-lock.json", "package.json", "src/Helper.lean", "src/Lemmas/Deep.lean", "src/clamp.def.lean", "src/clamp.proof.lean", "src/clamp.ts",
    "src/deep.ts", "src/low.ts", "src/shapes.d.ts", "tsconfig.json", "types/augments.ts", "types/everywhere.d.ts",
  ], outside: [] });
  for (const place of ["src/tsconfig.json", "src/lemmascript.json", "lakefile.toml"]) assert.ok(absent.includes(place), `${place}: ${absent.join(" ")}`);
});

test("a LemmaScript unit's imports are followed in each tsconfig.json's program apart, with the places TypeScript tried first and the links it went through", { skip: process.platform === "win32" ? "the fake lake is a shell script" : needsNativeAddon || needsLinks }, async t => {
  const restore = await fakeTools();
  t.after(restore);
  const config = (lib: string) => `{ "include": ["."], "compilerOptions": { "module": "preserve", "types": [], "paths": { "@lib/*": ["./${lib}/*"] } } }\n`;
  const root = await realpath(await lemmascriptProject({ files: {
    "a/tsconfig.json": config("one"), "a/x.ts": `export * from "../shared/s.ts";\n`, "a/one/z.ts": "export const z = 1;\n",
    "b/tsconfig.json": config("two"), "b/y.ts": `export * from "../shared/s.ts";\nimport "./num";\nimport "work";\n`, "b/two/z.ts": "export const z = 2;\n", "b/num.d.ts": "export {};\n",
    "shared/s.ts": `export { z } from "@lib/z.js";\n`, "packages/work/index.ts": "export {};\n", "node_modules/keep/index.d.ts": "",
  } }));
  t.after(() => rm(root, { recursive: true, force: true }));
  await symlink(join("..", "packages", "work"), join(root, "node_modules", "work"), "dir");
  const reads = async () => filesToBind(root, await lemmascriptReads([join(root, "a", "x.ts"), join(root, "b", "y.ts")], root));
  const { files, absent } = await reads();
  for (const file of ["a/one/z.ts", "b/two/z.ts", "b/num.d.ts", "packages/work/index.ts", "node_modules/work"]) assert.ok(files.includes(file), `${file}: ${files.join(" ")}`);
  for (const place of ["b/num.ts", "b/num.tsx"]) assert.ok(absent.includes(place), `${place}: ${absent.join(" ")}`);
  // A package kept in a package manager's store, and the types every file sees, are each pinned through their link.
  const store = await folderOf(t, { "links/kept/hash/node_modules/kept/package.json": `{ "name": "kept", "version": "1.0.0", "types": "index.d.ts" }`, "links/kept/hash/node_modules/kept/index.d.ts": "export {};\n",
    "links/seen/hash/node_modules/@types/seen/package.json": `{ "name": "@types/seen", "version": "1.0.0", "types": "index.d.ts" }`, "links/seen/hash/node_modules/@types/seen/index.d.ts": "declare const seen: number;\n" });
  await mkdir(join(root, "node_modules", "@types"));
  await symlink(join(store, "links", "kept", "hash", "node_modules", "kept"), join(root, "node_modules", "kept"), "dir");
  await symlink(join(store, "links", "seen", "hash", "node_modules", "@types", "seen"), join(root, "node_modules", "@types", "seen"), "dir");
  await writeFile(join(root, "b", "y.ts"), `export * from "../shared/s.ts";\nimport "./num";\nimport "work";\nimport "kept";\n`);
  await writeFile(join(root, "b", "tsconfig.json"), config("two").replace(`"types": []`, `"types": ["seen"]`));
  assert.ok((await reads()).files.includes("node_modules/kept") && (await reads()).files.includes("node_modules/@types/seen"), "with no lockfile, by the links");
  await writeFile(join(root, "package-lock.json"), "{}\n");
  assert.deepEqual((await reads()).outside, []);
  const pinned = (await reads()).files;
  assert.ok(pinned.includes("package-lock.json") && pinned.includes("packages/work/index.ts") && !pinned.some(file => file.startsWith("node_modules/")), pinned.join(" "));
});

test("a TLC run's files are the modules it parsed but its jar's own, and each module's place beside the spec, where a link or a later file decides what TLC reads; output cut short tells none", { skip: needsLinks }, async t => {
  const root = await folderOf(t, ["m/Main.tla", "m/Main.cfg", "ext/Other.tla"]);
  await symlink(join("..", "ext", "Other.tla"), join(root, "m", "Helper.tla"));
  const scratch = join(root, "scratch");
  const parsed = [join(root, "m", "Main.tla"), join(root, "ext", "Other.tla"), join(scratch, "Naturals.tla")].map(file => `Parsing file ${file}`);
  const run = { command: "", exitCode: 0, timedOut: false, scratch, cut: false, output: [...parsed, ...["Naturals", "Helper", "Main"].map(name => `Semantic processing of module ${name}`)].join("\n") };
  const [spec, config] = [join(root, "m", "Main.tla"), join(root, "m", "Main.cfg")];
  assert.deepEqual(filesToBind(root, modulesRead(run, spec, config)), { files: ["ext/Other.tla", "m/Helper.tla", "m/Main.cfg", "m/Main.tla"], absent: ["m/Helper.class", "m/Main.class", "m/Naturals.class", "m/Naturals.tla"], outside: [] });
  assert.throws(() => modulesRead({ ...run, cut: true }, spec, config), /TLC printed more than pdd-kit keeps/);
  assert.throws(() => modulesRead({ ...run, output: "" }, spec, config), /TLC named no file it parsed/);
  assert.throws(() => modulesRead({ ...run, output: parsed.join("\n") }, spec, config), /TLC named no module it processed/);
});

test("a C# run's files are its sources and every project file MSBuild imports, but what it generates", { skip: resolveProgram("dotnet") === undefined && "no dotnet on PATH" }, async t => {
  const csproj = `<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup></Project>\n`;
  const root = await folderOf(t, {
    "app/app.csproj": csproj, "app/A.cs": "class A {}\n", "app/obj/app.csproj.made.g.props": "<Project/>\n", "more.props": "<Project/>\n",
    "Directory.Build.props": `<Project><Import Project="more.props" /></Project>\n`, "Directory.Build.rsp": "-nologo\n",
  });
  // No MSBuild process outlives the test, whose temporary folder it would still use.
  setVariables(t, { MSBUILDDISABLENODEREUSE: "1", DOTNET_CLI_USE_MSBUILD_SERVER: "0" });
  const { files, absent, outside } = filesToBind(root, await palcsReads([join(root, "app", "A.cs")], root));
  assert.deepEqual({ files, outside }, { files: ["Directory.Build.props", "Directory.Build.rsp", "app/A.cs", "app/app.csproj", "more.props"], outside: [] });
  for (const place of ["app/Directory.Build.rsp", "app/global.json", "global.json", "app/app.csproj.user"]) assert.ok(absent.includes(place), `${place}: ${absent.join(" ")}`);
});
