import "./support/setup.ts";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { execFile, spawn } from "node:child_process";
import { once } from "node:events";
import { access, lstat, mkdir, mkdtemp, readdir, readFile, rm, stat, symlink, utimes, writeFile } from "node:fs/promises";
import { hostname, tmpdir } from "node:os";
import { delimiter, join } from "node:path";
import { test, type TestContext } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import { promisify } from "node:util";

import { installRemedy, isBuiltCheckout, onPath, pinnedCheckout, pinnedToolHome, platformOf, ToolInstallStop, toolsHome, type PinnedTool } from "../src/backends/install.ts";
import { lscPin, lscTool } from "../src/backends/lemmascript/lsc.ts";
import { zip } from "./support/zip.ts";

const signal = () => AbortSignal.timeout(60_000);
const execFileAsync = promisify(execFile);

/** An online session with a fresh tools folder, both restored after the test. */
async function online(t: TestContext): Promise<string> {
    const tools = await mkdtemp(join(tmpdir(), "pdd-kit-install-"));
    const saved = { PDD_KIT_TOOLS_HOME: process.env.PDD_KIT_TOOLS_HOME, ATOMIC_OFFLINE: process.env.ATOMIC_OFFLINE };
    process.env.PDD_KIT_TOOLS_HOME = tools;
    delete process.env.ATOMIC_OFFLINE;
    t.after(async () => {
        for (const [name, value] of Object.entries(saved)) {
            if (value === undefined) delete process.env[name];
            else process.env[name] = value;
        }
        await rm(tools, { recursive: true, force: true });
    });
    return tools;
}

/** A tool whose install writes `tool` holding its version and counts each install in `counter`; `fail` makes the install exit 3. */
const tool = (counter: string, options: { relocatable?: boolean; fail?: boolean } = {}): PinnedTool => ({
    tool: "widget",
    version: "1.2.3",
    installed: async dir => (await readFile(join(dir, "tool"), "utf8").catch(() => "")).trim() === "1.2.3",
    install: () => [{ argv: ["sh", "-c", options.fail ? `echo x >> "$1"; echo 'no route to host' >&2; exit 3` : 'echo x >> "$1"; echo 1.2.3 > tool', "sh", counter] }],
    hosts: ["widgets.example.org"],
    relocatable: options.relocatable ?? true,
});

test("a tool that isn't in pdd-kit's tools folder is installed into <tools>/<tool>/<version> with a mark naming it, and a later run reuses that copy without installing again", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    for (const relocatable of [true, false]) {
        await rm(join(tools, "widget"), { recursive: true, force: true });
        await rm(counter, { force: true });
        const first = await pinnedToolHome(tool(counter, { relocatable }), signal());
        assert.equal(first, join(toolsHome(), "widget", "1.2.3"));
        const mark = JSON.parse(await readFile(join(first, ".pdd-kit-tool.json"), "utf8")) as { tool: string; version: string; id: string };
        assert.deepEqual([mark.tool, mark.version], ["widget", "1.2.3"]);
        assert.match(mark.id, /^[0-9a-f-]{36}$/);
        assert.equal(await pinnedToolHome(tool(counter, { relocatable }), signal()), first);
        assert.equal((await readFile(counter, "utf8")).trim().split("\n").length, 1, `installed once (relocatable: ${relocatable})`);
    }
});

test("an install into a tool's folder that was there already leaves it unmarked, and keeps what was in it", async t => {
    const tools = await online(t);
    const dir = join(tools, "widget", "1.2.3");
    await mkdir(dir, { recursive: true });
    await writeFile(join(dir, "notes.md"), "mine\n");
    assert.equal(await pinnedToolHome(tool(join(tools, "installs"), { relocatable: false }), signal()), dir);
    assert.equal(await readFile(join(dir, "notes.md"), "utf8"), "mine\n");
    await assert.rejects(access(join(dir, ".pdd-kit-tool.json")), { code: "ENOENT" });
});

test("an install that fails stops with the tool, its version, the command and its error, and the hosts to allow; it leaves no half-made copy to be taken for the tool", async t => {
    const tools = await online(t);
    await assert.rejects(pinnedToolHome(tool(join(tools, "installs"), { fail: true }), signal()), (error: unknown) => {
        assert.ok(error instanceof ToolInstallStop);
        assert.deepEqual([error.tool, error.version], ["widget", "1.2.3"]);
        assert.match(error.message, /^widget 1\.2\.3 isn't installed, and installing it into .*widget[\\/]1\.2\.3 failed: `sh -c .*` exited 3: no route to host\. (?:This is Windows, .*? )?Its install downloads from widgets\.example\.org: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup\. Then run this again\.$/);
        return true;
    });
    await assert.rejects(access(join(tools, "widget", "1.2.3")), { code: "ENOENT" });
});

test("a tool with no archive for this platform stops before any install command runs, naming the tool, its pin, this platform and the platforms it has; a copy already there is used", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs.log");
    const elsewhere = platformOf() === "linux-x64" ? "darwin-arm64" : "linux-x64";
    const only: PinnedTool = { ...tool(counter), relocatable: true, artifacts: () => ({ base: "https://widgets.example.org/", files: { [elsewhere]: { file: "widget.zip", sha256: "0".repeat(64), into: "." } } }) };
    await assert.rejects(pinnedToolHome(only, signal()), (error: unknown) => {
        assert.ok(error instanceof ToolInstallStop);
        assert.deepEqual([error.tool, error.version], ["widget", "1.2.3"]);
        assert.equal(error.message, `widget 1.2.3 isn't installed, and pdd-kit has no build of it for this platform, ${platformOf()}: it installs it on ${elsewhere}. Check this unit on that platform.`);
        return true;
    });
    assert.equal(await access(counter).then(() => true, () => false), false, "no install command ran");
    await mkdir(join(tools, "widget", "1.2.3"), { recursive: true });
    await writeFile(join(tools, "widget", "1.2.3", "tool"), "1.2.3\n");
    assert.equal(await pinnedToolHome(only, signal()), join(tools, "widget", "1.2.3"), "a copy someone built is used as it is");
});

test("a tool's archive for this platform is checked against its SHA-256 and unpacked into the tool's folder before its install commands run; another SHA-256 unpacks nothing", async t => {
    const tools = await online(t);
    const served = await mkdtemp(join(tmpdir(), "pdd-kit-artifacts-"));
    t.after(() => rm(served, { recursive: true, force: true }));
    const archive = zip([{ name: "widget-1.2.3/bin/widget", content: "#!/bin/sh\necho 1.2.3\n", mode: 0o100755, deflate: true }, { name: "widget-1.2.3/VERSION", content: "1.2.3\n", mode: 0o100644 }]);
    await writeFile(join(served, "widget-1.2.3-here.zip"), archive);
    const sha256 = createHash("sha256").update(archive).digest("hex");
    const counter = join(tools, "installs.log");
    const unpacked: PinnedTool = {
        ...tool(counter),
        relocatable: true,
        installed: async dir => (await readFile(join(dir, "opt", "widget-1.2.3", "VERSION"), "utf8").catch(() => "")).trim() === "1.2.3",
        install: () => [{ argv: ["sh", "-c", 'test -x opt/widget-1.2.3/bin/widget && echo x >> "$1"', "sh", counter] }],
        artifacts: () => ({ base: `${pathToFileURL(served).href}/`, files: { [platformOf()]: { file: "widget-1.2.3-here.zip", sha256, into: "opt" } } }),
    };
    const wrong: PinnedTool = { ...unpacked, relocatable: true, artifacts: () => ({ ...unpacked.artifacts!(), files: { [platformOf()]: { file: "widget-1.2.3-here.zip", sha256: "f".repeat(64), into: "opt" } } }) };
    await assert.rejects(pinnedToolHome(wrong, signal()), (error: unknown) => {
        assert.ok(error instanceof ToolInstallStop);
        assert.match(error.message, new RegExp(`widget-1\\.2\\.3-here\\.zip has SHA-256 ${sha256}, not the ${"f".repeat(64)} pdd-kit pins, so nothing was installed`));
        return true;
    });
    await assert.rejects(access(join(tools, "widget")), { code: "ENOENT" }, "nothing of it is left in the tools folder, not even the tool's empty folder");
    assert.equal(await readFile(counter, "utf8").catch(() => undefined), undefined, "no install command ran after the archive was refused");

    const dir = await pinnedToolHome(unpacked, signal());
    assert.equal(dir, join(tools, "widget", "1.2.3"));
    assert.equal(await readFile(join(dir, "opt", "widget-1.2.3", "VERSION"), "utf8"), "1.2.3\n");
    if (process.platform !== "win32") assert.equal((await stat(join(dir, "opt", "widget-1.2.3", "bin", "widget"))).mode & 0o777, 0o755, "an executable keeps its mode");
    assert.equal((await readFile(counter, "utf8")).trim(), "x", "the install command ran once, after the archive was unpacked");
});

// A tool's folder could hold a link where its archive unpacks, and the archive's files would have landed where the link
// leads.
test("a tool's archive never lands through a link: it is unpacked in a folder of its own beside the tool's place, and the installer refuses a link where it unpacks", async t => {
    const tools = await online(t);
    const served = await mkdtemp(join(tmpdir(), "pdd-kit-artifacts-"));
    const outside = await mkdtemp(join(tmpdir(), "pdd-kit-outside-"));
    t.after(() => Promise.all([rm(served, { recursive: true, force: true }), rm(outside, { recursive: true, force: true })]));
    const archive = zip([{ name: "widget-1.2.3/VERSION", content: "1.2.3\n" }]);
    await writeFile(join(served, "widget.zip"), archive);
    const sha256 = createHash("sha256").update(archive).digest("hex");
    const linked: PinnedTool = {
        ...tool(join(tools, "installs.log")),
        relocatable: true,
        installed: async dir => (await readFile(join(dir, "opt", "widget-1.2.3", "VERSION"), "utf8").catch(() => "")).trim() === "1.2.3",
        install: () => [],
        artifacts: () => ({ base: `${pathToFileURL(served).href}/`, files: { [platformOf()]: { file: "widget.zip", sha256, into: "opt" } } }),
    };
    const dir = join(tools, "widget", "1.2.3");
    await mkdir(dir, { recursive: true });
    // A junction on Windows, which needs no privilege to make and which Windows follows as a link.
    const linkTo = (target: string, path: string) => symlink(target, path, process.platform === "win32" ? "junction" : "dir");
    await linkTo(outside, join(dir, "opt"));
    assert.equal(await pinnedToolHome(linked, signal()), dir);
    assert.deepEqual(await readdir(outside), [], "nothing landed where the link led");
    assert.ok((await lstat(join(dir, "opt"))).isDirectory(), "the tool's folder holds what the archive does");

    const installer = fileURLToPath(new URL("../scripts/artifact-install.mjs", import.meta.url));
    const folder = await mkdtemp(join(tmpdir(), "pdd-kit-linked-"));
    t.after(() => rm(folder, { recursive: true, force: true }));
    await linkTo(outside, join(folder, "opt"));
    for (const into of ["opt", "opt/deeper"]) {
        await assert.rejects(promisify(execFile)("node", [installer, `${pathToFileURL(served).href}/widget.zip`, sha256, into, folder]), (error: { code?: number; stderr?: string }) => {
            assert.equal(error.code, 1);
            assert.equal(error.stderr, `${join(folder, "opt")} is a link, so nothing was unpacked through it and nothing was installed\n`);
            return true;
        }, into);
    }
    // The folder it unpacks into, itself a link: refused too, even where it unpacks into that folder as it is.
    const linkedFolder = join(folder, "linked");
    await linkTo(outside, linkedFolder);
    await assert.rejects(promisify(execFile)("node", [installer, `${pathToFileURL(served).href}/widget.zip`, sha256, ".", linkedFolder]), (error: { code?: number; stderr?: string }) => {
        assert.equal(error.code, 1);
        assert.equal(error.stderr, `${linkedFolder} is a link, so nothing was unpacked through it and nothing was installed\n`);
        return true;
    });
    assert.deepEqual(await readdir(outside), [], "and nothing landed where it leads");
});

// pdd-kit's own release is private, and a private release's download URL answers 404 even to a signed-in request: only
// GitHub's API, as gh uses it, gives its files.
test("a tool whose archives a GitHub release holds for the signed-in person is downloaded with the signed-in gh, its SHA-256 checked as any other's; a gh that isn't signed in says how to sign in", { skip: process.platform === "win32" ? "the stand-in gh is a shell script" : false }, async t => {
    const tools = await online(t);
    const root = await mkdtemp(join(tmpdir(), "pdd-kit-gh-release-"));
    t.after(() => rm(root, { recursive: true, force: true }));
    const assets = join(root, "assets");
    await mkdir(assets);
    const archive = zip([{ name: "VERSION", content: "1.2.3\n" }]);
    await writeFile(join(assets, "widget-1.2.3-here.zip"), archive);
    // A gh that is signed in when SIGNED_IN is set, and serves the release's files, logging what it is asked.
    const bin = join(root, "bin");
    await mkdir(bin);
    await writeFile(join(bin, "gh"), [
        "#!/bin/sh",
        `echo "$*" >> ${JSON.stringify(join(root, "gh.log"))}`,
        'if [ "$*" = "auth status --hostname github.com --active" ]; then [ -n "${SIGNED_IN:-}" ]; exit $?; fi',
        'if [ "$1 $2" = "release download" ]; then shift 2; while [ $# -gt 0 ]; do case "$1" in -R) [ "$2" = github.com/owner/tools ] || exit 1; shift 2 ;; -p) p="$2"; shift 2 ;; -O) o="$2"; shift 2 ;; --) [ "$2" = tools-1 ] || exit 1; shift 2 ;; *) exit 2 ;; esac; done; cp "$ASSETS/$p" "$o"; exit $?; fi',
        "exit 1",
    ].join("\n"), { mode: 0o755 });
    const saved = { PATH: process.env.PATH, ASSETS: process.env.ASSETS, SIGNED_IN: process.env.SIGNED_IN };
    // Before it on PATH, a gh this process can't run, and a relative folder: neither is the gh the install uses.
    const unrunnable = join(root, "unrunnable");
    await mkdir(unrunnable);
    await writeFile(join(unrunnable, "gh"), "#!/bin/sh\nexit 9\n", { mode: 0o644 });
    process.env.PATH = ["relative-bin", unrunnable, bin, process.env.PATH].join(delimiter);
    process.env.ASSETS = assets;
    t.after(() => { for (const [key, value] of Object.entries(saved)) { if (value === undefined) delete process.env[key]; else process.env[key] = value; } });
    const released: PinnedTool = {
        ...tool(join(tools, "installs.log")),
        relocatable: true,
        installed: async dir => (await readFile(join(dir, "VERSION"), "utf8").catch(() => "")).trim() === "1.2.3",
        install: () => [],
        artifacts: () => ({ base: "https://github.com/owner/tools/releases/download/tools-1/", signIn: "github", files: { [platformOf()]: { file: "widget-1.2.3-here.zip", sha256: createHash("sha256").update(archive).digest("hex"), into: "." } } }),
    };
    delete process.env.SIGNED_IN;
    await assert.rejects(pinnedToolHome(released, signal()), (error: unknown) => {
        assert.ok(error instanceof ToolInstallStop);
        assert.match(error.message, /exited 1: widget-1\.2\.3-here\.zip is in release tools-1 of owner\/tools, which needs your GitHub sign-in, and gh isn't signed in to github\.com here: sign in with gh auth login, then run this again\. /);
        return true;
    });
    process.env.SIGNED_IN = "1";
    assert.equal(await readFile(join(await pinnedToolHome(released, signal()), "VERSION"), "utf8"), "1.2.3\n");
    assert.match(await readFile(join(root, "gh.log"), "utf8"), /^auth status --hostname github\.com --active\nauth status --hostname github\.com --active\nrelease download -R github\.com\/owner\/tools -p widget-1\.2\.3-here\.zip -O \S+ -- tools-1\n$/);

    // A URL whose parts could read as an option, a pattern, a path or another host is refused before gh runs.
    const installer = fileURLToPath(new URL("../scripts/artifact-install.mjs", import.meta.url));
    const sum = createHash("sha256").update(archive).digest("hex");
    for (const bad of ["owner/tools/releases/download/-R/widget.zip", "owner/tools/releases/download/tools-1/*.zip", "owner/tools/releases/download/tools-1/..", "../x/releases/download/tools-1/widget.zip", "owner/tools/releases/download/tools-1/w%2F.zip", "owner/tools/releases/download/tools-1/w?x.zip"]) {
        await assert.rejects(promisify(execFile)("node", [installer, `https://github.com/${bad}`, sum, ".", join(root, "out"), "github"]), (error: { code?: number }) => error.code === 2, bad);
    }
    assert.doesNotMatch(await readFile(join(root, "gh.log"), "utf8"), /-R\n|\*|\.\.|%|\?/, "gh never ran for them");
});

// A Linux build of a tool needs at least the glibc its binaries were linked against: on an older Linux it would fail to
// start, after a download of up to gigabytes.
test("on Linux, a tool's archive that needs a newer glibc than this machine's stops before anything is downloaded, naming the tool, its pin, the glibc it needs and this machine's", { skip: process.platform === "linux" ? false : "glibc is Linux's" }, async t => {
    const tools = await online(t);
    const served = await mkdtemp(join(tmpdir(), "pdd-kit-artifacts-"));
    t.after(() => rm(served, { recursive: true, force: true }));
    const archive = zip([{ name: "VERSION", content: "1.2.3\n" }]);
    await writeFile(join(served, "widget.zip"), archive);
    const counter = join(tools, "installs.log");
    const floored: PinnedTool = {
        ...tool(counter),
        relocatable: true,
        installed: async dir => (await readFile(join(dir, "VERSION"), "utf8").catch(() => "")).trim() === "1.2.3",
        install: () => [{ argv: ["sh", "-c", 'echo x >> "$1"', "sh", counter] }],
        artifacts: () => ({ base: `${pathToFileURL(served).href}/`, files: { [platformOf()]: { file: "widget.zip", sha256: createHash("sha256").update(archive).digest("hex"), into: ".", glibc: "2.38" } } }),
    };
    // This machine's glibc, as Node's own report gives it.
    const report = process.report.getReport;
    t.after(() => { process.report.getReport = report; });
    const glibc = (version: string) => { process.report.getReport = (() => ({ header: { glibcVersionRuntime: version } })) as typeof report; };
    glibc("2.35");
    await assert.rejects(pinnedToolHome(floored, signal()), (error: unknown) => {
        assert.ok(error instanceof ToolInstallStop);
        assert.equal(error.message, `widget 1.2.3 isn't installed, and its build for ${platformOf()} needs glibc 2.38 or later, and this machine has glibc 2.35: check this unit on a Linux with glibc 2.38 or later.`);
        return true;
    });
    assert.equal(await readFile(counter, "utf8").catch(() => undefined), undefined, "nothing ran");
    glibc("2.38");
    assert.equal(await readFile(join(await pinnedToolHome(floored, signal()), "VERSION"), "utf8"), "1.2.3\n", "the glibc it needs, or later, installs it");
});

// A tool can come as several archives, each under the size a release file may have: every part goes into the same folder,
// a folder two parts both hold made of both, before the tool moves into place.
test("a tool in several parts installs every part into the one folder, merging the folders they share; a file two parts both hold stops it", async t => {
    const tools = await online(t);
    const served = await mkdtemp(join(tmpdir(), "pdd-kit-artifacts-"));
    t.after(() => rm(served, { recursive: true, force: true }));
    const parts = {
        "lake.part1.zip": zip([{ name: "LemmaScript/", mode: 0o40755 }, { name: "LemmaScript/A.olean", content: "a" }]),
        "lake.part2.zip": zip([{ name: "LemmaScript/B.olean", content: "b" }, { name: "VERSION", content: "1.2.3\n" }]),
        "again.zip": zip([{ name: "LemmaScript/A.olean", content: "other" }]),
    };
    for (const [file, bytes] of Object.entries(parts)) await writeFile(join(served, file), bytes);
    const row = (files: (keyof typeof parts)[]) => files.map(file => ({ file, sha256: createHash("sha256").update(parts[file]).digest("hex"), into: "." }));
    const parted = (files: (keyof typeof parts)[], version: string): PinnedTool => ({
        ...tool(join(tools, "installs.log")),
        version,
        relocatable: true,
        installed: async dir => (await readFile(join(dir, "VERSION"), "utf8").catch(() => "")).trim() === "1.2.3",
        install: () => [],
        artifacts: () => ({ base: `${pathToFileURL(served).href}/`, files: { [platformOf()]: row(files) } }),
    });
    const dir = await pinnedToolHome(parted(["lake.part1.zip", "lake.part2.zip"], "1.2.3"), signal());
    assert.deepEqual([await readFile(join(dir, "LemmaScript", "A.olean"), "utf8"), await readFile(join(dir, "LemmaScript", "B.olean"), "utf8")], ["a", "b"]);
    await assert.rejects(pinnedToolHome(parted(["lake.part1.zip", "again.zip", "lake.part2.zip"], "1.2.4"), signal()), (error: unknown) => {
        assert.ok(error instanceof ToolInstallStop);
        assert.match(error.message, /exited 1: \S+A\.olean is in two of the tool's archives, so nothing was installed/);
        return true;
    });
});

// On a fresh machine, neither pdd-kit's tools folder nor the folder it is in is there yet.
test("a first install makes the tools folder and the folders on the way to it, the person's own, and installs there", async t => {
    const tools = await online(t);
    const home = join(tools, "fresh", "home", ".pdd-kit", "tools");
    process.env.PDD_KIT_TOOLS_HOME = home;
    const dir = await pinnedToolHome(tool(join(tools, "installs.log")), signal());
    assert.equal(dir, join(home, "widget", "1.2.3"));
    assert.equal((await readFile(join(dir, "tool"), "utf8")).trim(), "1.2.3");
    if (process.platform !== "win32") {
        for (const folder of [join(tools, "fresh"), home, join(home, "widget")]) assert.equal((await stat(folder)).mode & 0o777, 0o700, folder);
    }
});

/**
 * The widget's install: it appends a line to the file `$1` names, makes the folder `$2` while it runs (so two installs
 * running at once fail), makes `bin`, which must not be there yet (as elan-init's links must not), and writes the file
 * the widget's check reads; then, by `$3`, it pauses (`pause`), waits while the file `$4` is there (`wait`), or goes on
 * at once; and it writes `done` last. So a folder passes the widget's check before its install has finished.
 */
const widgetInstall = 'echo x >> "$1"; mkdir "$2" || exit 9; mkdir bin && echo 1.2.3 > bin/tool && case "$3" in pause) sleep 0.5 ;; wait) while [ -e "$4" ]; do sleep 0.1; done ;; esac && echo > done; status=$?; rmdir "$2"; exit $status';

/** The widget, installed with `widgetInstall` in `mode`, counting its installs in `counter`. */
const widget = (tools: string, counter: string, relocatable: boolean, mode = "pause", keep = ""): PinnedTool => ({
    tool: "widget",
    version: "1.2.3",
    installed: async dir => (await readFile(join(dir, "bin", "tool"), "utf8").catch(() => "")).trim() === "1.2.3",
    install: () => [{ argv: ["sh", "-c", widgetInstall, "sh", counter, join(tools, "overlap"), mode, keep] }],
    hosts: ["widgets.example.org"],
    relocatable,
});

/** What a Node process of its own runs: `pinnedToolHome` for the widget, printing the folder and whether its install had finished then, or the error. */
const installScript = `
    const { pinnedToolHome } = await import(process.env.WIDGET_INSTALL_TS);
    const { existsSync } = await import("node:fs");
    const { readFile } = await import("node:fs/promises");
    const { join } = await import("node:path");
    const e = process.env;
    const tool = {
        tool: "widget", version: "1.2.3", hosts: ["widgets.example.org"], relocatable: e.WIDGET_RELOCATABLE === "true",
        installed: async dir => (await readFile(join(dir, "bin", "tool"), "utf8").catch(() => "")).trim() === "1.2.3",
        install: () => [{ argv: ["sh", "-c", e.WIDGET_SCRIPT, "sh", e.WIDGET_COUNTER, e.WIDGET_OVERLAP, e.WIDGET_MODE, e.WIDGET_KEEP] }],
    };
    try {
        const dir = await pinnedToolHome(tool, AbortSignal.timeout(120_000));
        process.stdout.write(dir + (existsSync(join(dir, "done")) ? " finished" : " unfinished"));
    } catch (error) { process.stdout.write("FAILED " + error.message); }`;

/** Runs `pinnedToolHome` for the widget in a Node process of its own (see `installScript`). */
function installInProcess(tools: string, counter: string, relocatable: boolean, mode = "pause", keep = "") {
    const env: NodeJS.ProcessEnv = {
        ...process.env, PDD_KIT_TOOLS_HOME: tools,
        WIDGET_INSTALL_TS: pathToFileURL(fileURLToPath(new URL("../src/backends/install.ts", import.meta.url))).href,
        WIDGET_SCRIPT: widgetInstall, WIDGET_COUNTER: counter, WIDGET_OVERLAP: join(tools, "overlap"), WIDGET_MODE: mode, WIDGET_KEEP: keep, WIDGET_RELOCATABLE: String(relocatable),
    };
    delete env.ATOMIC_OFFLINE;
    return execFile(process.execPath, ["--input-type=module", "-e", installScript], { env, timeout: 180_000 });
}

/** What a process `installInProcess` started printed, once it ends. */
const printed = (child: ReturnType<typeof execFile>) => new Promise<string>((done, fail) => {
    let out = "";
    child.stdout!.on("data", (text: string) => { out += text; });
    child.on("error", fail);
    child.on("close", () => done(out));
});

const lines = async (file: string) => (await readFile(file, "utf8").catch(() => "")).split("\n").filter(Boolean).length;
const until = async (condition: () => Promise<boolean> | boolean) => { while (!await condition()) await new Promise(done => setTimeout(done, 50)); };
const runs = (pid: number) => { try { process.kill(pid, 0); return true; } catch { return false; } };

/**
 * Kills the install `holding` started, and lets the command it ran end. On Windows, Node ends a process's commands with
 * it, so that command, killed too, leaves its `overlap` folder behind, which is removed; elsewhere it runs on until
 * `keep` goes, as a command whose install was killed does, and ends as it would.
 */
async function killed(tools: string, holder: Awaited<ReturnType<typeof holding>>) {
    holder.child.kill("SIGKILL");
    await holder.ended;
    await rm(holder.keep, { force: true });
    await until(() => !runs(holder.command.pid));
    await rm(join(tools, "overlap"), { recursive: true, force: true });
}

/**
 * Starts an install in a process of its own whose command waits while `keep` is there, and returns once that command
 * runs: the process, and the lock's owner and command records.
 */
async function holding(tools: string, counter: string, relocatable: boolean) {
    const keep = join(tools, `keep-${Math.random()}`);
    await writeFile(keep, "");
    const before = await lines(counter);
    const child = installInProcess(tools, counter, relocatable, "wait", keep);
    const ended = new Promise(done => child.on("close", done));
    const generation = before === 0 ? 1 : 2;
    const lock = join(tools, "widget", `1.2.3.lock.${generation}`);
    await until(async () => await lines(counter) > before && (await readFile(join(lock, "command.json"), "utf8").catch(() => "")).includes("pid"));
    const owner = JSON.parse(await readFile(join(lock, "owner.json"), "utf8")) as { id: string; pid: number; host: string; start?: string };
    const command = JSON.parse(await readFile(join(lock, "command.json"), "utf8")) as { pid: number; start?: string };
    return { child, ended, keep, lock, owner, command };
}

test("eight installs of one tool at once, each in a process of its own, install it once, and every one ends with the same finished install, whether it is moved into place or installed in place; folders beside it pdd-kit didn't make stay", async t => {
    const tools = await online(t);
    for (const relocatable of [true, false]) {
        await rm(join(tools, "widget"), { recursive: true, force: true });
        for (const someones of ["1.2.3.lock-backup", "1.2.3.lock.dead-mine"]) {
            await mkdir(join(tools, "widget", someones), { recursive: true });
            await writeFile(join(tools, "widget", someones, "notes.md"), "mine\n");
        }
        const counter = join(tools, `installs-${relocatable}`);
        const results = await Promise.all(Array.from({ length: 8 }, () => printed(installInProcess(tools, counter, relocatable))));
        const dir = join(tools, "widget", "1.2.3");
        assert.deepEqual(results, Array(8).fill(`${dir} finished`), `every install returns the tool's folder, its install finished (relocatable: ${relocatable})`);
        assert.equal(await lines(counter), 1, `one install ran; the others reused it (relocatable: ${relocatable})`);
        const mark = JSON.parse(await readFile(join(dir, ".pdd-kit-tool.json"), "utf8")) as { tool: string; version: string };
        assert.deepEqual([mark.tool, mark.version], ["widget", "1.2.3"]);
        const record = relocatable ? [] : ["1.2.3.install.json"];
        assert.deepEqual((await readdir(join(tools, "widget"))).sort(), ["1.2.3", ...record, "1.2.3.lock-backup", "1.2.3.lock.dead-mine"], "no lock or staging folder is left, only the install record of a tool that builds in place, and the folders someone else made stay");
    }
});

test("an install's lock is never taken from it while it or the command it runs still runs, however long ago it was refreshed; once both have stopped, the next install takes it over and finishes the tool the dead one left half built", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const holder = await holding(tools, counter, false);
    t.after(async () => { holder.child.kill("SIGKILL"); await rm(holder.keep, { force: true }); });
    assert.deepEqual([holder.owner.pid, holder.owner.host], [holder.child.pid, hostname()], "the lock names the install holding it and its machine");
    const twoHoursAgo = new Date(Date.now() - 2 * 60 * 60_000);
    const waited = async (why: string) => {
        await utimes(join(holder.lock, "owner.json"), twoHoursAgo, twoHoursAgo);
        await assert.rejects(pinnedToolHome(widget(tools, counter, false), AbortSignal.timeout(4_000)), /aborted/, why);
        assert.equal((JSON.parse(await readFile(join(holder.lock, "owner.json"), "utf8")) as { id: string }).id, holder.owner.id, `${why}, and leaves the lock as it was`);
    };
    await waited("an install waits for a holder that runs but hasn't refreshed its lock, and doesn't take its half-built folder");
    if (process.platform === "win32") {
        await killed(tools, holder);
    } else {
        holder.child.kill("SIGKILL");
        await holder.ended;
        assert.ok(runs(holder.command.pid), "the command a killed install started runs on");
        await waited("and for the command a killed holder started, which still runs");
        await killed(tools, holder);
    }
    assert.equal(await printed(installInProcess(tools, counter, false, "now")), `${join(tools, "widget", "1.2.3")} finished`);
    assert.equal(await lines(counter), 2, "the install that took the lock over installed the tool again, in the folder the dead one left emptied first");
    assert.deepEqual((await readdir(join(tools, "widget"))).filter(name => name.startsWith("1.2.3.lock")), ["1.2.3.lock.1"], "it gave its own lock back; the dead install's stays, as all a dead install leaves does");
});

test("of eight installs that find a dead install's lock at once, one takes it over and installs the tool, and the others wait for it and use that copy", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const holder = await holding(tools, counter, false);
    t.after(() => rm(holder.keep, { force: true }));
    await killed(tools, holder);
    const results = await Promise.all(Array.from({ length: 8 }, () => printed(installInProcess(tools, counter, false))));
    assert.deepEqual(results, Array(8).fill(`${join(tools, "widget", "1.2.3")} finished`), "none ran an install while another did");
    assert.equal(await lines(counter), 2, "the dead install's and one more");
    assert.deepEqual((await readdir(join(tools, "widget"))).filter(name => name.startsWith("1.2.3.lock")), ["1.2.3.lock.1"]);
});

test("eight installs that find an old generation folder naming no install, which no install made, take turns past it", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const lock = join(tools, "widget", "1.2.3.lock.1");
    await mkdir(lock, { recursive: true });
    const twoHoursAgo = new Date(Date.now() - 2 * 60 * 60_000);
    await utimes(lock, twoHoursAgo, twoHoursAgo);
    const results = await Promise.all(Array.from({ length: 8 }, () => printed(installInProcess(tools, counter, false))));
    assert.deepEqual(results, Array(8).fill(`${join(tools, "widget", "1.2.3")} finished`), "none ran an install while another did");
    assert.equal(await lines(counter), 1);
    assert.deepEqual((await readdir(join(tools, "widget"))).sort(), ["1.2.3", "1.2.3.install.json", "1.2.3.lock.1"], "and the folder no install made stays");
});

test("installs that take turns many times over, past a dead install's lock, never run at once", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const holder = await holding(tools, counter, false);
    t.after(() => rm(holder.keep, { force: true }));
    await killed(tools, holder);
    // An install that always fails: every one takes the lock, finds the tool unfinished, runs, and gives the lock back.
    const failing = (n: number) => ({ ...widget(tools, counter, false, "now"), version: "1.2.3", install: () => [{ argv: ["sh", "-c", 'echo x >> "$1"; mkdir "$2" || { echo overlap >> "$3"; exit 9; }; sleep 0.05; rmdir "$2"; exit 3', "sh", counter, join(tools, "overlap"), join(tools, `overlaps-${n}`)] }] });
    const rounds = await Promise.all(Array.from({ length: 8 }, async (_, n) => {
        for (let round = 0; round < 4; round++) await assert.rejects(pinnedToolHome(failing(n), AbortSignal.timeout(60_000)), /exited 3/);
    }));
    assert.equal(rounds.length, 8);
    assert.deepEqual((await readdir(tools)).filter(name => name.startsWith("overlaps-")), [], "no install found another running");
    assert.equal(await lines(counter), 1 + 8 * 4);
    assert.deepEqual((await readdir(join(tools, "widget"))).filter(name => name.startsWith("1.2.3.lock")), ["1.2.3.lock.1"], "and each gave its lock back");
});

test("a generation folder no install made, even an empty one, is never taken for a lock, nor lets a second install in beside the one holding it", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const holder = await holding(tools, counter, false);
    t.after(async () => { holder.child.kill("SIGKILL"); await rm(holder.keep, { force: true }); });
    const planted = join(tools, "widget", "1.2.3.lock.2");
    await mkdir(planted);
    const twoHoursAgo = new Date(Date.now() - 2 * 60 * 60_000);
    await utimes(planted, twoHoursAgo, twoHoursAgo);
    await assert.rejects(pinnedToolHome(widget(tools, counter, false), AbortSignal.timeout(4_000)), /aborted/, "an install still waits for the holder below it");
    assert.deepEqual((await readdir(join(tools, "widget"))).filter(name => name.startsWith("1.2.3.lock")).sort(), ["1.2.3.lock.1", "1.2.3.lock.2"], "and takes no generation above it");
    await rm(holder.keep);
    assert.equal(await printed(holder.child), `${join(tools, "widget", "1.2.3")} finished`, "the holder still holds its lock, and finishes");
    assert.equal(await lines(counter), 1);
    assert.deepEqual((await readdir(join(tools, "widget"))).filter(name => name.startsWith("1.2.3.lock")), ["1.2.3.lock.2"], "it gave its lock back, and the folder no install made stays");
});

/** Runs test/support/install-handoff.mjs, with the first command's id given to a later process when `reused`. */
async function handoff(reused: boolean) {
    const env: NodeJS.ProcessEnv = { ...process.env, INSTALL_TS: pathToFileURL(fileURLToPath(new URL("../src/backends/install.ts", import.meta.url))).href, HANDOFF_REUSED: reused ? "1" : "0" };
    delete env.ATOMIC_OFFLINE;
    const { stdout } = await execFileAsync(process.execPath, [fileURLToPath(new URL("./support/install-handoff.mjs", import.meta.url))], { env, timeout: 60_000 });
    const result = JSON.parse(stdout) as { waiterExit: number; secondRuns: boolean; ranTogether: boolean };
    assert.equal(result.secondRuns, true, "the killed install's second command still ran when the waiter went on");
    assert.equal(result.ranTogether, false, "and the waiter didn't install while it did");
    assert.notEqual(result.waiterExit, 0, "it waited until its signal ended the wait");
}

test("a lock is not taken over from a killed install whose next command started just after the waiting install read the lock", { skip: process.platform === "win32" ? "Node ends a process's commands with it on Windows" : false }, () => handoff(false));

test("nor when the command the waiting install read has stopped and its id now runs another process", { skip: process.platform === "linux" ? false : "this reads a process's start from Linux's /proc" }, () => handoff(true));

test("nor while a process the killed install's command started runs on after that command stopped", { skip: process.platform === "win32" ? "Node ends a process's commands, and what they started, with it on Windows" : false }, async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const keep = join(tools, "keep");
    await writeFile(keep, "");
    t.after(() => rm(keep, { force: true }));
    // The install's command starts a process that runs on while `keep` ($2) is there, writing the folder, names it in
    // `builder` ($3), then waits for it. installScript hands the script WIDGET_COUNTER, WIDGET_OVERLAP and WIDGET_MODE.
    const script = 'echo x >> "$1"; (while [ -e "$2" ]; do echo . >> building; sleep 0.1; done) > /dev/null 2>&1 & echo $! > "$3"; wait';
    const builder = join(tools, "builder");
    const env: NodeJS.ProcessEnv = {
        ...process.env, PDD_KIT_TOOLS_HOME: tools,
        WIDGET_INSTALL_TS: pathToFileURL(fileURLToPath(new URL("../src/backends/install.ts", import.meta.url))).href,
        WIDGET_SCRIPT: script, WIDGET_COUNTER: counter, WIDGET_OVERLAP: keep, WIDGET_MODE: builder, WIDGET_KEEP: "", WIDGET_RELOCATABLE: "false",
    };
    delete env.ATOMIC_OFFLINE;
    const holder = execFile(process.execPath, ["--input-type=module", "-e", installScript], { env });
    const ended = new Promise(done => holder.on("close", done));
    const lock = join(tools, "widget", "1.2.3.lock.1");
    await until(async () => (await readFile(builder, "utf8").catch(() => "")).trim() !== "" && (await readFile(join(lock, "command.json"), "utf8").catch(() => "")).includes("pid"));
    const command = JSON.parse(await readFile(join(lock, "command.json"), "utf8")) as { pid: number };
    holder.kill("SIGKILL");
    await ended;
    process.kill(command.pid, "SIGKILL");
    await until(() => !runs(command.pid));
    const building = Number((await readFile(builder, "utf8")).trim());
    assert.ok(runs(building), "the process the command started runs on");
    await assert.rejects(pinnedToolHome(widget(tools, counter, false), AbortSignal.timeout(2_000)), /aborted/, "and the lock is waited for while it does");
    await rm(keep);
    await until(() => !runs(building));
    assert.match(await pinnedToolHome(widget(tools, counter, false), signal()), /1\.2\.3$/, "then taken over");
});

test("a lock whose install pdd-kit can't tell has stopped is waited for; after an hour a relocatable tool is installed over it, and one that builds in place stops and says to remove it", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const dead = spawn(process.execPath, ["-e", ""]);
    await once(dead, "exit");
    const twoHoursAgo = new Date(Date.now() - 2 * 60 * 60_000);
    // A lock as an install leaves it when it dies while it starts a command, and one from another machine.
    const left = async (relocatable: boolean, host: string, command: string, age?: Date) => {
        await rm(join(tools, "widget"), { recursive: true, force: true });
        const lock = join(tools, "widget", "1.2.3.lock.1");
        await mkdir(lock, { recursive: true });
        await writeFile(join(lock, "owner.json"), `${JSON.stringify({ id: "0f0e0d0c-0b0a-4908-8706-050403020100", host, pid: dead.pid, started: twoHoursAgo.toISOString() })}\n`);
        await writeFile(join(lock, "command.json"), command);
        if (age) await utimes(join(lock, "owner.json"), age, age);
        return lock;
    };
    for (const [host, command] of [[hostname(), '{"starting":true}\n'], [hostname(), "not json"], ["another-machine", "{}\n"]] as const) {
        await left(false, host, command);
        await assert.rejects(pinnedToolHome(widget(tools, counter, false), AbortSignal.timeout(2_000)), /aborted/, `waited for, while it is recent (${host}, ${command.trim()})`);
        const lock = await left(false, host, command, twoHoursAgo);
        await assert.rejects(pinnedToolHome(widget(tools, counter, false), signal()), (error: unknown) => {
            assert.ok(error instanceof ToolInstallStop);
            assert.match(error.message, /^widget 1\.2\.3 isn't installed: an install .* left its lock .*1\.2\.3\.lock\.1 1\d\d minutes ago, and a tool that builds in place isn't installed while that install may still write its folder\. If no install of it runs, remove .*1\.2\.3\.lock\.1, then run this again\.$/);
            return true;
        }, `a tool that builds in place isn't installed over it (${host})`);
        assert.equal(await lines(counter), 0);
        await rm(lock, { recursive: true });
        assert.match(await pinnedToolHome(widget(tools, counter, false), signal()), /1\.2\.3$/, "once a person removed it, it is installed");
        await rm(counter, { force: true });
        await left(true, host, command, twoHoursAgo);
        assert.match(await pinnedToolHome(widget(tools, counter, true), signal()), /1\.2\.3$/, `a relocatable tool is installed over it (${host})`);
        await rm(counter, { force: true });
    }
});

test("an install that no longer holds its lock stops before its next step", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const lock = join(tools, "widget", "1.2.3.lock.1");
    const taken: PinnedTool = {
        ...widget(tools, counter, false),
        install: () => [
            { argv: ["sh", "-c", 'echo x >> "$1"; mv "$2" "$2-taken"', "sh", counter, lock] },
            { argv: ["sh", "-c", 'echo y >> "$1"', "sh", counter] },
        ],
    };
    await assert.rejects(pinnedToolHome(taken, signal()), (error: unknown) => {
        assert.ok(error instanceof ToolInstallStop);
        assert.match(error.message, /^widget 1\.2\.3 isn't installed: another install took over its lock in .*widget while this one ran, so this one stopped\. Run this again\.$/);
        return true;
    });
    assert.equal(await readFile(counter, "utf8"), "x\n", "its next command never ran");
    assert.deepEqual((await readdir(join(tools, "widget"))).sort(), ["1.2.3", "1.2.3.install.json", "1.2.3.lock.1-taken"], "and it left the lock it no longer held alone");
});

test("an install that fails gives its lock back even when its staging folder can't be removed", { skip: process.platform === "win32" || process.getuid?.() === 0 ? "a folder its owner can't write to is POSIX's, for a user other than root" : false }, async t => {
    const tools = await online(t);
    const stuck: PinnedTool = { ...widget(tools, join(tools, "installs"), true), install: () => [{ argv: ["sh", "-c", "mkdir ro && echo x > ro/file && chmod 555 ro && exit 3"] }] };
    try {
        await assert.rejects(pinnedToolHome(stuck, signal()), /installing it into .* failed: .* exited 3/);
        const left = await readdir(join(tools, "widget"));
        assert.deepEqual(left.filter(name => name.startsWith("1.2.3.lock")), [], "the lock is given back");
        assert.equal(left.filter(name => name.startsWith("1.2.3.installing-")).length, 1, "and the staging folder stays, as one a dead install left");
    } finally {
        await execFileAsync("chmod", ["-R", "u+w", tools]);
    }
});

test("pdd-kit's own checkout of a tool that builds in place is used only once its install finished, or when no install of this pdd-kit touched it; a project's own checkout is used when it is built", async t => {
    const tools = await online(t);
    const counter = join(tools, "installs");
    const commit = "0123456789abcdef0123456789abcdef01234567";
    const program = (home: string) => join(home, "bin", "pal");
    // It counts each install in the file `$1` names when there is one, and builds a checkout of the commit `$2`.
    const build = '[ -z "$1" ] || echo x >> "$1"; mkdir -p .git bin && echo "$2" > .git/HEAD && printf "#!/bin/sh\\n" > bin/pal && chmod +x bin/pal';
    const pal: PinnedTool = {
        tool: "pal", version: commit, hosts: ["github.com"], relocatable: false,
        installed: async dir => isBuiltCheckout(dir, commit, program(dir)),
        install: () => [{ argv: ["sh", "-c", build, "sh", counter, commit] }],
    };
    const saved = process.env.PDD_KIT_TEST_PAL_HOME;
    t.after(() => { if (saved === undefined) delete process.env.PDD_KIT_TEST_PAL_HOME; else process.env.PDD_KIT_TEST_PAL_HOME = saved; });
    const ours = join(tools, "pal", commit);
    await mkdir(ours, { recursive: true });
    await execFileAsync("sh", ["-c", build, "sh", "", commit], { cwd: ours });
    assert.equal(await pinnedCheckout(ours, "PDD_KIT_TEST_PAL_HOME", pal, program, signal()), ours);
    assert.equal(await lines(counter), 0, "a built checkout no install of this pdd-kit touched, as an earlier one left it, is used as it is");
    // As an install of this pdd-kit leaves it when it dies: built far enough to pass the check, its record unfinished.
    await writeFile(`${ours}.install.json`, `${JSON.stringify({ tool: "pal", version: commit, owned: true, finished: null })}\n`);
    await writeFile(join(ours, "half-built"), "");
    assert.equal(await isBuiltCheckout(ours, commit, program(ours)), true);
    assert.equal(await pinnedCheckout(ours, "PDD_KIT_TEST_PAL_HOME", pal, program, signal()), ours);
    assert.equal(await lines(counter), 1, "pdd-kit's own checkout, which its install didn't finish, is installed again");
    await assert.rejects(access(join(ours, "half-built")), { code: "ENOENT" }, "from an empty folder");
    assert.equal(await pinnedCheckout(ours, "PDD_KIT_TEST_PAL_HOME", pal, program, signal()), ours);
    assert.equal(await lines(counter), 1, "and used once it has");
    assert.deepEqual((await readdir(join(tools, "pal"))).filter(name => name !== commit), [`${commit}.install.json`], "nothing is left beside it but its record");
    const project = await mkdtemp(join(tmpdir(), "pdd-kit-project-pal-"));
    t.after(() => rm(project, { recursive: true, force: true }));
    await execFileAsync("sh", ["-c", build, "sh", "", commit], { cwd: project });
    assert.equal(await pinnedCheckout(project, "PDD_KIT_TEST_PAL_HOME", pal, program, signal()), project, "a project's checkout that pdd-setup built is used as it is");
    assert.equal(await lines(counter), 1);
});

test("a tool that builds in place starts in an empty folder, as a git clone into it needs", async t => {
    await online(t);
    const repository = await mkdtemp(join(tmpdir(), "pdd-kit-repository-"));
    t.after(() => rm(repository, { recursive: true, force: true }));
    const git = (args: string[], cwd: string) => execFileAsync("git", ["-c", "user.name=t", "-c", "user.email=t@example.org", "-c", "init.defaultBranch=main", "-c", "commit.gpgsign=false", ...args], { cwd });
    await git(["init", "-q"], repository);
    await writeFile(join(repository, "tool"), "1.2.3\n");
    await git(["add", "tool"], repository);
    await git(["commit", "-q", "-m", "tool"], repository);
    const cloned: PinnedTool = {
        tool: "cloned", version: "1.2.3", hosts: ["example.org"], relocatable: false,
        installed: async dir => (await readFile(join(dir, "tool"), "utf8").catch(() => "")).trim() === "1.2.3",
        // As PAL's install does: a clone into the tool's folder unless one is there.
        install: () => [{ argv: ["sh", "-c", '[ -d .git ] || git clone -q "$1" "$PWD"', "sh", repository] }],
    };
    const dir = await pinnedToolHome(cloned, signal());
    assert.equal((await readFile(join(dir, "tool"), "utf8")).trim(), "1.2.3");
    assert.equal(await pinnedToolHome(cloned, signal()), dir, "and is used once it finished");
});

test("an offline session installs nothing and says what is missing", async t => {
    await online(t);
    process.env.ATOMIC_OFFLINE = "1";
    await assert.rejects(pinnedToolHome(tool("/nonexistent"), signal()), /^ToolInstallStop: widget 1\.2\.3 isn't installed in .*, and this session is offline \(ATOMIC_OFFLINE or PI_OFFLINE is set\), so pdd-kit downloads nothing: install it with pdd-setup, or run online\.$/);
});

test("lsc is installed as the pinned lemmascript npm package in a folder of its own", () => {
    assert.deepEqual(lscTool.install("x").map(command => command.argv), [["npm", "install", "--prefix", ".", "--no-save", "--no-audit", "--no-fund", `lemmascript@${lscPin.version}`]]);
    assert.deepEqual(lscTool.hosts, ["registry.npmjs.org"]);
});

test("a failed install on Windows says the failure quoted may be the tool itself not installing on Windows, and to check the unit on Linux; elsewhere it says only what to allow", () => {
    const widget = { tool: "pal", version: "124d56f8", hosts: ["github.com", "apt.llvm.org"] };
    const linux = installRemedy(widget, "linux");
    assert.equal(linux, "Its install downloads from github.com, apt.llvm.org: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup. Then run this again.");
    const windows = installRemedy(widget, "win32");
    assert.ok(windows.startsWith("This is Windows, and its install ran here as it is: when what it said is pal 124d56f8 itself not installing on Windows, check this unit on Linux, such as in WSL. "), windows);
    assert.ok(windows.endsWith(linux), "and what to allow, when it was the network");
});

// Each session start puts pdd-kit's bin folder on the PATH again, in one process for as long as it runs.
test("a folder put on the PATH again stays there once, first, with every other entry kept in order", t => {
    const saved = process.env.PATH;
    t.after(() => { process.env.PATH = saved; });
    process.env.PATH = ["/usr/local/bin", "/opt/pdd-kit/bin", "", "/usr/bin"].join(delimiter);
    onPath("/opt/pdd-kit/bin");
    onPath("/opt/pdd-kit/bin");
    assert.equal(process.env.PATH, ["/opt/pdd-kit/bin", "/usr/local/bin", "/usr/bin"].join(delimiter));
});
