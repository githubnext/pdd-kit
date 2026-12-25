import assert from "node:assert/strict";
import { execFile, spawnSync } from "node:child_process";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import type { AddressInfo } from "node:net";
import { join } from "node:path";
import { test } from "node:test";
import { promisify } from "node:util";

import { lemmascriptBootstrap } from "../src/backends/lemmascript/index.ts";
import { rustupInstallLines } from "../src/backends/rustup.ts";
import { verusInstallLines } from "../src/backends/verus/account.ts";
import { verusRelease } from "../src/backends/verus/release.ts";
import { temporary } from "./support/hermetic.ts";

const run = promisify(execFile);
const skip = process.platform === "win32" ? "the scripts run in a POSIX shell" : spawnSync("curl", ["--version"]).status === 0 ? false : "curl isn't on PATH";

const retries = "--connect-timeout 30 --retry 3 --retry-connrefused";

const scripts = {
    elan: lemmascriptBootstrap[1]!.run.argv[2]!,
    Lean: lemmascriptBootstrap[2]!.run.argv[2]!,
    rustup: rustupInstallLines("rustup", "none").join("\n"),
    Verus: verusInstallLines(verusRelease).join("\n"),
};

test("each download of the proof tools' installs tries again after a short network failure", () => {
    for (const [tool, script] of Object.entries(scripts)) {
        const downloads = script.split("\n").filter(line => /"\$curl" --/.test(line));
        assert.equal(downloads.length, 1, tool);
        assert.ok(downloads[0]!.includes(` ${retries} `), `${tool}: ${downloads[0]}`);
    }
});

test("curl with those options gets a file the server first refuses, and asks once for one that isn't there and writes nothing, so the checksum check stops the install", { skip }, async t => {
    let asked = 0;
    const server = createServer((request, response) => {
        asked++;
        response.statusCode = request.url === "/missing" ? 404 : asked === 1 ? 503 : 200;
        response.end("tool");
    }).listen(0, "127.0.0.1");
    t.after(() => server.close());
    await new Promise(resolve => server.once("listening", resolve));
    const address = `http://127.0.0.1:${(server.address() as AddressInfo).port}`;
    const folder = temporary("pdd-kit-curl-retries-");
    const download = (name: string) => run("curl", ["--disable", ...retries.split(" "), "-sSfL", "-o", join(folder, name), `${address}/${name}`]);
    await download("tool");
    assert.equal(readFileSync(join(folder, "tool"), "utf8"), "tool");
    assert.equal(asked, 2);
    // macOS's curl 8.14.1 exits 0 here with --retry, though it says the file isn't there.
    await download("missing").catch(() => {});
    assert.equal(asked, 3);
    assert.equal(existsSync(join(folder, "missing")), false);
    for (const [tool, script] of Object.entries(scripts)) {
        const lines = script.split("\n");
        assert.ok(lines.includes("set -eu"), tool);
        assert.match(lines[lines.findIndex(line => /"\$curl" --/.test(line)) + 1]!, /^sum="\$\(system_run sha256sum /, `${tool} reads the download's SHA-256 next, which fails without a file`);
    }
});

test("LemmaScript's checkout tries each clone up to three times, and fails when the last does", { skip }, () => {
    const lines = lemmascriptBootstrap[3]!.run.argv[2]!.split("\n");
    const retried = lines.find(line => line.startsWith("retried() {"))!;
    assert.equal(lines.filter(line => / clone /.test(line) && line.includes("git -c")).filter(line => !line.includes("retried git -c submodule.recurse=false clone")).length, 0, "no clone runs once only");
    for (const [failures, status, tries] of [[0, 0, 1], [2, 0, 3], [3, 7, 3]] as const) {
        const log = join(temporary("pdd-kit-clone-retries-"), "log");
        writeFileSync(log, "");
        const ran = spawnSync("sh", ["-c", `set -eu\nsleep() { :; }\nclone() { echo try >> "$1"; [ "$(wc -l < "$1")" -gt ${failures} ] || return 7; }\n${retried}\nretried clone "$1"\necho done`, "sh", log], { encoding: "utf8" });
        assert.equal(ran.status, status, ran.stderr);
        assert.equal(ran.stdout, status === 0 ? "done\n" : "");
        assert.equal(readFileSync(log, "utf8").split("\n").length - 1, tries);
    }
});
