import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

import { temporary } from "../packages/core/test/support/hermetic.ts";

// scripts/tools/palcs/fetch.mjs downloads one file of palcs's tool set and keeps it only when its digests are the pinned
// ones. Here it runs with a stand-in for Node's fetch, loaded with --import, that answers with the status and the body a
// test gives it, and logs each URL it is asked for.
const repo = fileURLToPath(new URL("..", import.meta.url));
const script = join(repo, "scripts/tools/palcs/fetch.mjs");
const url = "https://example.org/dotnet-runtime.tar.gz";
const body = "the runtime archive";
const sha256 = createHash("sha256").update(body).digest("hex");
const sha512 = createHash("sha512").update(body).digest("hex");

/** The script's run with `args`, the stand-in fetch answering `status` with `body`. */
function fetched(args: (dir: string) => string[], answer: { status: number; body: string } = { status: 200, body }) {
  const dir = temporary("pdd-kit-palcs-fetch-");
  const standIn = join(dir, "stand-in.mjs");
  const log = join(dir, "log");
  writeFileSync(standIn, `import { appendFileSync } from "node:fs";
globalThis.fetch = async url => {
  appendFileSync(${JSON.stringify(log)}, url + "\\n");
  const answer = ${JSON.stringify(answer)};
  return new Response(answer.status === 200 ? answer.body : null, { status: answer.status });
};
`);
  const run = spawnSync(process.execPath, ["--import", pathToFileURL(standIn).href, script, ...args(dir)], { encoding: "utf8" });
  const asked = existsSync(log) ? readFileSync(log, "utf8").split("\n").filter(Boolean) : [];
  const out = join(dir, "runtime.tar.gz");
  return { status: run.status, stdout: run.stdout, stderr: run.stderr, asked, kept: existsSync(out) ? readFileSync(out, "utf8") : undefined };
}

const outIn = (dir: string) => join(dir, "runtime.tar.gz");

test("a download whose SHA-256 and SHA-512 are the pinned ones is kept, and its digests printed", () => {
  const run = fetched(dir => [url, outIn(dir), sha256, sha512]);
  assert.equal(run.status, 0, run.stderr);
  assert.equal(run.kept, body);
  assert.deepEqual(JSON.parse(run.stdout), { url, sha256, sha512 });
  assert.deepEqual(run.asked, [url]);
});

test("with no SHA-512 pinned, a download whose SHA-256 is the pinned one is kept", () => {
  const run = fetched(dir => [url, outIn(dir), sha256]);
  assert.equal(run.status, 0, run.stderr);
  assert.equal(run.kept, body);
});

test("a download whose SHA-256 isn't the pinned one is removed, and its SHA-256 named", () => {
  const pin = "0".repeat(64);
  const run = fetched(dir => [url, outIn(dir), pin, sha512]);
  assert.equal(run.status, 1);
  assert.equal(run.kept, undefined);
  assert.equal(run.stderr, `${url} has SHA256 ${sha256}, not the pinned ${pin}\n`);
  assert.equal(run.stdout, "");
});

test("a download whose pinned SHA-512 isn't the one found is removed, even with the SHA-256 right; both wrong are both named", () => {
  const pin = "0".repeat(128);
  const one = fetched(dir => [url, outIn(dir), sha256, pin]);
  assert.equal(one.status, 1);
  assert.equal(one.kept, undefined);
  assert.equal(one.stderr, `${url} has SHA512 ${sha512}, not the pinned ${pin}\n`);
  const both = fetched(dir => [url, outIn(dir), "1".repeat(64), pin]);
  assert.equal(both.status, 1);
  assert.equal(both.kept, undefined);
  assert.equal(both.stderr, `${url} has SHA256 ${sha256}, not the pinned ${"1".repeat(64)}\n${url} has SHA512 ${sha512}, not the pinned ${pin}\n`);
});

test("arguments it doesn't take stop it with its usage before it asks for anything", () => {
  const usage = "usage: node fetch.mjs <https url> <out> <sha256> [sha512]\n";
  for (const args of [
    (dir: string) => ["http://example.org/dotnet-runtime.tar.gz", outIn(dir), sha256],
    (dir: string) => [url, outIn(dir), sha256.toUpperCase()],
    (dir: string) => [url, outIn(dir), sha256, sha256],
    (dir: string) => [url, outIn(dir), sha256, ""],
    (dir: string) => [url, "", sha256],
    () => [url],
    () => [],
  ]) {
    const run = fetched(args);
    assert.deepEqual({ status: run.status, stderr: run.stderr, asked: run.asked, kept: run.kept }, { status: 2, stderr: usage, asked: [], kept: undefined }, JSON.stringify(args("dir")));
  }
});

test("an answer other than OK stops it with the status, and writes nothing", () => {
  const run = fetched(dir => [url, outIn(dir), sha256, sha512], { status: 404, body: "" });
  assert.equal(run.status, 1);
  assert.equal(run.stderr, `${url} answered 404\n`);
  assert.equal(run.kept, undefined);
});
