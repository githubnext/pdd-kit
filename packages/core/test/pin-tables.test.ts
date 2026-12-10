import assert from "node:assert/strict";
import { describe, test } from "node:test";

import * as leanPins from "../src/backends/lean-kit/pins.ts";
import * as pulseCToolchain from "../src/backends/pulse-c/toolchain.ts";
import * as pulseCsharpSetup from "../src/backends/pulse-csharp/setup.ts";
import * as verusRelease from "../src/backends/verus/release.ts";

/** The pin tables of the proof tools pdd-kit installs, each module as it exports them. */
const tables: Record<string, Record<string, unknown>> = {
  "verus/release.ts": verusRelease,
  "lean-kit/pins.ts": leanPins,
  "pulse-c/toolchain.ts": pulseCToolchain,
  "pulse-csharp/setup.ts": pulseCsharpSetup,
};

/** The hosts pdd-kit downloads pinned tools from. A new host is a change to what pdd-kit trusts, made here on purpose. */
const allowedHosts = new Set([
  "github.com",
  "raw.githubusercontent.com",
  "static.rust-lang.org",
  "ftp.gnu.org",
  "builds.dotnet.microsoft.com",
  "opam.ocaml.org",
  "dot.net",
]);

/** URLs a pin elsewhere in the tables covers by a full commit: the git source the tool is checked out from at it. */
const pinnedByCommit = new Map<string, string>([[verusRelease.verusSource, verusRelease.verusRelease.commit]]);

/**
 * URLs no pin covers yet, each with why. The list only shrinks: a URL that is pinned now, or gone, fails the test until
 * its entry is deleted, and a new unpinned URL fails it until it is pinned.
 */
const unpinned = new Map<string, string>([
  ["https://github.com/Z3Prover/z3/releases/download/z3-5.3.0/z3_solver-5.3.0.0-py3-none-manylinux_2_27_x86_64.whl", "pal-csharp's Z3 5.3.0 for linux-x64 has no SHA-256 yet"],
  ["https://github.com/Z3Prover/z3/releases/download/z3-5.3.0/z3-5.3.0-arm64-glibc-2.38.zip", "pal-csharp's Z3 5.3.0 for linux-arm64 has no SHA-256 yet"],
  ["https://github.com/Z3Prover/z3/releases/download/z3-5.3.0/z3-5.3.0-x64-osx-13.3.zip", "pal-csharp's Z3 5.3.0 for darwin-x64 has no SHA-256 yet"],
  ["https://github.com/Z3Prover/z3/releases/download/z3-5.3.0/z3-5.3.0-arm64-osx-13.3.zip", "pal-csharp's Z3 5.3.0 for darwin-arm64 has no SHA-256 yet"],
  ["https://dot.net/v1/dotnet-install.sh", "the .NET install script runs as fetched, with no SHA-256 checked"],
]);

const commit = /^[0-9a-f]{40}$/;
const sha256 = /^[0-9a-f]{64}$/;
const sha512 = /^[0-9a-f]{128}$/;
/** An exact version leads the text, and nothing in it is a range or a moving name. */
const exactVersion = (text: string) => /^v?\d+(\.\d+)+\b/.test(text) && !/[\^~<>=*|]|\bx\b|\blatest\b|\blts\b|\bstable\b|\bnightly\b/i.test(text);
const urlsIn = (text: string) => (text.match(/https?:\/\/[^\s"'`)(${}]+/g) ?? []).map(url => url.replace(/[;,.]+$/, ""));

interface Found { where: string; url: string }

/**
 * What is wrong with `tables`, one line each: a commit, SHA-256 or SHA-512 field of the wrong form; a tool's version that
 * is neither a full commit nor exact; a URL that isn't https from an allowed host, or that no pin covers and no entry of
 * `exceptions` names; and an entry of `exceptions` no unpinned URL needs. A URL is pinned where it sits beside a
 * SHA-256 (or checksums), beside a full commit, as a tool's source with a full commit or exact version, with a full
 * commit in its path, or as the same URL as one of those; `byCommit` names the rest, each with its commit.
 */
function problems(tables: Record<string, Record<string, unknown>>, exceptions: ReadonlyMap<string, string>, byCommit: ReadonlyMap<string, string>): string[] {
  const found: string[] = [];
  const pinned = new Set<string>();
  const urls: Found[] = [];
  const toolVersion = (object: Record<string, unknown>) => typeof object.version === "string" && (commit.test(object.version) || exactVersion(object.version));
  const walk = (value: unknown, where: string, key: string, parent: Record<string, unknown> | undefined, digest: "sha256" | "sha512" | undefined) => {
    if (typeof value === "function") {
      // A function that takes no arguments, such as an install command's maker, is read by what it gives.
      if (value.length === 0) walk((value as () => unknown)(), `${where}()`, key, parent, digest);
      return;
    }
    if (typeof value === "string") {
      if (digest === "sha256" && !sha256.test(value)) found.push(`${where} is no SHA-256: ${value}`);
      if (digest === "sha512" && !sha512.test(value)) found.push(`${where} is no SHA-512: ${value}`);
      if (/^(commit|head|merged)$/.test(key) && !commit.test(value)) found.push(`${where} is no full commit: ${value}`);
      for (const url of urlsIn(value)) {
        urls.push({ where, url });
        const beside = parent !== undefined && (
          (typeof parent.sha256 === "string" && sha256.test(parent.sha256)) || (typeof parent.checksums === "object" && parent.checksums !== null) ||
          (typeof parent.commit === "string" && commit.test(parent.commit)) || (typeof parent.tool === "string" && key === "source" && toolVersion(parent)));
        if (beside || /\/[0-9a-f]{40}\//.test(url)) pinned.add(url);
      }
      return;
    }
    if (Array.isArray(value)) value.forEach((item, index) => walk(item, `${where}[${index}]`, key, parent, digest));
    else if (typeof value === "object" && value !== null) {
      const object = value as Record<string, unknown>;
      if (typeof object.tool === "string" && !toolVersion(object)) found.push(`${where}.version is neither a full commit nor an exact version: ${String(object.version)}`);
      for (const [name, field] of Object.entries(object)) {
        walk(field, `${where}.${name}`, name, object, /sha512/i.test(name) ? "sha512" : /sha256|checksums/i.test(name) ? "sha256" : digest);
      }
    }
  };
  for (const [file, exports] of Object.entries(tables)) for (const [name, value] of Object.entries(exports)) walk(value, `${file} ${name}`, name, undefined, undefined);
  for (const [url, pin] of byCommit) {
    if (!commit.test(pin)) found.push(`${url} is pinned by ${pin}, which is no full commit`);
    pinned.add(url);
  }
  const needed = new Set<string>();
  for (const { where, url } of urls) {
    const parsed = URL.parse(url);
    if (parsed?.protocol !== "https:") found.push(`${where} names ${url}, which isn't https`);
    else if (!allowedHosts.has(parsed.hostname)) found.push(`${where} names ${url}, whose host ${parsed.hostname} isn't one pdd-kit downloads pins from`);
    if (pinned.has(url)) continue;
    if (exceptions.has(url)) needed.add(url);
    else found.push(`${where} names ${url}, which no SHA-256 or commit pins`);
  }
  for (const [url, why] of exceptions) if (!needed.has(url)) found.push(`the unpinned list names ${url} (${why}), which is pinned now or gone: delete its entry`);
  return found;
}

describe("the pin tables of the proof tools", () => {
  test("pin every download by a full commit, a SHA-256 beside an https URL from an allowed host, or an exact version, but the listed unpinned URLs", () => {
    assert.deepEqual(problems(tables, unpinned, pinnedByCommit), []);
  });

  test("refuse a short digest, a short commit, a version range, http, an unknown host and an unpinned URL", () => {
    const bad = {
      "bad.ts": {
        archive: { url: "https://github.com/a/b/releases/download/v1/b.tar.gz", sha256: "0".repeat(63) },
        tool: { tool: "b", version: "^1.2.0", source: "https://opam.ocaml.org" },
        source: { url: "https://github.com/a/b.git", commit: "0123456" },
        plain: { url: "http://github.com/a/b/c.zip", sha256: "0".repeat(64) },
        elsewhere: { url: "https://example.org/c.zip", sha256: "0".repeat(64) },
        loose: "https://github.com/a/b/releases/download/v1/loose.zip",
      },
    };
    assert.deepEqual(problems(bad, new Map(), new Map()), [
      "bad.ts archive.sha256 is no SHA-256: " + "0".repeat(63),
      "bad.ts tool.version is neither a full commit nor an exact version: ^1.2.0",
      "bad.ts source.commit is no full commit: 0123456",
      "bad.ts archive.url names https://github.com/a/b/releases/download/v1/b.tar.gz, which no SHA-256 or commit pins",
      "bad.ts tool.source names https://opam.ocaml.org, which no SHA-256 or commit pins",
      "bad.ts source.url names https://github.com/a/b.git, which no SHA-256 or commit pins",
      "bad.ts plain.url names http://github.com/a/b/c.zip, which isn't https",
      "bad.ts elsewhere.url names https://example.org/c.zip, whose host example.org isn't one pdd-kit downloads pins from",
      "bad.ts loose names https://github.com/a/b/releases/download/v1/loose.zip, which no SHA-256 or commit pins",
    ]);
  });

  test("let a listed URL stand unpinned only while it is unpinned, and a command's URL only when a pin names the same URL", () => {
    const pinnedUrl = "https://github.com/a/b/releases/download/v1/b.tar.gz";
    const table = {
      "t.ts": {
        archive: { url: pinnedUrl, sha256: "0".repeat(64) },
        install: { argv: ["sh", "-c", `curl -fsSL ${pinnedUrl} -o b.tar.gz; curl -fsSL https://dot.net/v1/x.sh | sh`] },
      },
    };
    assert.deepEqual(problems(table, new Map([["https://dot.net/v1/x.sh", "a script run as fetched"]]), new Map()), []);
    assert.deepEqual(problems(table, new Map([["https://dot.net/v1/x.sh", "a script run as fetched"], [pinnedUrl, "once unpinned"]]), new Map()), [
      `the unpinned list names ${pinnedUrl} (once unpinned), which is pinned now or gone: delete its entry`,
    ]);
  });
});
