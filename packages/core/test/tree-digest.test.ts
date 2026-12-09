import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { sha256Tree } from "../scripts/sha256-tree.mjs";
import { entryLine, isWritable, treeText, type TreeEntry } from "../src/tree-digest-rules.ts";

const sums = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const zeros = "0".repeat(64);

/** treeText's contract restated in JavaScript and checked on JavaScript strings, where the proof's are Unicode characters. */
function meetsContract(entries: TreeEntry[]): void {
  const result = treeText(entries);
  assert.equal(result.ok, entries.every(isWritable), JSON.stringify(entries));
  assert.equal(result.text, result.ok ? entries.map(entryLine).join("") : "", JSON.stringify(entries));
}

test("the tree text meets its contract in Node on paths and digests with astral characters, lone surrogates and line breaks", () => {
  const paths = ["./a", "./😀", "./\uD800", "./\uDFFF", "./\uDFFF\uD800", "./a\nb", "\n", "./é", "./e\u0301", ""];
  const digests = [sums, zeros, "", sums.toUpperCase(), sums.slice(1), `${sums.slice(0, 63)}😀`, `${sums.slice(0, 62)}😀`, `${sums.slice(0, 63)}\uD800`];
  for (const path of paths)
    for (const digest of digests)
      for (const isFile of [true, false]) {
        meetsContract([{ path, isFile, digest }]);
        meetsContract([{ path: "./z", isFile: true, digest: sums }, { path, isFile, digest }]);
      }
});

test("a lone surrogate's line differs from the character it would pair into, but the walk never hands one to the rule", () => {
  const lone = treeText([{ path: "./\uD83D", isFile: false, digest: "" }]);
  const paired = treeText([{ path: "./😀", isFile: false, digest: "" }]);
  assert.ok(lone.ok && paired.ok);
  assert.notEqual(lone.text, paired.text);
});

const posixNames = process.platform === "linux";

test("the folder digest is the one find, sort and sha256sum give on Linux", { skip: !posixNames }, async () => {
  const root = mkdtempSync(join(tmpdir(), "pdd-tree-"));
  try {
    mkdirSync(join(root, "lib", "nested"), { recursive: true });
    writeFileSync(join(root, "lib", "a.h"), "a\n");
    writeFileSync(join(root, "lib", "nested", "b.krml"), "b");
    writeFileSync(join(root, "Z top"), "");
    const expected = execFileSync("sh", ["-c", "find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1"], { cwd: root, encoding: "utf8" }).trim();
    assert.equal(await sha256Tree(root), expected);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("the folder digest refuses a name with a line break, which would read as two entries", { skip: !posixNames }, async () => {
  const root = mkdtempSync(join(tmpdir(), "pdd-tree-"));
  try {
    const folder = join(root, `a\n${sums}  .`);
    mkdirSync(folder);
    writeFileSync(join(folder, "b"), "x");
    await assert.rejects(sha256Tree(root), /line break/);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("the folder digest refuses a name that isn't UTF-8, which would read as U+FFFD", { skip: !posixNames }, async () => {
  const root = mkdtempSync(join(tmpdir(), "pdd-tree-"));
  try {
    writeFileSync(Buffer.concat([Buffer.from(`${root}/`), Buffer.from([0xff])]), "AAA");
    writeFileSync(join(root, "\uFFFD"), "BBB");
    await assert.rejects(sha256Tree(root), /isn't UTF-8/);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
