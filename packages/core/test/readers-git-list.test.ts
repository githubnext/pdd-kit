import "./support/setup.ts";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { readNulList } from "../src/readers/git-list.ts";

test("readers: a -z listing reads as git's entries in order, every character of a path kept", () => {
  assert.deepEqual(readNulList(""), { records: [], unread: [] });
  assert.deepEqual(readNulList("a.c\0dir/b c.c\0new\nline.c\0😀.c\0"), { records: ["a.c", "dir/b c.c", "new\nline.c", "😀.c"], unread: [] });
});

test("readers: a -z listing cut short, or with an empty entry, is unread, never read as a path or as nothing", () => {
  assert.deepEqual(readNulList("a.c\0b.c"), { records: ["a.c"], unread: ['"b.c" ends the listing without a NUL, so it may be cut short'] });
  assert.deepEqual(readNulList("a.c\0\0b.c\0"), { records: ["a.c", "b.c"], unread: ["entry 2 is empty, which git never lists"] });
  assert.deepEqual(readNulList("\0"), { records: [], unread: ["entry 1 is empty, which git never lists"] });
});

test("readers: what git ls-files -z prints for a repository reads whole, a name with a space, a newline and a non-ASCII character included", async t => {
  const dir = await mkdtemp(join(tmpdir(), "pdd-kit-git-list-"));
  t.after(() => rm(dir, { recursive: true, force: true }));
  const env = { ...process.env, LC_ALL: "C", GIT_CONFIG_NOSYSTEM: "1", GIT_CONFIG_GLOBAL: join(dir, "no-config") };
  const git = (...args: string[]) => spawnSync("git", args, { cwd: dir, encoding: "utf8", env });
  if (git("init", "-q").status !== 0) return t.skip("git can't make a repository here");
  const names = ["a.c", "b c.c", "é.c", ...(process.platform === "win32" ? [] : ["new\nline.c"])];
  for (const name of names) await writeFile(join(dir, name), "int x;\n");
  assert.equal(git("add", "--", ...names).status, 0);
  const listed = git("ls-files", "-z", "--", "*.c");
  assert.equal(listed.status, 0, listed.stderr);
  assert.deepEqual(readNulList(listed.stdout), { records: [...names].sort(), unread: [] });
});
