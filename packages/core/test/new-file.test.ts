import { temporary } from "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { readdir, readFile, symlink } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { writeNewFile } from "../src/backends/new-file.ts";
import { needsLinks } from "./support/links.ts";

test("writeNewFile never writes through a dangling link that holds its name, as Windows' exclusive open would, and leaves only the files it was asked for", { skip: needsLinks }, async () => {
  const folder = temporary("pdd-kit-new-file-");
  const outside = join(temporary("pdd-kit-new-file-outside-"), "planted.ts");
  await symlink(outside, join(folder, "copy.ts"), "file");
  await assert.rejects(writeNewFile(join(folder, "copy.ts"), "copy\n"), { message: "something already has its name" });
  assert.equal(existsSync(outside), false, "nothing is made where the link leads");
  await writeNewFile(join(folder, "new.ts"), "new\n");
  assert.equal(await readFile(join(folder, "new.ts"), "utf8"), "new\n");
  assert.deepEqual((await readdir(folder)).sort(), ["copy.ts", "new.ts"], "the folder it writes in first is gone, and the link stays");
});
