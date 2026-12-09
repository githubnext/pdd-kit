import assert from "node:assert/strict";
import { test } from "node:test";

import { runnerParts, unitGroups } from "../.github/scripts/unit-shards.ts";

const files: Record<string, string> = {
  "packages/core/src/folder-rules.ts": `export const inside = 1;\n`,
  "packages/core/src/folder-rules.test.ts": `import { inside } from "./folder-rules.ts";\n`,
  "packages/core/src/path-rules.ts": `import { inside } from "./folder-rules.ts";\nexport const path = inside;\n`,
  "packages/core/src/path-rules.test.ts": `import { path } from "./path-rules.ts";\n`,
  "packages/core/src/slug-rules.ts": `export const slug = 1;\n`,
  "packages/core/src/slug-rules.test.ts": `import { slug } from "./slug-rules.ts";\n`,
  "packages/core/src/plain.ts": `export const plain = 1;\n`,
};
const repository = { files: Object.keys(files), read: (path: string) => files[path] ?? "" };
const units = Object.keys(files).filter(path => path !== "packages/core/src/plain.ts");

test("a unit and every unit it imports, directly or through others, share a group, and a unit no other imports stands alone", () => {
  const groups = unitGroups(repository, units).map(group => [...group].sort()).sort((left, right) => left[0]!.localeCompare(right[0]!));
  assert.deepEqual(groups, [
    ["packages/core/src/folder-rules.test.ts", "packages/core/src/folder-rules.ts", "packages/core/src/path-rules.test.ts", "packages/core/src/path-rules.ts"],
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
