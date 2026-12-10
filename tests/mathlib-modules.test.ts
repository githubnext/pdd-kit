import assert from "node:assert/strict";
import { test } from "node:test";

import { cacheModules, unitLeanFiles } from "../.github/scripts/mathlib-modules.ts";

const files: Record<string, string> = {
  "packages/core/src/path-rules.types.lean": "import LemmaScript\n",
  "packages/core/src/path-rules.def.lean": "import «path-rules.types»\nimport Mathlib.Tactic.IntervalCases\n",
  "packages/core/src/path-rules.proof.lean": "import «path-rules.def»\n-- import Mathlib.Tactic\n",
  "packages/core/src/notes.lean": "import Mathlib.Order.Basic\n",
  ".github/pdd-kit/PddKitAudit.lean": "import Lean\n",
  ".pdd-kit/vendor/LemmaScript/LemmaScript.lean": "import Velvet\nimport Mathlib.Tactic.NormNum\nimport LemmaScript.Range\n",
  ".pdd-kit/vendor/LemmaScript/LemmaScript/Range.lean": "import Std\nimport Batteries.Data.List\n",
  ".pdd-kit/vendor/velvet/Velvet.lean": "import Velvet.Core\n",
  ".pdd-kit/vendor/velvet/Velvet/Core.lean": "import Mathlib.Tactic.NormNum\nimport Plausible\n",
  ".pdd-kit/vendor/velvet/CaseStudies/Big.lean": "import Mathlib.Tactic\n",
};
const read = (path: string) => files[path]!;
const pool = Object.keys(files);

test("the units' Lean files are each committed unit's types, def, spec and proof files", () => {
  assert.deepEqual(unitLeanFiles(pool), ["packages/core/src/path-rules.types.lean", "packages/core/src/path-rules.def.lean", "packages/core/src/path-rules.proof.lean"]);
});

test("the fetch takes each cached package's module the units import, directly or through LemmaScript and Velvet, never one only an unimported file names", () => {
  assert.deepEqual(cacheModules(pool, read, [...unitLeanFiles(pool), ".github/pdd-kit/PddKitAudit.lean"]), ["Batteries.Data.List", "Mathlib.Tactic.IntervalCases", "Mathlib.Tactic.NormNum", "Plausible"]);
});

test("an import that leads to no file, or a header that can't be read, fetches every file of Mathlib's cache", () => {
  assert.match(cacheModules(pool, path => (path.endsWith("path-rules.def.lean") ? "import «path-rules.types»\nimport Missing.Module\n" : read(path)), unitLeanFiles(pool)) as string, /imports Missing\.Module, which no file here holds/);
  assert.match(cacheModules(pool, path => (path.endsWith("Core.lean") ? "import\tPlausible\n" : read(path)), unitLeanFiles(pool)) as string, /Velvet\/Core\.lean's header can't be read/);
});
