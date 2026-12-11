import { test } from "node:test";
import assert from "node:assert/strict";

import { childKeeps, pathIndex, spotProgramDropsPathAndFunction, spotProgramKeepsHome, spotShellStateFunction, spotShellStateNames, spotShellStateNoName, spotShellStateOlderFunction, spotShellStateOthers } from "./program-environment-rules.ts";

test("spotShellStateFunction", () => assert.equal(spotShellStateFunction(), true));
test("spotShellStateOlderFunction", () => assert.equal(spotShellStateOlderFunction(), true));
test("spotShellStateNames", () => assert.equal(spotShellStateNames(), true));
test("spotShellStateNoName", () => assert.equal(spotShellStateNoName(), false));
test("spotShellStateOthers", () => assert.equal(spotShellStateOthers(), false));
test("spotProgramKeepsHome", () => assert.equal(spotProgramKeepsHome(), true));
test("spotProgramDropsPathAndFunction", () => assert.equal(spotProgramDropsPathAndFunction(), false));

// pdd_refute: exported_function_kept
//@ skip
//@ ensures \result === false
export function refuteShellStateFunction(): boolean {
  return spotShellStateFunction();
}

// pdd_refute: older_exported_function_kept
//@ skip
//@ ensures \result === false
export function refuteShellStateOlderFunction(): boolean {
  return spotShellStateOlderFunction();
}

// pdd_refute: nameless_function_dropped
//@ skip
//@ ensures \result === true
export function refuteShellStateNoName(): boolean {
  return spotShellStateNoName();
}

// pdd_refute: path_kept_as_it_was
//@ skip
//@ ensures \result === true
export function refuteProgramDropsPathAndFunction(): boolean {
  return spotProgramDropsPathAndFunction();
}

// pdd_spot: of PATH's spellings, the first in sort order is the one, wherever it is.
//@ ensures \result === 1
export function spotPathFirstInSortOrder(): number {
  return pathIndex(["Path", "PATH", "path"], ["PATH", "PATH", "PATH"]);
}
test("spotPathFirstInSortOrder", () => assert.equal(spotPathFirstInSortOrder(), 1));

// pdd_refute: first_listed_spelling_taken
//@ skip
//@ ensures \result === 0
export function refutePathFirstInSortOrder(): number {
  return pathIndex(["Path", "PATH", "path"], ["PATH", "PATH", "PATH"]);
}

// pdd_spot: an environment that spells no PATH gives none.
//@ ensures \result === -1
export function spotPathNone(): number {
  return pathIndex(["HOME", "Paths"], ["HOME", "PATHS"]);
}
test("spotPathNone", () => assert.equal(spotPathNone(), -1));

// pdd_refute: other_name_read_as_path
//@ skip
//@ ensures \result === 1
export function refutePathNone(): number {
  return pathIndex(["HOME", "Paths"], ["HOME", "PATHS"]);
}

// pdd_spot: an environment's one PATH is the one.
//@ ensures \result === 1
export function spotPathOnly(): number {
  return pathIndex(["HOME", "PATH"], ["HOME", "PATH"]);
}
test("spotPathOnly", () => assert.equal(spotPathOnly(), 1));

// pdd_spot: a child on Windows keeps HOME as it is.
//@ ensures \result === true
export function spotChildKeepsHome(): boolean {
  return childKeeps("HOME");
}
test("spotChildKeepsHome", () => assert.equal(spotChildKeepsHome(), true));

// pdd_spot: a child on Windows gets NoDefaultCurrentDirectoryInExePath and PATH anew, never as they were.
//@ ensures \result === false
export function spotChildDropsOwn(): boolean {
  return childKeeps("NODEFAULTCURRENTDIRECTORYINEXEPATH") || childKeeps("PATH");
}
test("spotChildDropsOwn", () => assert.equal(spotChildDropsOwn(), false));

// pdd_refute: inherited_no_default_kept
//@ skip
//@ ensures \result === true
export function refuteChildDropsOwn(): boolean {
  return childKeeps("NODEFAULTCURRENTDIRECTORYINEXEPATH");
}
