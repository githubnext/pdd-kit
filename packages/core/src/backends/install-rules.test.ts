import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotEveryFloor,
  spotMissingFieldIsZero,
  spotNewerAndOlder,
  spotNoFloors,
  spotNoGlibcFound,
  spotNotOneFolder,
  spotNumbersNotText,
  spotOneFolder,
  spotOwnRemedy,
  spotRemedyElsewhere,
  spotRemedyOnWindows,
  spotUnreadableFieldFails,
} from "./install-rules.ts";

// The spot functions sit in install-rules.ts, beside the pure functions their contracts name. Each runs here, and each
// refuted spot below claims a wrong answer from a spot function's proved contract, and must not prove.

test("spotEveryFloor", () => assert.deepEqual(spotEveryFloor(), [true, false, false]));
test("spotMissingFieldIsZero", () => assert.deepEqual(spotMissingFieldIsZero(), [true, true, false, true, false]));
test("spotNewerAndOlder", () => assert.deepEqual(spotNewerAndOlder(), [true, false, true]));
test("spotNoFloors", () => assert.deepEqual(spotNoFloors(), true));
test("spotNoGlibcFound", () => assert.deepEqual(spotNoGlibcFound(), false));
test("spotNotOneFolder", () => assert.deepEqual(spotNotOneFolder(), [false, false, false, false, false]));
test("spotNumbersNotText", () => assert.deepEqual(spotNumbersNotText(), [false, true, true]));
test("spotOneFolder", () => assert.deepEqual(spotOneFolder(), [true, true, true, true, true]));
test("spotOwnRemedy", () => assert.deepEqual(spotOwnRemedy(), "Its install downloads from registry.npmjs.org: when a network or sandbox blocks them, allow them; otherwise run this again online. Then run this again."));
test("spotRemedyElsewhere", () => assert.deepEqual(spotRemedyElsewhere(), "Its install downloads from github.com, apt.llvm.org: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup. Then run this again."));
test("spotRemedyOnWindows", () => assert.deepEqual(spotRemedyOnWindows(), "This is Windows, and its install ran here as it is: when what it said is pal 124d56f8 itself not installing on Windows, check this unit on Linux, such as in WSL. Its install downloads from github.com: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup. Then run this again."));
test("spotUnreadableFieldFails", () => assert.deepEqual(spotUnreadableFieldFails(), [false, false, false, true]));

// pdd_refute: empty_name_one_folder
//@ skip
//@ ensures \result[0] === true
export function refuteEmptyNameOneFolder(): boolean[] {
  return spotNotOneFolder();
}

// pdd_refute: dot_one_folder
//@ skip
//@ ensures \result[1] === true
export function refuteDotOneFolder(): boolean[] {
  return spotNotOneFolder();
}

// pdd_refute: dot_dot_one_folder
//@ skip
//@ ensures \result[2] === true
export function refuteDotDotOneFolder(): boolean[] {
  return spotNotOneFolder();
}

// pdd_refute: slash_one_folder
//@ skip
//@ ensures \result[3] === true
export function refuteSlashOneFolder(): boolean[] {
  return spotNotOneFolder();
}

// pdd_refute: older_glibc_installs
//@ skip
//@ ensures \result[1] === true
export function refuteOlderGlibcInstalls(): boolean[] {
  return spotNewerAndOlder();
}

// pdd_refute: fields_compared_as_text
//@ skip
//@ ensures \result[0] === true
export function refuteFieldsComparedAsText(): boolean[] {
  return spotNumbersNotText();
}

// pdd_refute: missing_field_not_zero
//@ skip
//@ ensures \result[1] === false
export function refuteMissingFieldNotZero(): boolean[] {
  return spotMissingFieldIsZero();
}

// pdd_refute: unreadable_field_passes
//@ skip
//@ ensures \result[0] === true
export function refuteUnreadableFieldPasses(): boolean[] {
  return spotUnreadableFieldFails();
}

// pdd_refute: no_glibc_found_installs
//@ skip
//@ ensures \result === true
export function refuteNoGlibcFoundInstalls(): boolean {
  return spotNoGlibcFound();
}

// pdd_refute: one_floor_enough
//@ skip
//@ ensures \result[1] === true
export function refuteOneFloorEnough(): boolean[] {
  return spotEveryFloor();
}

// pdd_refute: own_remedy_ignored
//@ skip
//@ ensures \result === "Its install downloads from registry.npmjs.org: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup. Then run this again."
export function refuteOwnRemedyIgnored(): string {
  return spotOwnRemedy();
}

// pdd_refute: windows_remedy_without_linux
//@ skip
//@ ensures \result === "Its install downloads from github.com: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup. Then run this again."
export function refuteWindowsRemedyWithoutLinux(): string {
  return spotRemedyOnWindows();
}
