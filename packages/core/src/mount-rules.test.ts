import { test } from "node:test";
import assert from "node:assert/strict";

import {
  isWindowsDrive,
  spotDrive9p,
  spotDriversNotDrive,
  spotDriveWithMetadata,
  spotDrvfsType,
  spotExt4NotDrive,
  spotLongerOptionNotDrive,
  spotOptionAtEnd,
  spotOptionPrefixNotDrive,
  spotTmpfsNotDrive,
} from "./mount-rules.ts";

// The spot functions sit in mount-rules.ts, beside optionAt, which isWindowsDrive's contract names: lsc writes an
// imported function's contract into this module without that helper. Each refuted spot below claims a wrong answer from
// a spot function's proven contract, and must not prove.

// pdd_refute: mnt_tmpfs_is_a_drive
//@ skip
//@ ensures \result === true
export function refuteMntTmpfsIsADrive(): boolean {
  return spotTmpfsNotDrive();
}

// pdd_refute: every_9p_mount_is_a_drive
//@ skip
//@ ensures \result === true
export function refuteEvery9pMountIsADrive(): boolean {
  return spotDriversNotDrive();
}

// pdd_refute: option_prefix_matches
//@ skip
//@ ensures \result === true
export function refuteOptionPrefixMatches(): boolean {
  return spotLongerOptionNotDrive();
}

// pdd_refute: option_suffix_matches
//@ skip
//@ ensures \result === true
export function refuteOptionSuffixMatches(): boolean {
  return spotOptionPrefixNotDrive();
}

// pdd_refute: metadata_hides_the_drive
//@ skip
//@ ensures \result === false
export function refuteMetadataHidesTheDrive(): boolean {
  return spotDriveWithMetadata();
}

// pdd_refute: drvfs_type_is_not_a_drive
//@ skip
//@ ensures \result === false
export function refuteDrvfsTypeIsNotADrive(): boolean {
  return spotDrvfsType();
}

test("spotDrive9p", () => assert.equal(spotDrive9p(), true));
test("spotDriveWithMetadata", () => assert.equal(spotDriveWithMetadata(), true));
test("spotOptionAtEnd", () => assert.equal(spotOptionAtEnd(), true));
test("spotDrvfsType", () => assert.equal(spotDrvfsType(), true));
test("spotDriversNotDrive", () => assert.equal(spotDriversNotDrive(), false));
test("spotLongerOptionNotDrive", () => assert.equal(spotLongerOptionNotDrive(), false));
test("spotOptionPrefixNotDrive", () => assert.equal(spotOptionPrefixNotDrive(), false));
test("spotTmpfsNotDrive", () => assert.equal(spotTmpfsNotDrive(), false));
test("spotExt4NotDrive", () => assert.equal(spotExt4NotDrive(), false));

test("aname=drvfs counts only as a whole option, after , or ; or at either end, and only on 9P", () => {
  assert.equal(isWindowsDrive("9p", "aname=drvfs"), true);
  assert.equal(isWindowsDrive("9p", "aname=drvfs,rw"), true);
  assert.equal(isWindowsDrive("9p", "rw,aname=drvfsx"), false);
  assert.equal(isWindowsDrive("tmpfs", "aname=drvfs"), false);
  assert.equal(isWindowsDrive("9p", ""), false);
  assert.equal(isWindowsDrive("drvfs", ""), true);
});
