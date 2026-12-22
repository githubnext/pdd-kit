import { test } from "node:test";
import assert from "node:assert/strict";

import {
  holds,
  isWindowsDrive,
  mountOf,
  onWindowsDrive,
  spotBesideBoundFolder,
  spotBoundFolderOnDrive,
  spotDriveItself,
  spotDriversNotDrive,
  spotDriveWithMetadata,
  spotDrvfsType,
  spotHomeNotOnDrive,
  spotHomeOnRoot,
  spotLongerOptionNotDrive,
  spotMntTmpfsNotDrive,
  spotNoMounts,
  spotOvermountHidesDrive,
  spotProjectOnDrive,
  spotRootItself,
  spotRunOnTmpfs,
  spotTmpfooOnRoot,
} from "./mount-rules.ts";

// The spot functions sit in mount-rules.ts, beside the helpers their callees' contracts name (holds, optionAt): lsc writes
// an imported function's contract into this module without those helpers. Each refuted spot below claims a wrong answer
// from a spot function's proven contract, and must not prove.

// pdd_refute: tmpfoo_under_tmp
//@ skip
//@ ensures \result === 1
export function refuteTmpfooUnderTmp(): number {
  return spotTmpfooOnRoot();
}

// pdd_refute: shortest_mount_point_wins
//@ skip
//@ ensures \result === 0
export function refuteShortestMountPointWins(): number {
  return spotRunOnTmpfs();
}

// pdd_refute: mnt_prefix_is_a_drive
//@ skip
//@ ensures \result === true
export function refuteMntPrefixIsADrive(): boolean {
  return spotMntTmpfsNotDrive();
}

// pdd_refute: only_mnt_is_a_drive
//@ skip
//@ ensures \result === false
export function refuteOnlyMntIsADrive(): boolean {
  return spotBoundFolderOnDrive();
}

// pdd_refute: first_mount_at_a_folder_wins
//@ skip
//@ ensures \result === true
export function refuteFirstMountAtAFolderWins(): boolean {
  return spotOvermountHidesDrive();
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

test("spotHomeOnRoot", () => assert.equal(spotHomeOnRoot(), 0));
test("spotRunOnTmpfs", () => assert.equal(spotRunOnTmpfs(), 1));
test("spotTmpfooOnRoot", () => assert.equal(spotTmpfooOnRoot(), 0));
test("spotRootItself", () => assert.equal(spotRootItself(), 0));
test("spotNoMounts", () => assert.equal(spotNoMounts(), -1));
test("spotProjectOnDrive", () => assert.equal(spotProjectOnDrive(), true));
test("spotDriveItself", () => assert.equal(spotDriveItself(), true));
test("spotHomeNotOnDrive", () => assert.equal(spotHomeNotOnDrive(), false));
test("spotOvermountHidesDrive", () => assert.equal(spotOvermountHidesDrive(), false));
test("spotBoundFolderOnDrive", () => assert.equal(spotBoundFolderOnDrive(), true));
test("spotBesideBoundFolder", () => assert.equal(spotBesideBoundFolder(), false));
test("spotMntTmpfsNotDrive", () => assert.equal(spotMntTmpfsNotDrive(), false));
test("spotDriversNotDrive", () => assert.equal(spotDriversNotDrive(), false));
test("spotDrvfsType", () => assert.equal(spotDrvfsType(), true));
test("spotDriveWithMetadata", () => assert.equal(spotDriveWithMetadata(), true));
test("spotLongerOptionNotDrive", () => assert.equal(spotLongerOptionNotDrive(), false));

test("a mount point holds whole folders, and only an absolute one holds anything", () => {
  assert.equal(holds("/tmp", "/tmp"), true);
  assert.equal(holds("/tmp", "/tmp/x"), true);
  assert.equal(holds("/tmp", "/tmpfoo"), false);
  assert.equal(holds("/tmp", "/tm"), false);
  assert.equal(holds("/", "/anything/at/all"), true);
  assert.equal(holds("/mnt/my drive", "/mnt/my drive/trial"), true);
  assert.equal(holds("tmp", "tmp/x"), false);
  assert.equal(holds("", "/x"), false);
});

test("aname=drvfs counts only as a whole option, after , or ; or at either end", () => {
  assert.equal(isWindowsDrive("9p", "aname=drvfs"), true);
  assert.equal(isWindowsDrive("9p", "rw;aname=drvfs"), true);
  assert.equal(isWindowsDrive("9p", "rw,xaname=drvfs;path=C:\\"), false);
  assert.equal(isWindowsDrive("9p", "rw,aname=drvfsx"), false);
  assert.equal(isWindowsDrive("tmpfs", "aname=drvfs"), false);
  assert.equal(isWindowsDrive("9p", ""), false);
});

test("of the mounts that hold a path, the longest mount point and then the last listed wins", () => {
  const mounts = [
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/a", fsType: "9p", superOptions: "aname=drvfs" },
    { mountPoint: "/a/b", fsType: "tmpfs", superOptions: "rw" },
    { mountPoint: "/a", fsType: "ext4", superOptions: "rw" },
  ];
  assert.equal(mountOf(mounts, "/a/b/c"), 2);
  assert.equal(mountOf(mounts, "/a/c"), 3);
  assert.equal(mountOf(mounts, "/b"), 0);
  assert.equal(onWindowsDrive(mounts, "/a/c"), false);
  assert.equal(onWindowsDrive(mounts.slice(0, 2), "/a/c"), true);
  assert.equal(mountOf([{ mountPoint: "/x", fsType: "ext4", superOptions: "" }], "/y"), -1);
  assert.equal(onWindowsDrive([], "/y"), false);
});
