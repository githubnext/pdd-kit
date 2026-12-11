import assert from "node:assert/strict";
import { test } from "node:test";

import {
  spotAnyIsPlatform,
  spotAnyRefusesLinks,
  spotAsciiNameFlags,
  spotBackslashNameRefused,
  spotBarePlatformRefused,
  spotByte128NotAscii,
  spotBytewiseOrder,
  spotClimbingTargetRelative,
  spotDarwinKeepsLinks,
  spotDelIsAscii,
  spotDotsNameKept,
  spotDriveTargetNotRelative,
  spotExecutableFileMode,
  spotFileBeforeLink,
  spotFolderAttributes,
  spotFolderMode,
  spotLinkAbsoluteRefused,
  spotLinkBackslashRefused,
  spotLinkDotParts,
  spotLinkDotsName,
  spotLinkAttributes,
  spotLinkDriveRefused,
  spotLinkEmptyRefused,
  spotLinkInside,
  spotLinkKind,
  spotLinkLeavesAndReturns,
  spotLinkLeavesRoot,
  spotLinkMode,
  spotLinkToRoot,
  spotLinkUpAndIn,
  spotLinuxKeepsLinks,
  spotNoZip64Below,
  spotNoZip64EndBelow,
  spotOtherKindRefused,
  spotPlainFileMode,
  spotPlainVersion,
  spotPrefixFirst,
  spotRecordBigFile,
  spotRecordBigOffset,
  spotRecordSmall,
  spotSameNameNotBefore,
  spotStoredWhenNotSmaller,
  spotUtf8NameFlags,
  spotUtf8Order,
  spotWindowsRefusesLinks,
  spotZip64AtThreshold,
  spotZip64EndAtEntries,
  spotZip64Version,
  spotZstdVersion,
  type DirectoryRecord,
} from "./pack-zip-rules.ts";

// Each refuted spot below claims a wrong answer from a spot function's proved contract, and must not prove.

// pdd_refute: any_is_platform
//@ skip
//@ ensures \result === false
export function refuteAnyIsPlatform(): boolean {
  return spotAnyIsPlatform();
}

// pdd_refute: bare_platform_refused
//@ skip
//@ ensures \result === true
export function refuteBarePlatformRefused(): boolean {
  return spotBarePlatformRefused();
}

// pdd_refute: linux_keeps_links
//@ skip
//@ ensures \result === false
export function refuteLinuxKeepsLinks(): boolean {
  return spotLinuxKeepsLinks();
}

// pdd_refute: darwin_keeps_links
//@ skip
//@ ensures \result === false
export function refuteDarwinKeepsLinks(): boolean {
  return spotDarwinKeepsLinks();
}

// pdd_refute: windows_refuses_links
//@ skip
//@ ensures \result === true
export function refuteWindowsRefusesLinks(): boolean {
  return spotWindowsRefusesLinks();
}

// pdd_refute: any_refuses_links
//@ skip
//@ ensures \result === true
export function refuteAnyRefusesLinks(): boolean {
  return spotAnyRefusesLinks();
}

// pdd_refute: other_kind_refused
//@ skip
//@ ensures \result === "file"
export function refuteOtherKindRefused(): string {
  return spotOtherKindRefused();
}

// pdd_refute: link_kind
//@ skip
//@ ensures \result === "file"
export function refuteLinkKind(): string {
  return spotLinkKind();
}

// pdd_refute: backslash_name_refused
//@ skip
//@ ensures \result === true
export function refuteBackslashNameRefused(): boolean {
  return spotBackslashNameRefused();
}

// pdd_refute: dots_name_kept
//@ skip
//@ ensures \result === false
export function refuteDotsNameKept(): boolean {
  return spotDotsNameKept();
}

// pdd_refute: folder_mode
//@ skip
//@ ensures \result === 16893
export function refuteFolderMode(): number {
  return spotFolderMode();
}

// pdd_refute: executable_file_mode
//@ skip
//@ ensures \result === 33188
export function refuteExecutableFileMode(): number {
  return spotExecutableFileMode();
}

// pdd_refute: plain_file_mode
//@ skip
//@ ensures \result === 33261
export function refutePlainFileMode(): number {
  return spotPlainFileMode();
}

// pdd_refute: link_mode
//@ skip
//@ ensures \result === 41453
export function refuteLinkMode(): number {
  return spotLinkMode();
}

// pdd_refute: folder_attributes
//@ skip
//@ ensures \result === 1106051072
export function refuteFolderAttributes(): number {
  return spotFolderAttributes();
}

// pdd_refute: link_attributes
//@ skip
//@ ensures \result === 2717843472
export function refuteLinkAttributes(): number {
  return spotLinkAttributes();
}

// pdd_refute: climbing_target_relative
//@ skip
//@ ensures \result === false
export function refuteClimbingTargetRelative(): boolean {
  return spotClimbingTargetRelative();
}

// pdd_refute: drive_target_not_relative
//@ skip
//@ ensures \result === true
export function refuteDriveTargetNotRelative(): boolean {
  return spotDriveTargetNotRelative();
}

// pdd_refute: file_before_link
//@ skip
//@ ensures \result === false
export function refuteFileBeforeLink(): boolean {
  return spotFileBeforeLink();
}

// pdd_refute: bytewise_order
//@ skip
//@ ensures \result === false
export function refuteBytewiseOrder(): boolean {
  return spotBytewiseOrder();
}

// pdd_refute: prefix_first
//@ skip
//@ ensures \result === false
export function refutePrefixFirst(): boolean {
  return spotPrefixFirst();
}

// pdd_refute: utf8_order
//@ skip
//@ ensures \result === false
export function refuteUtf8Order(): boolean {
  return spotUtf8Order();
}

// pdd_refute: same_name_not_before
//@ skip
//@ ensures \result === true
export function refuteSameNameNotBefore(): boolean {
  return spotSameNameNotBefore();
}

// pdd_refute: ascii_name_flags
//@ skip
//@ ensures \result === 2048
export function refuteAsciiNameFlags(): number {
  return spotAsciiNameFlags();
}

// pdd_refute: del_is_ascii
//@ skip
//@ ensures \result === 2048
export function refuteDelIsAscii(): number {
  return spotDelIsAscii();
}

// pdd_refute: byte128_not_ascii
//@ skip
//@ ensures \result === 0
export function refuteByte128NotAscii(): number {
  return spotByte128NotAscii();
}

// pdd_refute: utf8_name_flags
//@ skip
//@ ensures \result === 0
export function refuteUtf8NameFlags(): number {
  return spotUtf8NameFlags();
}

// pdd_refute: link_inside
//@ skip
//@ ensures \result === false
export function refuteLinkInside(): boolean {
  return spotLinkInside();
}

// pdd_refute: link_up_and_in
//@ skip
//@ ensures \result === false
export function refuteLinkUpAndIn(): boolean {
  return spotLinkUpAndIn();
}

// pdd_refute: link_to_root
//@ skip
//@ ensures \result === false
export function refuteLinkToRoot(): boolean {
  return spotLinkToRoot();
}

// pdd_refute: link_leaves_root
//@ skip
//@ ensures \result === true
export function refuteLinkLeavesRoot(): boolean {
  return spotLinkLeavesRoot();
}

// pdd_refute: link_leaves_and_returns
//@ skip
//@ ensures \result === true
export function refuteLinkLeavesAndReturns(): boolean {
  return spotLinkLeavesAndReturns();
}

// pdd_refute: link_dots_name
//@ skip
//@ ensures \result === false
export function refuteLinkDotsName(): boolean {
  return spotLinkDotsName();
}

// pdd_refute: link_dot_parts
//@ skip
//@ ensures \result === false
export function refuteLinkDotParts(): boolean {
  return spotLinkDotParts();
}

// pdd_refute: link_absolute_refused
//@ skip
//@ ensures \result === true
export function refuteLinkAbsoluteRefused(): boolean {
  return spotLinkAbsoluteRefused();
}

// pdd_refute: link_backslash_refused
//@ skip
//@ ensures \result === true
export function refuteLinkBackslashRefused(): boolean {
  return spotLinkBackslashRefused();
}

// pdd_refute: link_drive_refused
//@ skip
//@ ensures \result === true
export function refuteLinkDriveRefused(): boolean {
  return spotLinkDriveRefused();
}

// pdd_refute: link_empty_refused
//@ skip
//@ ensures \result === true
export function refuteLinkEmptyRefused(): boolean {
  return spotLinkEmptyRefused();
}

// pdd_refute: stored_when_not_smaller
//@ skip
//@ ensures \result === true
export function refuteStoredWhenNotSmaller(): boolean {
  return spotStoredWhenNotSmaller();
}

// pdd_refute: zip64_at_threshold
//@ skip
//@ ensures \result === false
export function refuteZip64AtThreshold(): boolean {
  return spotZip64AtThreshold();
}

// pdd_refute: no_zip64_below
//@ skip
//@ ensures \result === true
export function refuteNoZip64Below(): boolean {
  return spotNoZip64Below();
}

// pdd_refute: record_small
//@ skip
//@ ensures \result.values.length === 1
export function refuteRecordSmall(): DirectoryRecord {
  return spotRecordSmall();
}

// pdd_refute: record_big_file
//@ skip
//@ ensures \result.compressedSize === 300
export function refuteRecordBigFile(): DirectoryRecord {
  return spotRecordBigFile();
}

// pdd_refute: record_big_offset
//@ skip
//@ ensures \result.values.length === 3
export function refuteRecordBigOffset(): DirectoryRecord {
  return spotRecordBigOffset();
}

// pdd_refute: zip64_end_at_entries
//@ skip
//@ ensures \result === false
export function refuteZip64EndAtEntries(): boolean {
  return spotZip64EndAtEntries();
}

// pdd_refute: no_zip64_end_below
//@ skip
//@ ensures \result === true
export function refuteNoZip64EndBelow(): boolean {
  return spotNoZip64EndBelow();
}

// pdd_refute: zstd_version
//@ skip
//@ ensures \result === 45
export function refuteZstdVersion(): number {
  return spotZstdVersion();
}

// pdd_refute: zip64_version
//@ skip
//@ ensures \result === 20
export function refuteZip64Version(): number {
  return spotZip64Version();
}

// pdd_refute: plain_version
//@ skip
//@ ensures \result === 45
export function refutePlainVersion(): number {
  return spotPlainVersion();
}

test("spotAnyIsPlatform", () => assert.equal(spotAnyIsPlatform(), true));
test("spotBarePlatformRefused", () => assert.equal(spotBarePlatformRefused(), false));
test("spotLinuxKeepsLinks", () => assert.equal(spotLinuxKeepsLinks(), true));
test("spotDarwinKeepsLinks", () => assert.equal(spotDarwinKeepsLinks(), true));
test("spotWindowsRefusesLinks", () => assert.equal(spotWindowsRefusesLinks(), false));
test("spotAnyRefusesLinks", () => assert.equal(spotAnyRefusesLinks(), false));
test("spotOtherKindRefused", () => assert.equal(spotOtherKindRefused(), ""));
test("spotLinkKind", () => assert.equal(spotLinkKind(), "link"));
test("spotBackslashNameRefused", () => assert.equal(spotBackslashNameRefused(), false));
test("spotDotsNameKept", () => assert.equal(spotDotsNameKept(), true));
test("spotFolderMode", () => assert.equal(spotFolderMode(), 16877));
test("spotExecutableFileMode", () => assert.equal(spotExecutableFileMode(), 33261));
test("spotPlainFileMode", () => assert.equal(spotPlainFileMode(), 33188));
test("spotLinkMode", () => assert.equal(spotLinkMode(), 41471));
test("spotFolderAttributes", () => assert.equal(spotFolderAttributes(), 1106051088));
test("spotFileBeforeLink", () => assert.equal(spotFileBeforeLink(), true));
test("spotBytewiseOrder", () => assert.equal(spotBytewiseOrder(), true));
test("spotPrefixFirst", () => assert.equal(spotPrefixFirst(), true));
test("spotUtf8Order", () => assert.equal(spotUtf8Order(), true));
test("spotSameNameNotBefore", () => assert.equal(spotSameNameNotBefore(), false));
test("spotAsciiNameFlags", () => assert.equal(spotAsciiNameFlags(), 0));
test("spotUtf8NameFlags", () => assert.equal(spotUtf8NameFlags(), 2048));
test("spotLinkInside", () => assert.equal(spotLinkInside(), true));
test("spotLinkUpAndIn", () => assert.equal(spotLinkUpAndIn(), true));
test("spotLinkToRoot", () => assert.equal(spotLinkToRoot(), true));
test("spotLinkLeavesRoot", () => assert.equal(spotLinkLeavesRoot(), false));
test("spotLinkLeavesAndReturns", () => assert.equal(spotLinkLeavesAndReturns(), false));
test("spotLinkDotsName", () => assert.equal(spotLinkDotsName(), true));
test("spotLinkDotParts", () => assert.equal(spotLinkDotParts(), true));
test("spotLinkAbsoluteRefused", () => assert.equal(spotLinkAbsoluteRefused(), false));
test("spotLinkBackslashRefused", () => assert.equal(spotLinkBackslashRefused(), false));
test("spotLinkDriveRefused", () => assert.equal(spotLinkDriveRefused(), false));
test("spotLinkEmptyRefused", () => assert.equal(spotLinkEmptyRefused(), false));
test("spotStoredWhenNotSmaller", () => assert.equal(spotStoredWhenNotSmaller(), false));
test("spotZip64AtThreshold", () => assert.equal(spotZip64AtThreshold(), true));
test("spotNoZip64Below", () => assert.equal(spotNoZip64Below(), false));
test("spotRecordSmall", () => assert.deepEqual(spotRecordSmall(), { fileSize: 10, compressedSize: 7, offset: 20, values: [] }));
test("spotRecordBigFile", () => assert.deepEqual(spotRecordBigFile(), { fileSize: 4294967295, compressedSize: 4294967295, offset: 20, values: [5000000000, 300] }));
test("spotRecordBigOffset", () => assert.deepEqual(spotRecordBigOffset(), { fileSize: 10, compressedSize: 7, offset: 4294967295, values: [6000000000] }));
test("spotZip64EndAtEntries", () => assert.equal(spotZip64EndAtEntries(), true));
test("spotNoZip64EndBelow", () => assert.equal(spotNoZip64EndBelow(), false));
test("spotZstdVersion", () => assert.equal(spotZstdVersion(), 63));
test("spotZip64Version", () => assert.equal(spotZip64Version(), 45));
test("spotPlainVersion", () => assert.equal(spotPlainVersion(), 20));
test("spotLinkAttributes", () => assert.equal(spotLinkAttributes(), 2717843456));
test("spotClimbingTargetRelative", () => assert.equal(spotClimbingTargetRelative(), true));
test("spotDriveTargetNotRelative", () => assert.equal(spotDriveTargetNotRelative(), false));
test("spotDelIsAscii", () => assert.equal(spotDelIsAscii(), 0));
test("spotByte128NotAscii", () => assert.equal(spotByte128NotAscii(), 2048));
