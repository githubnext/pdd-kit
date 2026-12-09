import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotAnchorCut,
  spotBareColonKept,
  spotContestNotTest,
  spotDeepestFolder,
  spotDriveColonKept,
  spotFirstOfEqualFolders,
  spotLeadingDigit,
  spotLineRangeCut,
  spotModuleWords,
  spotNameFirst,
  spotNoFileMentioned,
  spotNonAsciiSplits,
  spotNoWord,
  spotPlanOrder,
  spotSlashesNoFolder,
  spotSpecFolderNotTest,
  spotTestName,
  spotTestsFolder,
  spotTestWithoutExtension,
  spotWholeFolderNames,
} from "./unit-rules.ts";

// The spot functions sit in unit-rules.ts, beside the helpers their contracts name: lsc 0.6.6 writes an imported
// function's contract into this module with those helpers unqualified and without their module, so it can't build here.
// Each refuted spot below claims a wrong answer from a spot function's proved contract, and must not prove.

// pdd_refute: line_range_kept
//@ skip
//@ ensures \result === "src/a.c:18-27"
export function refuteLineRangeKept(): string {
  return spotLineRangeCut();
}

// pdd_refute: anchor_kept
//@ skip
//@ ensures \result === "src/a.c#L18-L27"
export function refuteAnchorKept(): string {
  return spotAnchorCut();
}

// pdd_refute: first_colon_cuts
//@ skip
//@ ensures \result === "C"
export function refuteFirstColonCuts(): string {
  return spotDriveColonKept();
}

// pdd_refute: bare_colon_cut
//@ skip
//@ ensures \result === "src/a.c"
export function refuteBareColonCut(): string {
  return spotBareColonKept();
}

// pdd_refute: tests_folder_missed
//@ skip
//@ ensures \result === false
export function refuteTestsFolderMissed(): boolean {
  return spotTestsFolder();
}

// pdd_refute: spec_folder_is_test
//@ skip
//@ ensures \result === true
export function refuteSpecFolderIsTest(): boolean {
  return spotSpecFolderNotTest();
}

// pdd_refute: test_name_missed
//@ skip
//@ ensures \result === false
export function refuteTestNameMissed(): boolean {
  return spotTestName();
}

// pdd_refute: test_without_extension_is_test
//@ skip
//@ ensures \result === true
export function refuteTestWithoutExtension(): boolean {
  return spotTestWithoutExtension();
}

// pdd_refute: contest_is_test
//@ skip
//@ ensures \result === true
export function refuteContestIsTest(): boolean {
  return spotContestNotTest();
}

// pdd_refute: phrase_order_wins
//@ skip
//@ ensures \result === 1
export function refutePhraseOrderWins(): number {
  return spotPlanOrder();
}

// pdd_refute: unmentioned_file_named
//@ skip
//@ ensures \result === 0
export function refuteUnmentionedFileNamed(): number {
  return spotNoFileMentioned();
}

// pdd_refute: file_before_name
//@ skip
//@ ensures \result === 2
export function refuteFileBeforeName(): number {
  return spotNameFirst();
}

// pdd_refute: shallow_folder_wins
//@ skip
//@ ensures \result === 0
export function refuteShallowFolderWins(): number {
  return spotDeepestFolder();
}

// pdd_refute: partial_folder_name_matches
//@ skip
//@ ensures \result === 0
export function refutePartialFolderNameMatches(): number {
  return spotWholeFolderNames();
}

// pdd_refute: last_of_equal_folders_wins
//@ skip
//@ ensures \result === 1
export function refuteLastOfEqualFoldersWins(): number {
  return spotFirstOfEqualFolders();
}

// pdd_refute: slashes_name_a_folder
//@ skip
//@ ensures \result === 0
export function refuteSlashesNameAFolder(): number {
  return spotSlashesNoFolder();
}

// pdd_refute: first_word_lowercase
//@ skip
//@ ensures \result === "sendAChatMessage"
export function refuteFirstWordLowercase(): string {
  return spotModuleWords();
}

// pdd_refute: leading_digit_kept
//@ skip
//@ ensures \result === "2pcCommit"
export function refuteLeadingDigitKept(): string {
  return spotLeadingDigit();
}

// pdd_refute: no_word_empty
//@ skip
//@ ensures \result === ""
export function refuteNoWordEmpty(): string {
  return spotNoWord();
}

// pdd_refute: non_ascii_letter_kept
//@ skip
//@ ensures \result === "CaféAuLait"
export function refuteNonAsciiLetterKept(): string {
  return spotNonAsciiSplits();
}

test("spotLineRangeCut", () => assert.equal(spotLineRangeCut(), "src/a.c"));
test("spotAnchorCut", () => assert.equal(spotAnchorCut(), "src/a.c"));
test("spotDriveColonKept", () => assert.equal(spotDriveColonKept(), "C:/a.c"));
test("spotBareColonKept", () => assert.equal(spotBareColonKept(), "src/a.c:"));
test("spotTestsFolder", () => assert.equal(spotTestsFolder(), true));
test("spotSpecFolderNotTest", () => assert.equal(spotSpecFolderNotTest(), false));
test("spotTestName", () => assert.equal(spotTestName(), true));
test("spotTestWithoutExtension", () => assert.equal(spotTestWithoutExtension(), false));
test("spotContestNotTest", () => assert.equal(spotContestNotTest(), false));
test("spotPlanOrder", () => assert.equal(spotPlanOrder(), 0));
test("spotNoFileMentioned", () => assert.equal(spotNoFileMentioned(), -1));
test("spotNameFirst", () => assert.equal(spotNameFirst(), 0));
test("spotDeepestFolder", () => assert.equal(spotDeepestFolder(), 1));
test("spotWholeFolderNames", () => assert.equal(spotWholeFolderNames(), 1));
test("spotFirstOfEqualFolders", () => assert.equal(spotFirstOfEqualFolders(), 0));
test("spotSlashesNoFolder", () => assert.equal(spotSlashesNoFolder(), -1));
test("spotModuleWords", () => assert.equal(spotModuleWords(), "SendAChatMessage"));
test("spotLeadingDigit", () => assert.equal(spotLeadingDigit(), "U2pcCommit"));
test("spotNoWord", () => assert.equal(spotNoWord(), "Unit"));
test("spotNonAsciiSplits", () => assert.equal(spotNonAsciiSplits(), "CafAuLait"));
