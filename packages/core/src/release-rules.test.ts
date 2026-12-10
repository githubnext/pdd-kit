import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotBothMarkers,
  spotBuildMetadata,
  spotBytesDiffer,
  spotCopiedModule,
  spotDashInPrerelease,
  spotEmptyIdentifier,
  spotExtraFile,
  spotGrammarLicenseShips,
  spotGrammarSourceLeftOut,
  spotLeadingZero,
  spotLicenseFolderLeftOut,
  spotLinkForFile,
  spotLinkedModule,
  spotMarkerFound,
  spotOtherFileShips,
  spotOwnModulesEqual,
  spotPipeInBoth,
  spotPrereleaseTag,
  spotPrereleaseVersion,
  spotSameModule,
  spotStableTag,
  spotTagWithoutV,
  spotTwoModules,
  spotTwoParts,
} from "./release-rules.ts";

// The spot functions sit in release-rules.ts, beside the helpers the contracts name: lsc writes an imported function's
// contract into this module with those helpers unqualified and without their module, so it can't build here. Each
// refuted spot below claims the wrong answer from a spot function's proved contract, and must not prove.

// pdd_refute: own_native_modules_counted_as_a_difference
//@ skip
//@ ensures \result === false
export function refuteOwnModulesEqual(): boolean {
  return spotOwnModulesEqual();
}

// pdd_refute: differing_bytes_compare_equal
//@ skip
//@ ensures \result === true
export function refuteBytesDiffer(): boolean {
  return spotBytesDiffer();
}

// pdd_refute: link_read_as_the_file_it_names
//@ skip
//@ ensures \result === true
export function refuteLinkForFile(): boolean {
  return spotLinkForFile();
}

// pdd_refute: file_only_in_folder_compares_equal
//@ skip
//@ ensures \result === true
export function refuteExtraFile(): boolean {
  return spotExtraFile();
}

// pdd_refute: copied_native_module_compares_equal
//@ skip
//@ ensures \result === true
export function refuteCopiedModule(): boolean {
  return spotCopiedModule();
}

// pdd_refute: same_native_module_compares_equal
//@ skip
//@ ensures \result === true
export function refuteSameModule(): boolean {
  return spotSameModule();
}

// pdd_refute: two_native_modules_compare_equal
//@ skip
//@ ensures \result === true
export function refuteTwoModules(): boolean {
  return spotTwoModules();
}

// pdd_refute: link_counted_as_native_module
//@ skip
//@ ensures \result === true
export function refuteLinkedModule(): boolean {
  return spotLinkedModule();
}

// pdd_refute: pipe_in_both_compares_equal
//@ skip
//@ ensures \result === true
export function refutePipeInBoth(): boolean {
  return spotPipeInBoth();
}

// pdd_refute: grammar_source_ships
//@ skip
//@ ensures \result === true
export function refuteGrammarSourceLeftOut(): boolean {
  return spotGrammarSourceLeftOut();
}

// pdd_refute: grammar_license_left_out
//@ skip
//@ ensures \result === false
export function refuteGrammarLicenseShips(): boolean {
  return spotGrammarLicenseShips();
}

// pdd_refute: license_folder_ships_its_sources
//@ skip
//@ ensures \result === true
export function refuteLicenseFolderLeftOut(): boolean {
  return spotLicenseFolderLeftOut();
}

// pdd_refute: other_file_left_out
//@ skip
//@ ensures \result === false
export function refuteOtherFileShips(): boolean {
  return spotOtherFileShips();
}

// pdd_refute: markers_repeated_or_reordered
//@ skip
//@ ensures \result === false
export function refuteBothMarkers(): boolean {
  return spotBothMarkers();
}

// pdd_refute: marker_missed
//@ skip
//@ ensures \result === false
export function refuteMarkerFound(): boolean {
  return spotMarkerFound();
}

// pdd_refute: stable_tag_refused
//@ skip
//@ ensures \result === false
export function refuteStableTag(): boolean {
  return spotStableTag();
}

// pdd_refute: prerelease_tag_refused
//@ skip
//@ ensures \result === false
export function refutePrereleaseTag(): boolean {
  return spotPrereleaseTag();
}

// pdd_refute: tag_without_v_taken
//@ skip
//@ ensures \result === true
export function refuteTagWithoutV(): boolean {
  return spotTagWithoutV();
}

// pdd_refute: leading_zero_taken
//@ skip
//@ ensures \result === true
export function refuteLeadingZero(): boolean {
  return spotLeadingZero();
}

// pdd_refute: two_part_version_taken
//@ skip
//@ ensures \result === true
export function refuteTwoParts(): boolean {
  return spotTwoParts();
}

// pdd_refute: dash_in_prerelease_taken
//@ skip
//@ ensures \result === true
export function refuteDashInPrerelease(): boolean {
  return spotDashInPrerelease();
}

// pdd_refute: empty_identifier_taken
//@ skip
//@ ensures \result === true
export function refuteEmptyIdentifier(): boolean {
  return spotEmptyIdentifier();
}

// pdd_refute: build_metadata_taken
//@ skip
//@ ensures \result === true
export function refuteBuildMetadata(): boolean {
  return spotBuildMetadata();
}

// pdd_refute: prerelease_tag_or_flag_wrong
//@ skip
//@ ensures \result === false
export function refutePrereleaseVersion(): boolean {
  return spotPrereleaseVersion();
}

test("spotOwnModulesEqual", () => assert.equal(spotOwnModulesEqual(), true));
test("spotBytesDiffer", () => assert.equal(spotBytesDiffer(), false));
test("spotLinkForFile", () => assert.equal(spotLinkForFile(), false));
test("spotExtraFile", () => assert.equal(spotExtraFile(), false));
test("spotCopiedModule", () => assert.equal(spotCopiedModule(), false));
test("spotSameModule", () => assert.equal(spotSameModule(), false));
test("spotTwoModules", () => assert.equal(spotTwoModules(), false));
test("spotLinkedModule", () => assert.equal(spotLinkedModule(), false));
test("spotPipeInBoth", () => assert.equal(spotPipeInBoth(), false));
test("spotGrammarSourceLeftOut", () => assert.equal(spotGrammarSourceLeftOut(), false));
test("spotGrammarLicenseShips", () => assert.equal(spotGrammarLicenseShips(), true));
test("spotLicenseFolderLeftOut", () => assert.equal(spotLicenseFolderLeftOut(), false));
test("spotOtherFileShips", () => assert.equal(spotOtherFileShips(), true));
test("spotMarkerFound", () => assert.equal(spotMarkerFound(), true));
test("spotBothMarkers", () => assert.equal(spotBothMarkers(), true));
test("spotStableTag", () => assert.equal(spotStableTag(), true));
test("spotPrereleaseTag", () => assert.equal(spotPrereleaseTag(), true));
test("spotTagWithoutV", () => assert.equal(spotTagWithoutV(), false));
test("spotLeadingZero", () => assert.equal(spotLeadingZero(), false));
test("spotTwoParts", () => assert.equal(spotTwoParts(), false));
test("spotDashInPrerelease", () => assert.equal(spotDashInPrerelease(), false));
test("spotEmptyIdentifier", () => assert.equal(spotEmptyIdentifier(), false));
test("spotBuildMetadata", () => assert.equal(spotBuildMetadata(), false));
test("spotPrereleaseVersion", () => assert.equal(spotPrereleaseVersion(), true));
