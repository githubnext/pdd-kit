import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotBareCtor,
  spotControlInAtom,
  spotDisambiguated,
  spotEscapedQuote,
  spotForeignBlock,
  spotImplWithoutNumber,
  spotLeadingZero,
  spotNoBackslash,
  spotNoCrate,
  spotOnlyBlanks,
  spotOwnMarkName,
  spotPathSegments,
  spotRawNewlineInString,
  spotRootModule,
  spotStrayClose,
  spotTripleColon,
  spotTypeName,
  spotUnclosedForm,
  spotUnclosedString,
  spotVerticalTab,
  spotWholeForm,
  type VirFormScan,
  type VirPathParts,
  type VirSegmentRead,
  type VirStringScan,
} from "./vir-rules.ts";

// Each refuted spot below claims a wrong answer from a spot function's proved contract, and must not prove.

// pdd_refute: stray_close_read
//@ skip
//@ ensures \result.problem === ""
export function refuteStrayCloseRead(): VirFormScan {
  return spotStrayClose();
}

// pdd_refute: vertical_tab_blank
//@ skip
//@ ensures \result.problem === ""
export function refuteVerticalTabBlank(): VirFormScan {
  return spotVerticalTab();
}

// pdd_refute: escaped_quote_closes
//@ skip
//@ ensures \result.close === 3
export function refuteEscapedQuoteCloses(): VirStringScan {
  return spotEscapedQuote();
}

// pdd_refute: type_name_in_value_namespace
//@ skip
//@ ensures \result.type === false
export function refuteTypeNameInValueNamespace(): VirSegmentRead {
  return spotTypeName();
}

// pdd_refute: leading_zero_read
//@ skip
//@ ensures \result.kind === "name"
export function refuteLeadingZeroRead(): VirSegmentRead {
  return spotLeadingZero();
}

// pdd_refute: triple_colon_cut_late
//@ skip
//@ ensures \result.krate === "a:"
export function refuteTripleColonCutLate(): VirPathParts {
  return spotTripleColon();
}

test("spotWholeForm", () => assert.deepEqual([spotWholeForm().problem, spotWholeForm().next, spotWholeForm().tokens.map(token => token.kind)], ["", 3, ["(", "atom", ")"]]));
test("spotOnlyBlanks", () => assert.deepEqual([spotOnlyBlanks().problem, spotOnlyBlanks().tokens.length, spotOnlyBlanks().next], ["", 0, 2]));
test("spotStrayClose", () => assert.deepEqual([spotStrayClose().problem, spotStrayClose().at], ["unbalanced", 1]));
test("spotUnclosedForm", () => assert.deepEqual([spotUnclosedForm().problem, spotUnclosedForm().next], ["unclosed", 3]));
test("spotUnclosedString", () => assert.deepEqual([spotUnclosedString().problem, spotUnclosedString().at], ["string-end", 1]));
test("spotRawNewlineInString", () => assert.deepEqual([spotRawNewlineInString().problem, spotRawNewlineInString().at, spotRawNewlineInString().bad], ["string-char", 0, 2]));
test("spotVerticalTab", () => assert.deepEqual([spotVerticalTab().problem, spotVerticalTab().at, spotVerticalTab().bad], ["atom-char", 1, 1]));
test("spotControlInAtom", () => assert.deepEqual([spotControlInAtom().problem, spotControlInAtom().at, spotControlInAtom().bad], ["atom-char", 1, 2]));
test("spotEscapedQuote", () => assert.deepEqual([spotEscapedQuote().close, spotEscapedQuote().closed], [5, true]));
test("spotNoBackslash", () => assert.deepEqual(spotNoBackslash(), { ok: true, texts: ["a b"], codes: [] }));
test("spotTypeName", () => assert.deepEqual(spotTypeName(), { kind: "name", type: true, digits: "", name: "io", foreign: false }));
test("spotDisambiguated", () => assert.deepEqual(spotDisambiguated(), { kind: "name", type: false, digits: "12", name: "helper", foreign: false }));
test("spotLeadingZero", () => assert.equal(spotLeadingZero().kind, "bad"));
test("spotBareCtor", () => assert.deepEqual([spotBareCtor().kind, spotBareCtor().name, spotBareCtor().foreign], ["unnamed", "ctor%", false]));
test("spotImplWithoutNumber", () => assert.equal(spotImplWithoutNumber().kind, "bad"));
test("spotForeignBlock", () => assert.deepEqual([spotForeignBlock().kind, spotForeignBlock().name, spotForeignBlock().foreign], ["unnamed", "foreign_mod%3", true]));
test("spotOwnMarkName", () => assert.deepEqual(spotOwnMarkName(), { kind: "name", type: false, digits: "", name: "clone_clause_autoderived%", foreign: false }));
test("spotRootModule", () => assert.deepEqual(spotRootModule(), { crate: true, krate: "increment", segments: [] }));
test("spotPathSegments", () => assert.deepEqual(spotPathSegments(), { crate: true, krate: "app", segments: ["t%io", "read_input"] }));
test("spotTripleColon", () => assert.deepEqual(spotTripleColon(), { crate: true, krate: "a", segments: [":b"] }));
test("spotNoCrate", () => assert.equal(spotNoCrate().crate, false));
