import assert from "node:assert/strict";
import { test } from "node:test";
import { allowsArrayIndex } from "./array-index-rules.ts";

// pdd_spot: The library alone needs no compatibility method.
//@ ensures \result
export function spotLibrary(): boolean {
  return allowsArrayIndex(true, false, [
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
  ]);
}
test("spotLibrary", () => assert.equal(spotLibrary(), true));

// pdd_spot: A redundant Node declaration may precede the library declarations.
//@ ensures \result
export function spotCompatibility(): boolean {
  return allowsArrayIndex(true, true, [
    { library: false, nodeCompatibility: true, emptyExtension: true, onlyAt: true },
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
  ]);
}
test("spotCompatibility", () => assert.equal(spotCompatibility(), true));

// pdd_spot: One unrelated declaration blocks the whole merge.
//@ ensures !\result
export function spotForeign(): boolean {
  return allowsArrayIndex(true, true, [
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
    { library: false, nodeCompatibility: true, emptyExtension: true, onlyAt: true },
    { library: false, nodeCompatibility: false, emptyExtension: true, onlyAt: true },
  ]);
}
test("spotForeign", () => assert.equal(spotForeign(), false));

// pdd_spot: A compatibility method cannot supply a library index.
//@ ensures !\result
export function spotNoIndex(): boolean {
  return allowsArrayIndex(false, true, [
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
    { library: false, nodeCompatibility: true, emptyExtension: true, onlyAt: true },
  ]);
}
test("spotNoIndex", () => assert.equal(spotNoIndex(), false));

// pdd_spot: The compatibility definition alone cannot stand in for the array.
//@ ensures !\result
export function spotNoLibrary(): boolean {
  return allowsArrayIndex(true, true, [
    { library: false, nodeCompatibility: true, emptyExtension: true, onlyAt: true },
  ]);
}
test("spotNoLibrary", () => assert.equal(spotNoLibrary(), false));

// pdd_spot: An added method is not a duplicate if the library has none.
//@ ensures !\result
export function spotNoAt(): boolean {
  return allowsArrayIndex(true, false, [
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
    { library: false, nodeCompatibility: true, emptyExtension: true, onlyAt: true },
  ]);
}
test("spotNoAt", () => assert.equal(spotNoAt(), false));

// pdd_spot: The compatibility interface must add no members of its own.
//@ ensures !\result
export function spotOwnMember(): boolean {
  return allowsArrayIndex(true, true, [
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
    { library: false, nodeCompatibility: true, emptyExtension: false, onlyAt: true },
  ]);
}
test("spotOwnMember", () => assert.equal(spotOwnMember(), false));

// pdd_spot: An extended or merged base is not just the existing at method.
//@ ensures !\result
export function spotMergedBase(): boolean {
  return allowsArrayIndex(true, true, [
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
    { library: false, nodeCompatibility: true, emptyExtension: true, onlyAt: false },
  ]);
}
test("spotMergedBase", () => assert.equal(spotMergedBase(), false));

// pdd_spot: An empty set of declarations does not identify a library array.
//@ ensures !\result
export function spotEmpty(): boolean {
  return allowsArrayIndex(true, true, []);
}
test("spotEmpty", () => assert.equal(spotEmpty(), false));

// pdd_refute: any_library_declaration_suffices
//@ skip
//@ ensures \result
export function refuteAnyLibraryDeclaration(): boolean {
  return allowsArrayIndex(true, true, [
    { library: true, nodeCompatibility: false, emptyExtension: false, onlyAt: false },
    { library: false, nodeCompatibility: false, emptyExtension: true, onlyAt: true },
  ]);
}
