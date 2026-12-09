import assert from "node:assert/strict";
import { test } from "node:test";

import {
  attributePath,
  buildOnlyNames,
  buildOnlyOf,
  buildOnlyRefusal,
  firstLinkingName,
  lastSegment,
  linkingNameAt,
  linkingOf,
  mentions,
  plainAttribute,
  plainPrefix,
  takenOnTrust,
} from "../src/backends/verus/attribute-rules.ts";

// The proofs of attribute-rules.ts read strings as Unicode characters, and Node reads them as UTF-16 code units. The
// rules compare a string only with ASCII text, at ASCII characters, or with JavaScript's whitespace, all of which is one
// code unit, so the two readings agree on every well-formed string, an astral character included. Lean has no character
// for a lone surrogate, so texts with one are checked here in Node alone. Each rule is also compared with the regular
// expressions it replaced, on the same texts, and with the ones before them, whose every detection it keeps.

const pieces = [
  "", " ", "\t", "\n", "\u00a0", "\u2028", "\ufeff", "r#", "r", "#", "cfg_attr", "cfg", "(", ")", ",", "not", "verus_keep_ghost",
  "no_mangle", "used", "unused", "unsafe", "export_name", "::", "$", "a", "_", "1", "=", "[", "]", "{", "}", "derive", "Clone",
  "<", ">", "core::prelude::v1::", "rust_2021", "path", "\u{1F600}", "\uD800", "\uDC00", "é", "e\u0301",
];
const texts = [...new Set(pieces.flatMap(a => pieces.flatMap(b => pieces.map(c => a + b + c))))];
const attributes = [
  "no_mangle", "r#no_mangle", " unsafe ( no_mangle ) ", "unsafe(r#export_name = \"s\")", "cfg_attr(all(), no_mangle)", "r#cfg_attr(all(), r#used)",
  "allow(unused_variables, clippy::used_underscore_binding)", "doc =                ", "$a", "cfg_attr(all(), $a)", "::no_mangle", "ñ", "",
  "cfg_attr(not(verus_keep_ghost), leptos::component)", "r#cfg_attr(r#not(r#verus_keep_ghost), r#path = \"m.rs\")",
  "cfg_attr ( not ( verus_keep_ghost ) , derive(serde::Deserialize, Clone<T>, , r#Serialize) ) ", "cfg_attr(not(verus_keep_ghost), ::core::prelude::v1::test)",
  "cfg_attr(not(verus_keep_ghost), core :: prelude :: rust_2021 :: cfg(any()))", "cfg_attr(not(verus_keep_ghost), a, b)", "cfg_attr(not(verus_keep_ghost),)",
  "cfg_attr(not(verus_keep_ghost), derive())", "cfg_attr(not(verus_keep_ghost), x(a, b))", "cfg_attr(not(verus_keep_ghost), x) )",
];
const samples = [...texts, ...attributes, ...attributes.map(text => `cfg_attr(not(verus_keep_ghost), ${text})`)];

// The rules as justify.ts read them with regular expressions before they moved here.
const oldPlain = (inner: string) => inner.replace(/(?<![A-Za-z0-9_])r#(?=[A-Za-z_])/g, "");
const oldLinkingName = /(?<![A-Za-z0-9_])(no_mangle|export_name|link_section|global_allocator|panic_handler|used)(?![A-Za-z0-9_])/;
function oldLinkingOf(inner: string): { name: string; how: string } {
  const plain = oldPlain(inner);
  if (plain.includes("$") || !/^\s*(?:::\s*)?[A-Za-z_][A-Za-z0-9_]*(?:\s*::\s*[A-Za-z_][A-Za-z0-9_]*)*\s*(?:[=([{]|$)/.test(plain)) return { name: "", how: "unread" };
  const name = oldLinkingName.exec(plain)?.[1];
  if (name === undefined) return { name: "", how: "none" };
  return { name, how: new RegExp(`^\\s*(?:unsafe\\s*\\(\\s*)?${name}(?![A-Za-z0-9_])`).test(plain) ? "applied" : "conditional" };
}
const oldLastSegment = (path: string) => path.replace(/<[^]*$/, "").trim().split("::").at(-1)!.trim().replace(/^r#/, "");
const builtin = new Set([
  "cfg", "cfg_attr", "path", "test", "bench", "ignore", "should_panic", "automatically_derived", "macro_export", "proc_macro",
  "proc_macro_derive", "proc_macro_attribute", "export_name", "link_section", "no_mangle", "used", "link", "link_name", "link_ordinal",
  "repr", "target_feature", "global_allocator", "panic_handler", "instruction_set", "naked", "unsafe",
]);
function oldBuildOnly(inner: string, onItem: boolean): { payload: string; path: string; names: string[]; refusal: string } | undefined {
  const listed = /^\s*cfg_attr\s*\(\s*not\s*\(\s*verus_keep_ghost\s*\)\s*,([^]*)\)\s*$/.exec(oldPlain(inner));
  if (!listed) return undefined;
  const payload = listed[1]!.trim();
  let depth = 0;
  let comma = false;
  for (const char of payload) {
    if ("([{".includes(char)) depth++;
    else if (")]}".includes(char)) depth--;
    else if (char === "," && depth === 0) comma = true;
  }
  const path = /^((?:::)?[A-Za-z_][A-Za-z0-9_]*(?:\s*::\s*[A-Za-z_][A-Za-z0-9_]*)*)/.exec(payload)?.[1]?.replace(/\s+/g, "").replace(/^(?:::)?(?:core|std)::prelude::(?:v1|rust_\d+)::/, "");
  const refusal = comma || !payload || path === undefined ? "several" : !path.includes("::") && builtin.has(path) ? "builtin" : !onItem ? "statement" : "";
  const derived = path === "derive" ? /\(([^]*)\)$/.exec(payload)?.[1]?.split(",").map(oldLastSegment).filter(Boolean) : undefined;
  return { payload, path: path ?? "", names: derived?.length ? derived : [path === undefined ? "?" : oldLastSegment(path)], refusal };
}
const oldMentions = (text: string, name: string) => new RegExp(`(?<![A-Za-z0-9_])${name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?![A-Za-z0-9_])`).test(text);

// The rules before raw identifiers, inner attributes and cfg_attr were read: the detections every later rule keeps.
const mainLinking = (inner: string) => /^\s*(?:unsafe\s*\(\s*)?(no_mangle|export_name|link_section|global_allocator|panic_handler|used)\b/.test(inner);
function mainRefused(inner: string): boolean {
  const listed = /^\s*cfg_attr\s*\(\s*not\s*\(\s*verus_keep_ghost\s*\)\s*,([^]*)\)\s*$/.exec(inner);
  if (!listed) return false;
  const payload = listed[1]!.trim();
  let depth = 0;
  let comma = false;
  for (const char of payload) {
    if ("([{".includes(char)) depth++;
    else if (")]}".includes(char)) depth--;
    else if (char === "," && depth === 0) comma = true;
  }
  const path = /^((?:::)?[A-Za-z_][A-Za-z0-9_]*(?:\s*::\s*[A-Za-z_][A-Za-z0-9_]*)*)/.exec(payload)?.[1]?.replace(/\s+/g, "").replace(/^(?:::)?(?:core|std)::prelude::(?:v1|rust_\d+)::/, "");
  return comma || !payload || path === undefined || (!path.includes("::") && builtin.has(path));
}

test("the attribute rules agree with the regular expressions they replaced, astral characters and lone surrogates included", () => {
  for (const text of samples) {
    const plain = plainAttribute(text);
    assert.equal(plain, oldPlain(text), JSON.stringify(text));
    const found = linkingOf(text);
    const old = oldLinkingOf(text);
    assert.equal(found.how, old.how, JSON.stringify(text));
    assert.equal(found.name, old.name, JSON.stringify(text));
    assert.equal(firstLinkingName(plain) !== "", oldLinkingName.test(plain), JSON.stringify(text));
    assert.equal(lastSegment(text), oldLastSegment(text), JSON.stringify(text));
    for (const onItem of [true, false]) {
      const listed = buildOnlyOf(plain);
      const reference = oldBuildOnly(text, onItem);
      assert.equal(listed.listed, reference !== undefined, JSON.stringify(text));
      if (reference === undefined) continue;
      assert.equal(listed.payload, reference.payload, JSON.stringify(text));
      const path = attributePath(listed.payload);
      assert.equal(path, reference.path, JSON.stringify(text));
      assert.equal(buildOnlyRefusal(listed.payload, path, onItem), reference.refusal, JSON.stringify(text));
      assert.deepEqual(buildOnlyNames(listed.payload, path), reference.names, JSON.stringify(text));
    }
  }
});

test("the attribute rules keep every detection the rules before them made: a linking attribute at the start, and a build-only attribute refused", () => {
  for (const text of samples) {
    if (mainLinking(text)) assert.notEqual(linkingOf(text).how, "none", JSON.stringify(text));
    if (mainRefused(text)) {
      const listed = buildOnlyOf(plainAttribute(text));
      assert.ok(listed.listed, JSON.stringify(text));
      assert.notEqual(buildOnlyRefusal(listed.payload, attributePath(listed.payload), true), "", JSON.stringify(text));
    }
  }
});

test("linkingOf and plainAttribute meet their contracts on astral characters and lone surrogates", () => {
  for (const text of samples) {
    const plain = plainAttribute(text);
    assert.equal(plain, plainPrefix(text, text.length), JSON.stringify(text));
    const found = linkingOf(text);
    if (found.how === "none") {
      assert.ok(!plain.includes("$"), JSON.stringify(text));
      for (let j = 0; j < plain.length; j++) assert.equal(linkingNameAt(plain, j), "", JSON.stringify(text));
    }
  }
});

test("mentions and takenOnTrust agree with the whole-word regular expression, astral characters and lone surrogates included", () => {
  const names = ["no_mangle", "Clone", "r", "a", "é", "\u{1F600}", "\uD800", "a.b", ""];
  const comments = texts.filter((_, index) => index % 7 === 0);
  for (const comment of comments) for (const name of names) assert.equal(mentions(comment, name), oldMentions(comment, name), JSON.stringify([comment, name]));
  for (const refusal of ["", "builtin"]) {
    for (let k = 0; k + 3 <= comments.length; k += 97) {
      const group = comments.slice(k, k + 3);
      const wanted = names.slice(k % names.length, k % names.length + 2);
      assert.equal(takenOnTrust(refusal, group, wanted), refusal === "" && group.some(comment => wanted.every(name => oldMentions(comment, name))), JSON.stringify([group, wanted]));
    }
  }
});
