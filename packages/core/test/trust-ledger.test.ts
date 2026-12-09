import assert from "node:assert/strict";
import { test } from "node:test";

import { evidence, incomplete, newLedger, nothingToCheck, obligation, refusal, source, unread, verdict } from "../src/backends/trust-kit/ledger.ts";

test("an account whose every source gave obligations, each with evidence of its kind and key, ends justified", () => {
  const ledger = newLedger();
  source(ledger, "src/clamp.ts");
  obligation(ledger, "src/clamp.ts", "proof", "clamp", "src/clamp.ts:4");
  obligation(ledger, "src/clamp.ts", "refuted", "spotWrong", "src/clamp.test.ts:20");
  evidence(ledger, "proof", "clamp", "PddKitAudit");
  evidence(ledger, "refuted", "spotWrong", "lake build");
  assert.deepEqual(verdict(ledger), { lines: ["trust account: justified"], justified: true });
});

test("an account given no source isn't justified, and one whose source holds nothing is, on its obligation source's word", () => {
  assert.deepEqual(verdict(newLedger()), {
    lines: [
      "EMPTY      the account was given nothing to check: an account with no source proves nothing",
      "trust account: 1 problem(s): read the lines above",
    ],
    justified: false,
  });
  const declared = newLedger();
  source(declared, "src/types.ts");
  nothingToCheck(declared, "src/types.ts");
  assert.deepEqual(verdict(declared), { lines: ["trust account: justified"], justified: true });
});

test("a source no obligation came from, with no word that it holds none, is named and counted even when every obligation is covered", () => {
  const ledger = newLedger();
  source(ledger, "src/a.c");
  source(ledger, "src/b.c");
  obligation(ledger, "src/a.c", "defined", "add", "src/a.c:3");
  evidence(ledger, "defined", "add", "Func_add");
  assert.deepEqual(verdict(ledger), {
    lines: [
      "SKIPPED    src/b.c: no obligation was enumerated from it, and nothing says it holds none",
      "trust account: 1 problem(s): read the lines above",
    ],
    justified: false,
  });
});

test("an obligation with no evidence, or evidence of another kind, and evidence for nothing each get a line and count", () => {
  const ledger = newLedger();
  source(ledger, "src/clamp.ts");
  obligation(ledger, "src/clamp.ts", "proof", "clamp", "src/clamp.ts:4");
  obligation(ledger, "src/clamp.ts", "proof", "wrap", "src/clamp.ts:12");
  evidence(ledger, "refuted", "clamp", "lake build");
  evidence(ledger, "proof", "wrap", "PddKitAudit");
  assert.deepEqual(verdict(ledger), {
    lines: [
      "UNPROVED   src/clamp.ts:4  proof clamp: the tools' output holds no evidence for it",
      "STRAY      lake build  refuted clamp: evidence for nothing the account had to check",
      "trust account: 2 problem(s): read the lines above",
    ],
    justified: false,
  });
});

test("a problem, an unread record or a source read in part gives back its line and keeps a covered account from being justified", () => {
  const ledger = newLedger();
  source(ledger, "src/clamp.ts");
  obligation(ledger, "src/clamp.ts", "proof", "clamp", "src/clamp.ts:4");
  evidence(ledger, "proof", "clamp", "PddKitAudit");
  assert.equal(refusal(ledger, "ESCAPE     src/clamp.ts:6 admit"), "ESCAPE     src/clamp.ts:6 admit");
  assert.equal(unread(ledger, "nm -P lists a symbol of class ?"), "nm -P lists a symbol of class ?");
  assert.equal(incomplete(ledger, "PROBLEM    src/b.o can't be read"), "PROBLEM    src/b.o can't be read");
  assert.deepEqual(verdict(ledger), { lines: ["trust account: 3 problem(s): read the lines above"], justified: false });
});
