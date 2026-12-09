import { test } from "node:test";
import assert from "node:assert/strict";

import { claimsTooMany, countProblem, fullRunProblem, tooManyTimeouts } from "../src/workflows/lib/score-rules.ts";
import { specQualityThresholds } from "../src/workflows/lib/spec-quality.ts";

// The score rules' proofs read every count as a whole number. The gate's counts are whole numbers from 0 to
// Number.MAX_SAFE_INTEGER: the report schema bounds each one so, and the rest are lengths of lists the gate counted. These
// tests check that the whole-number bars agree with the fractions specQualityThresholds publishes, which JavaScript
// compares in floating point.
const counts = [...Array(401).keys(), 1_000, 4_096, 65_535, 2 ** 31, 2 ** 40, Number.MAX_SAFE_INTEGER - 9];
const shares = (total: number) => [...new Set([0, 1, total >> 3, total / 10, total / 5, total / 2, total - 1, total].map(Math.floor).filter(part => part >= 0 && part <= total)), Math.floor(total / 10) + 1, Math.floor(total / 5) + 1, Math.floor(total / 2) + 1];

test("the timeout bar is more than a tenth, as specQualityThresholds.timeoutShare says, on every count", () => {
    for (const total of counts) {
        for (const timedOut of total <= 400 ? [...Array(total + 1).keys()] : shares(total)) {
            assert.equal(tooManyTimeouts(timedOut, total), timedOut > total * specQualityThresholds.timeoutShare, `${timedOut} of ${total}`);
        }
    }
});

test("the equivalence bar is more than a fifth, as specQualityThresholds.equivalentShare says, on every count", () => {
    for (const judged of counts) {
        for (const claimed of judged <= 400 ? [...Array(judged + 1).keys()] : shares(judged)) {
            assert.equal(claimsTooMany(claimed, judged), claimed > judged * specQualityThresholds.equivalentShare, `${claimed} of ${judged}`);
        }
    }
});

test("the unviable bar is more than half, as specQualityThresholds.unviableShare says, on every count", () => {
    for (const mutants of counts) {
        for (const unviable of mutants <= 400 ? [...Array(mutants + 1).keys()] : shares(mutants)) {
            const refused = countProblem(1, mutants, 1, unviable, 0) === "too-many-unviable";
            assert.equal(refused, unviable > mutants * specQualityThresholds.unviableShare, `${unviable} of ${mutants}`);
        }
    }
});

test("a count in a full-run message is written in plain decimal digits, as the proof's toString writes it, up to the largest safe integer", () => {
    for (const total of [0, 7, 1_000_000, 2 ** 40, Number.MAX_SAFE_INTEGER]) {
        assert.equal(fullRunProblem(false, false, "sample", total, total, total, 0, 0, total), total === 0 ? "" : `it reused ${String(BigInt(total))} outcomes from a cache, which only an iteration run reads; run mutate again without --sample or --budget`);
    }
});
