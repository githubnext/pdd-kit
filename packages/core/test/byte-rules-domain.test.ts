import assert from "node:assert/strict";
import { test } from "node:test";

import { blankBytes, textOfBytes, type ByteOffset } from "../src/tools/ast-grep.ts";
import { blankedBytes, byteWindow, compareBytes, type ByteRange } from "../src/tools/byte-rules.ts";

// The proofs of byte-rules.ts read every number and bigint as an integer. byteWindow and compareBytes take bigints,
// which Node reads exactly as Lean does. blankedBytes takes numbers: ast-grep.ts hands it a buffer's bytes (0 to 255)
// and `Number` of each range's bigint offsets. That is an integer, rounded past 2 ** 53, or ±Infinity from 2 ** 1024 on,
// which Lean has no integer for, so the contracts are checked on it here, in Node only. `Number` of a bigint is never
// NaN or a fraction, so the rule is never given one. These tests run each contract, restated in JavaScript, in Node on
// such values, and check that the window textOfBytes reads is the one `Buffer.subarray` took from the same offsets
// before byteWindow. blankBytes keeps the text's byte count only when each range starts and ends between characters,
// as the native search's matches do.

const implies = (premise: boolean, conclusion: boolean) => !premise || conclusion;
const huge = 2n ** 60n;
const offsets = [0n, 1n, 2n, 3n, 5n, 9n, 10n, 11n, 12n, 255n, -1n, -2n, -5n, -10n, -11n, -255n, huge, -huge, 2n ** 53n + 1n];

/** byteWindow's contract, clause by clause, as its //@ ensures state it, after the bounds byteWindow_inside_buffer proves. */
function windowClauses(length: bigint, start: bigint, end: bigint, from: bigint, to: bigint): boolean[] {
  return [
    0n <= from && from <= to && to <= length,
    implies(0n <= start && start <= length, from === start),
    implies(start > length, from === length),
    implies(start < 0n && length + start >= 0n, from === length + start),
    implies(start < 0n && length + start < 0n, from === 0n),
    implies(0n <= end && end <= length && end >= from, to === end),
    implies(end > length, to === length),
    implies(end < 0n && length + end >= from, to === length + end),
    implies(0n <= end && end < from, to === from),
    implies(end < 0n && length + end < from, to === from),
  ];
}

test("byteWindow keeps its contract and takes the bytes Buffer.subarray took from the same offsets", () => {
  for (const length of [0, 1, 5, 10, 255]) {
    const buffer = Buffer.from(Array.from({ length }, (_, at) => at));
    for (const start of offsets) {
      for (const end of offsets) {
        const { from, to } = byteWindow(BigInt(length), start, end);
        const inputs = `length ${length}, start ${start}, end ${end}`;
        windowClauses(BigInt(length), start, end, from, to).forEach((holds, clause) => assert.ok(holds, `clause ${clause + 1}: ${inputs}`));
        assert.deepEqual([...buffer.subarray(Number(from), Number(to))], [...buffer.subarray(Number(start), Number(end))], inputs);
      }
    }
  }
});

test("compareBytes keeps its contract in Node on bigint offsets, past 2 ** 53 included", () => {
  for (const a of offsets) {
    for (const b of offsets) {
      const order = compareBytes(a, b);
      assert.ok(implies(a < b, order === -1) && implies(a === b, order === 0) && implies(a > b, order === 1), `${a} ${b}`);
    }
  }
  assert.equal(compareBytes(2n ** 53n + 1n, 2n ** 53n), 1);
});

/** blankedBytes's contract, index by index, as its //@ ensures state it. */
function blankedHolds(bytes: number[], ranges: ByteRange[], result: number[]): boolean {
  const inRange = (at: number) => ranges.some(range => range.start <= at && at < range.end);
  return result.length === bytes.length && bytes.every((byte, at) =>
    inRange(at) && byte !== 10 && byte !== 13 ? result[at] === 32 : result[at] === byte);
}

test("blankedBytes keeps its contract in Node on a file's UTF-8 bytes", () => {
  const bytes = [...Buffer.from("a\r\n/* é 𝔘 */\n\tb", "utf8")];
  const ends = [-(2n ** 1024n), -huge, -(2n ** 53n) - 1n, -3n, -1n, 0n, 1n, 4n, 7n, 2n ** 53n - 1n, 2n ** 53n + 1n, huge, 2n ** 1024n].map(Number)
    .concat([bytes.length - 1, bytes.length, bytes.length + 1]);
  assert.ok(ends.every(end => Number.isInteger(end) || Math.abs(end) === Infinity));
  for (const start of ends) {
    for (const end of ends) {
      for (const ranges of [[{ start, end }], [{ start, end }, { start: 2, end: 6 }], [{ start: 5, end: 9 }, { start, end }]]) {
        assert.ok(blankedHolds(bytes, ranges, blankedBytes(bytes, ranges)), JSON.stringify(ranges));
      }
    }
  }
  assert.ok(blankedHolds(bytes, [], blankedBytes(bytes, [])));
});

const offset = (count: number) => BigInt(count) as ByteOffset;

test("textOfBytes reads a string's or a byte view's UTF-8 bytes, from a start up to an end or the last byte", () => {
  assert.equal(textOfBytes("héllo", offset(1), offset(3)), "é");
  assert.equal(textOfBytes("héllo", offset(3)), "llo");
  assert.equal(textOfBytes("héllo", offset(3), offset(200)), "llo");
  const file = new Uint8Array([...Buffer.from("xx𝔘yy", "utf8")]).subarray(2);
  assert.equal(textOfBytes(file, offset(0), offset(4)), "𝔘");
  assert.equal(textOfBytes(file, offset(4)), "yy");
});

test("blankBytes keeps every byte's offset and every line break of the text", () => {
  const text = "é/* ü\r\n𝔘 */x";
  const blanked = blankBytes(text, [[offset(2), offset(16)]]);
  assert.equal(Buffer.byteLength(blanked, "utf8"), Buffer.byteLength(text, "utf8"));
  assert.equal(blanked, "é     \r\n       x");
  assert.equal(textOfBytes(blanked, offset(16)), "x");
});

test("blankBytes blanks a range that crosses from one 1 MiB chunk to the next, keeping its line break and the bytes after it", () => {
  const before = "a".repeat(2 ** 20 - 2);
  const blanked = blankBytes(`${before}/*é\n*/b`, [[offset(2 ** 20 - 2), offset(2 ** 20 + 5)]]);
  assert.equal(blanked, `${before}    \n  b`);
  assert.equal(blankBytes(`${before}/*é\n*/b`, []), `${before}/*é\n*/b`);
});

test("blankBytes decodes the bytes left of a character a range splits as U+FFFD, so only whole characters keep offsets", () => {
  assert.equal(blankBytes("éX", [[offset(0), offset(1)]]), " \uFFFDX");
  assert.equal(blankBytes("éX", [[offset(0), offset(2)]]), "  X");
});
