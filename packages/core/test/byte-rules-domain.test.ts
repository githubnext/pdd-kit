import assert from "node:assert/strict";
import { test } from "node:test";

import { blankBytes, textOfBytes, type ByteOffset } from "../src/tools/ast-grep.ts";
import { blankedBytes, byteWindow, type ByteRange } from "../src/tools/byte-rules.ts";

// The proofs of byte-rules.ts read every number as an integer, and Node reads it as a double. ast-grep.ts passes the
// rules only integers: a buffer's length, its bytes (0 to 255), and `Number` of a bigint offset, which is an integer
// even past 2 ** 53, where it is rounded. These tests run each contract, restated in JavaScript, on such integers in
// Node, and check that `byteWindow` takes the bytes `Buffer.subarray` takes, since `textOfBytes` reads through it.

const implies = (premise: boolean, conclusion: boolean) => !premise || conclusion;
const huge = Number(2n ** 60n);
const offsets = [0, -0, 1, 2, 3, 5, 9, 10, 11, 12, 255, -1, -2, -5, -10, -11, -255, huge, -huge, Number.MAX_SAFE_INTEGER + 2];

/** byteWindow's contract, clause by clause, as its //@ ensures state it. */
function windowClauses(length: number, start: number, end: number, from: number, to: number): boolean[] {
  return [
    0 <= from && from <= to && to <= length,
    implies(0 <= start && start <= length, from === start),
    implies(start > length, from === length),
    implies(start < 0 && length + start >= 0, from === length + start),
    implies(start < 0 && length + start < 0, from === 0),
    implies(0 <= end && end <= length && end >= from, to === end),
    implies(end > length, to === length),
    implies(end < 0 && length + end >= from, to === length + end),
    implies(0 <= end && end < from, to === from),
    implies(end < 0 && length + end < from, to === from),
  ];
}

test("byteWindow keeps its contract in Node and takes the bytes Buffer.subarray takes", () => {
  for (const length of [0, 1, 5, 10, 255]) {
    const buffer = Buffer.from(Array.from({ length }, (_, at) => at));
    for (const start of offsets) {
      for (const end of offsets) {
        const { from, to } = byteWindow(length, start, end);
        const inputs = `length ${length}, start ${start}, end ${end}`;
        windowClauses(length, start, end, from, to).forEach((holds, clause) => assert.ok(holds, `clause ${clause + 1}: ${inputs}`));
        assert.deepEqual([...buffer.subarray(from, to)], [...buffer.subarray(start, end)], inputs);
      }
    }
  }
});

/** blankedBytes's contract, index by index, as its //@ ensures state it. */
function blankedHolds(bytes: number[], ranges: ByteRange[], result: number[]): boolean {
  const inRange = (at: number) => ranges.some(range => range.start <= at && at < range.end);
  return result.length === bytes.length && bytes.every((byte, at) =>
    inRange(at) && byte !== 10 && byte !== 13 ? result[at] === 32 : result[at] === byte);
}

test("blankedBytes keeps its contract in Node on a file's UTF-8 bytes", () => {
  const bytes = [...Buffer.from("a\r\n/* é 𝔘 */\n\tb", "utf8")];
  const ends = [-huge, -3, -1, 0, 1, 4, 7, bytes.length - 1, bytes.length, bytes.length + 1, huge];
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
