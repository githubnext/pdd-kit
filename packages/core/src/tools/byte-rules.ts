/**
 * The rules `ast-grep.ts` applies to a file's UTF-8 bytes, which the native search counts its offsets in: which bytes an
 * offset pair names, which bytes blanking turns into spaces, and how two offsets order. Byte values are the integers 0 to
 * 255 a `Uint8Array` holds, and offsets are the integers the native search reports; turning text into bytes and back is
 * `Buffer`'s, in the caller.
 */

/** A run of a file's bytes, from byte `start` up to but not including byte `end`. */
export interface ByteRange {
  start: number;
  end: number;
}

/** The bytes `subarray(start, end)` of a buffer `length` bytes long takes: from byte `from` up to byte `to`. */
export interface ByteWindow {
  from: number;
  to: number;
}

//@ pure
function windowIndex(offset: number, length: number): number {
  if (offset < 0) return length + offset < 0 ? 0 : length + offset;
  return offset > length ? length : offset;
}

/**
 * The bytes a buffer `length` bytes long gives for `subarray(start, end)`: an offset counts from the start, or from the
 * end when it is negative, and is cut to the buffer, and a window that would end before it starts is empty.
 */
export function byteWindow(length: number, start: number, end: number): ByteWindow {
  //@ requires length >= 0
  // The byte window takes the bytes from the start offset up to the end offset, cut to the file, and no bytes when the end comes before the start
  //@ ensures 0 <= \result.from && \result.from <= \result.to && \result.to <= length
  //@ ensures 0 <= start && start <= length ==> \result.from === start
  //@ ensures start > length ==> \result.from === length
  //@ ensures start < 0 && length + start >= 0 ==> \result.from === length + start
  //@ ensures start < 0 && length + start < 0 ==> \result.from === 0
  //@ ensures 0 <= end && end <= length && end >= \result.from ==> \result.to === end
  //@ ensures end > length ==> \result.to === length
  //@ ensures end < 0 && length + end >= \result.from ==> \result.to === length + end
  //@ ensures 0 <= end && end < \result.from ==> \result.to === \result.from
  //@ ensures end < 0 && length + end < \result.from ==> \result.to === \result.from
  const first = windowIndex(start, length);
  const last = windowIndex(end, length);
  return { from: first, to: last < first ? first : last };
}

/**
 * `bytes` with each byte inside one of `ranges` made a space, 32, unless it is a line feed, 10, or a carriage return,
 * 13: every other byte stays where it was, so offsets that named bytes of `bytes` name the same bytes of the result.
 */
export function blankedBytes(bytes: number[], ranges: ByteRange[]): number[] {
  // Blanking makes each byte inside a given range a space unless it is a line feed or carriage return, and keeps every other byte and the byte count as they were
  //@ ensures \result.length === bytes.length
  //@ ensures forall(i: nat, i < bytes.length && exists(k: nat, k < ranges.length && ranges[k].start <= i && i < ranges[k].end) && bytes[i] !== 10 && bytes[i] !== 13 ==> \result[i] === 32)
  //@ ensures forall(i: nat, i < bytes.length && !(exists(k: nat, k < ranges.length && ranges[k].start <= i && i < ranges[k].end) && bytes[i] !== 10 && bytes[i] !== 13) ==> \result[i] === bytes[i])
  //@ type next nat
  //@ type step nat
  const out: number[] = [...bytes];
  let next = 0;
  while (next < ranges.length) {
    //@ invariant next <= ranges.length
    //@ invariant out.length === bytes.length
    //@ invariant forall(i: nat, i < bytes.length && exists(k: nat, k < next && ranges[k].start <= i && i < ranges[k].end) && bytes[i] !== 10 && bytes[i] !== 13 ==> out[i] === 32)
    //@ invariant forall(i: nat, i < bytes.length && !(exists(k: nat, k < next && ranges[k].start <= i && i < ranges[k].end) && bytes[i] !== 10 && bytes[i] !== 13) ==> out[i] === bytes[i])
    //@ decreases ranges.length - next
    const range = ranges[next]!;
    const first = range.start < 0 ? 0 : range.start;
    let step = 0;
    while (first + step < range.end && first + step < out.length) {
      //@ invariant first + step <= range.end || step === 0
      //@ invariant out.length === bytes.length
      //@ invariant forall(i: nat, i < bytes.length && (exists(k: nat, k < next && ranges[k].start <= i && i < ranges[k].end) || (range.start <= i && i < first + step)) && bytes[i] !== 10 && bytes[i] !== 13 ==> out[i] === 32)
      //@ invariant forall(i: nat, i < bytes.length && !((exists(k: nat, k < next && ranges[k].start <= i && i < ranges[k].end) || (range.start <= i && i < first + step)) && bytes[i] !== 10 && bytes[i] !== 13) ==> out[i] === bytes[i])
      //@ decreases out.length - step
      const at = first + step;
      if (bytes[at] !== 10 && bytes[at] !== 13) out[at] = 32;
      step = step + 1;
    }
    next = next + 1;
  }
  return out;
}

/** How two byte offsets order, as a sort's comparator wants: -1, 0 or 1. */
export function compareBytes(a: bigint, b: bigint): number {
  // The byte comparator returns -1 when the first offset is smaller, 0 when the two are equal, and 1 when the first is larger
  //@ ensures a < b ==> \result === -1
  //@ ensures a === b ==> \result === 0
  //@ ensures a > b ==> \result === 1
  return a < b ? -1 : a > b ? 1 : 0;
}
