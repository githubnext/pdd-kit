import { test } from "node:test";
import assert from "node:assert/strict";

import {
  spotBlockCommentClosesAtItsFirstClose,
  spotEscapedQuoteStaysInTheString,
  spotLineCommentStopsAtLineEnd,
  spotSingleQuotedStringIsOneSpan,
  spotSpecLineHidesItsMarker,
  spotSpecLineIsSpecToItsEnd,
  spotTripleQuotedStringRunsToItsClose,
} from "./mask-rules.ts";

// The spot functions sit in mask-rules.ts, beside the helpers maskSpans' contract names: lsc writes an imported
// function's contract into this module without those helpers, so it can't build here. Each refuted spot below claims a
// wrong answer from a spot function's proved contract, and must not prove.

test("spotLineCommentStopsAtLineEnd", () => assert.equal(spotLineCommentStopsAtLineEnd(), 4));
test("spotSpecLineHidesItsMarker", () => assert.equal(spotSpecLineHidesItsMarker(), 3));
test("spotSpecLineIsSpecToItsEnd", () => assert.equal(spotSpecLineIsSpecToItsEnd(), 4));
test("spotSingleQuotedStringIsOneSpan", () => assert.equal(spotSingleQuotedStringIsOneSpan(), 1));
test("spotEscapedQuoteStaysInTheString", () => assert.equal(spotEscapedQuoteStaysInTheString(), 4));
test("spotBlockCommentClosesAtItsFirstClose", () => assert.equal(spotBlockCommentClosesAtItsFirstClose(), 6));
test("spotTripleQuotedStringRunsToItsClose", () => assert.equal(spotTripleQuotedStringRunsToItsClose(), 7));

// pdd_refute: line_comment_runs_to_the_end
//@ skip
//@ ensures \result === 6
export function refuteLineCommentRunsToTheEnd(): number {
  return spotLineCommentStopsAtLineEnd();
}

// pdd_refute: spec_line_hidden_whole
//@ skip
//@ ensures \result === 4
export function refuteSpecLineHiddenWhole(): number {
  return spotSpecLineHidesItsMarker();
}

// pdd_refute: spec_line_spec_past_its_end
//@ skip
//@ ensures \result === 6
export function refuteSpecLineSpecPastItsEnd(): number {
  return spotSpecLineIsSpecToItsEnd();
}

// pdd_refute: double_quote_opens_inside_single_quotes
//@ skip
//@ ensures \result === 2
export function refuteDoubleQuoteOpensInsideSingleQuotes(): number {
  return spotSingleQuotedStringIsOneSpan();
}

// pdd_refute: escaped_quote_closes_the_string
//@ skip
//@ ensures \result === 3
export function refuteEscapedQuoteClosesTheString(): number {
  return spotEscapedQuoteStaysInTheString();
}

// pdd_refute: c_like_block_comments_nest
//@ skip
//@ ensures \result === 8
export function refuteCLikeBlockCommentsNest(): number {
  return spotBlockCommentClosesAtItsFirstClose();
}

// pdd_refute: hash_in_triple_quotes_opens_a_comment
//@ skip
//@ ensures \result === 3
export function refuteHashInTripleQuotesOpensAComment(): number {
  return spotTripleQuotedStringRunsToItsClose();
}
