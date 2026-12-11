import { test } from "node:test";
import assert from "node:assert/strict";

import { spotDotParenIsNoComment, spotLineCommentKeepsLineFeed, spotNestedCommentMarks, spotStringHidesComment, spotUnclosedCommentToEnd } from "./fstar-lexer-rules.ts";

// The examples sit in fstar-lexer-rules.ts, beside the rules their contracts name. Each refuted example below claims a
// wrong answer from an example's proved contract, and must not prove. The Node check of the rules against the lexer
// before them is in test/fstar-lexer-rules-domain.test.ts.

// pdd_refute: inner_close_ends_comment
//@ skip
//@ ensures \result === "######ci"
export function refuteInnerCloseEndsComment(): string {
  return spotNestedCommentMarks();
}

// pdd_refute: string_opens_comment
//@ skip
//@ ensures \result === "s#####"
export function refuteStringOpensComment(): string {
  return spotStringHidesComment();
}

// pdd_refute: line_comment_eats_line_feed
//@ skip
//@ ensures \result === "i####i"
export function refuteLineCommentEatsLineFeed(): string {
  return spotLineCommentKeepsLineFeed();
}

// pdd_refute: dot_paren_star_is_comment
//@ skip
//@ ensures \result === "ic###"
export function refuteDotParenStarIsComment(): string {
  return spotDotParenIsNoComment();
}

// pdd_refute: unclosed_comment_ends_at_line
//@ skip
//@ ensures \result === "i ####iiiiiii"
export function refuteUnclosedCommentEndsEarly(): string {
  return spotUnclosedCommentToEnd();
}

test("spotNestedCommentMarks", () => assert.equal(spotNestedCommentMarks(), "########i"));
test("spotStringHidesComment", () => assert.equal(spotStringHidesComment(), "s***-i"));
test("spotLineCommentKeepsLineFeed", () => assert.equal(spotLineCommentKeepsLineFeed(), "i### i"));
test("spotDotParenIsNoComment", () => assert.equal(spotDotParenIsNoComment(), "ic-oi"));
test("spotUnclosedCommentToEnd", () => assert.equal(spotUnclosedCommentToEnd(), "i ###########"));
