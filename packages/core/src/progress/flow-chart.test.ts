import assert from "node:assert/strict";
import { test } from "node:test";
import { spotBoxRowIsARow, spotChartFitsThree, spotCutFitsWidth, spotDoneMarkInAscii, spotEmptyChart, spotFoldLabel, spotHalfOfFive, spotJumpFromReviewersAnswersNo, spotJumpFromSecurityIsEdit, spotJumpTime, spotJumpWithoutTimeInAscii, spotMarkIsTheBoxs, spotNowMark, spotNowNameBold, spotOneBoxSameRows, spotPutAtEnd, spotPutOverIsLeftOut, spotQuestionInAngles, spotQuestionName, spotSelectedJump, spotSelectedName, spotStepInSquareBrackets, spotStoppedMarkInAscii, spotToDoMark, spotToDoNameDim, spotTwoBoxesInOrder } from "./flow-chart.ts";

test("spotCutFitsWidth", () => assert.equal(spotCutFitsWidth(), 5));
test("spotPutOverIsLeftOut", () => assert.equal(spotPutOverIsLeftOut(), 1));
test("spotPutAtEnd", () => assert.equal(spotPutAtEnd(), 8));
test("spotHalfOfFive", () => assert.equal(spotHalfOfFive(), 2));
test("spotOneBoxSameRows", () => assert.equal(spotOneBoxSameRows(), true));
test("spotBoxRowIsARow", () => assert.equal(spotBoxRowIsARow(), true));
test("spotTwoBoxesInOrder", () => assert.equal(spotTwoBoxesInOrder(), true));
test("spotChartFitsThree", () => assert.equal(spotChartFitsThree(), 3));
test("spotQuestionInAngles", () => assert.equal(spotQuestionInAngles(), "< "));
test("spotStepInSquareBrackets", () => assert.equal(spotStepInSquareBrackets(), "[ "));
test("spotDoneMarkInAscii", () => assert.equal(spotDoneMarkInAscii(), "[x]"));
test("spotNowMark", () => assert.equal(spotNowMark(), "●"));
test("spotToDoMark", () => assert.equal(spotToDoMark(), "○"));
test("spotStoppedMarkInAscii", () => assert.equal(spotStoppedMarkInAscii(), "[!]"));
test("spotMarkIsTheBoxs", () => assert.equal(spotMarkIsTheBoxs(), 4));
test("spotQuestionName", () => assert.equal(spotQuestionName(), "security?"));
test("spotSelectedName", () => assert.equal(spotSelectedName(), "selected"));
test("spotNowNameBold", () => assert.equal(spotNowNameBold(), "strong"));
test("spotToDoNameDim", () => assert.equal(spotToDoNameDim(), "muted"));
test("spotJumpFromReviewersAnswersNo", () => assert.equal(spotJumpFromReviewersAnswersNo(), " no: "));
test("spotJumpFromSecurityIsEdit", () => assert.equal(spotJumpFromSecurityIsEdit(), " edit: "));
test("spotJumpTime", () => assert.equal(spotJumpTime(), "↩ 14:02"));
test("spotJumpWithoutTimeInAscii", () => assert.equal(spotJumpWithoutTimeInAscii(), "<-"));
test("spotSelectedJump", () => assert.equal(spotSelectedJump(), "selected"));
test("spotFoldLabel", () => assert.equal(spotFoldLabel(), "+2 earlier"));
test("spotEmptyChart", () => assert.equal(spotEmptyChart(), 0));

// pdd_refute: cut_row_runs_past_the_width
//@ skip
//@ ensures \result > 5
export function refuteCutFitsWidth(): number {
  return spotCutFitsWidth();
}

// pdd_refute: part_drawn_over_another
//@ skip
//@ ensures \result === 2
export function refutePutOverIsLeftOut(): number {
  return spotPutOverIsLeftOut();
}

// pdd_refute: row_ends_before_its_last_part
//@ skip
//@ ensures \result === 7
export function refutePutAtEnd(): number {
  return spotPutAtEnd();
}

// pdd_refute: half_rounds_up
//@ skip
//@ ensures \result === 3
export function refuteHalfOfFive(): number {
  return spotHalfOfFive();
}

// pdd_refute: ascii_draws_other_rows
//@ skip
//@ ensures \result === false
export function refuteOneBoxSameRows(): boolean {
  return spotOneBoxSameRows();
}

// pdd_refute: boxes_out_of_order
//@ skip
//@ ensures \result === false
export function refuteTwoBoxesInOrder(): boolean {
  return spotTwoBoxesInOrder();
}

// pdd_refute: chart_row_past_three_columns
//@ skip
//@ ensures \result > 3
export function refuteChartFitsThree(): number {
  return spotChartFitsThree();
}

// pdd_refute: question_drawn_as_a_step
//@ skip
//@ ensures \result === "[ "
export function refuteQuestionInAngles(): string {
  return spotQuestionInAngles();
}

// pdd_refute: step_drawn_as_a_question
//@ skip
//@ ensures \result === "< "
export function refuteStepInSquareBrackets(): string {
  return spotStepInSquareBrackets();
}

// pdd_refute: done_marked_as_unicode_in_ascii
//@ skip
//@ ensures \result === "✓"
export function refuteDoneMarkInAscii(): string {
  return spotDoneMarkInAscii();
}

// pdd_refute: now_marked_as_to_do
//@ skip
//@ ensures \result === "○"
export function refuteNowMark(): string {
  return spotNowMark();
}

// pdd_refute: to_do_marked_as_now
//@ skip
//@ ensures \result === "●"
export function refuteToDoMark(): string {
  return spotToDoMark();
}

// pdd_refute: stopped_marked_as_done
//@ skip
//@ ensures \result === "[x]"
export function refuteStoppedMarkInAscii(): string {
  return spotStoppedMarkInAscii();
}

// pdd_refute: mark_of_another_box
//@ skip
//@ ensures \result === 3
export function refuteMarkIsTheBoxs(): number {
  return spotMarkIsTheBoxs();
}

// pdd_refute: question_named_without_its_question_mark
//@ skip
//@ ensures \result === "security"
export function refuteQuestionName(): string {
  return spotQuestionName();
}

// pdd_refute: selection_not_shown
//@ skip
//@ ensures \result === ""
export function refuteSelectedName(): string {
  return spotSelectedName();
}

// pdd_refute: now_name_shown_as_selected
//@ skip
//@ ensures \result === "selected"
export function refuteNowNameBold(): string {
  return spotNowNameBold();
}

// pdd_refute: to_do_name_in_normal_ink
//@ skip
//@ ensures \result === ""
export function refuteToDoNameDim(): string {
  return spotToDoNameDim();
}

// pdd_refute: reviewers_jump_is_an_edit
//@ skip
//@ ensures \result === " edit: "
export function refuteJumpFromReviewersAnswersNo(): string {
  return spotJumpFromReviewersAnswersNo();
}

// pdd_refute: security_jump_answers_no
//@ skip
//@ ensures \result === " no: "
export function refuteJumpFromSecurityIsEdit(): string {
  return spotJumpFromSecurityIsEdit();
}

// pdd_refute: jump_time_dropped
//@ skip
//@ ensures \result === "↩"
export function refuteJumpTime(): string {
  return spotJumpTime();
}

// pdd_refute: ascii_jump_keeps_the_unicode_arrow
//@ skip
//@ ensures \result === "↩"
export function refuteJumpWithoutTimeInAscii(): string {
  return spotJumpWithoutTimeInAscii();
}

// pdd_refute: selected_jump_not_shown
//@ skip
//@ ensures \result === "done"
export function refuteSelectedJump(): string {
  return spotSelectedJump();
}

// pdd_refute: fold_miscounted
//@ skip
//@ ensures \result === "+3 earlier"
export function refuteFoldLabel(): string {
  return spotFoldLabel();
}

// pdd_refute: empty_chart_draws_a_box
//@ skip
//@ ensures \result === 1
export function refuteEmptyChart(): number {
  return spotEmptyChart();
}

// pdd_refute: box_row_past_the_last_row
//@ skip
//@ ensures \result === false
export function refuteBoxRowIsARow(): boolean {
  return spotBoxRowIsARow();
}
