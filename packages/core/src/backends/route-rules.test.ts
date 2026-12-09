import { test } from "node:test";
import assert from "node:assert/strict";
import { afterAnswer, firstRoute, type Action, type Route, type SubjectOrNone } from "./route-rules.ts";

// Note: lsc reads a type that only an imported function's parameters name as opaque, and writes a record's field types after the record, so the test module declares them.
//@ declare-type SubjectOrNone = "protocol" | "state-machine" | "pure-function" | "stateful-or-async" | "none"
//@ declare-type Via = "plan" | "unit-setting" | "subject-model" | "language-setting" | "language-default" | "no-language-model" | "none"
//@ declare-type Action = "accept" | "stop" | "trusted" | "repeat" | "model" | "fallback"

// pdd_spot: the plan's backend wins over the unit's setting, the protocol's model and the language's backends.
//@ ensures \result === "verus"
export function spotPlanWins(): string {
  const subject: SubjectOrNone = "protocol";
  return firstRoute(true, "verus", true, "lemmascript", subject, true, "pulse-c", true, "lemmascript").backend;
}
test("spotPlanWins", () => assert.equal(spotPlanWins(), "verus"));

// pdd_refute: unit_setting_beats_plan
//@ skip
//@ ensures \result === "lemmascript"
export function refutePlanWins(): string {
  const subject: SubjectOrNone = "protocol";
  return firstRoute(true, "verus", true, "lemmascript", subject, true, "pulse-c", true, "lemmascript").backend;
}

// pdd_spot: with no plan backend, the project's setting for the unit wins over the protocol's model.
//@ ensures \result === "lemmascript"
export function spotUnitSettingNext(): string {
  const subject: SubjectOrNone = "protocol";
  return firstRoute(false, "", true, "lemmascript", subject, true, "pulse-c", true, "verus").backend;
}
test("spotUnitSettingNext", () => assert.equal(spotUnitSettingNext(), "lemmascript"));

// pdd_refute: protocol_beats_unit_setting
//@ skip
//@ ensures \result === "tla"
export function refuteUnitSettingNext(): string {
  const subject: SubjectOrNone = "protocol";
  return firstRoute(false, "", true, "lemmascript", subject, true, "pulse-c", true, "verus").backend;
}

// pdd_spot: the project's setting for the unit refuses it, and resolution stops although a fallback is named.
//@ ensures \result === "stop"
export function spotExplicitRefusalStops(): Action {
  const route: Route = { backend: "lemmascript", via: "unit-setting", model: "" };
  return afterAnswer(route, false, true, true, "tla", ["lemmascript"]).action;
}
test("spotExplicitRefusalStops", () => assert.equal(spotExplicitRefusalStops(), "stop"));

// pdd_refute: explicit_refusal_falls_back
//@ skip
//@ ensures \result === "fallback"
export function refuteExplicitRefusalStops(): Action {
  const route: Route = { backend: "lemmascript", via: "unit-setting", model: "" };
  return afterAnswer(route, false, true, true, "tla", ["lemmascript"]).action;
}

// pdd_spot: a protocol goes to TLA+ although the project's setting for its language names LemmaScript.
//@ ensures \result === "tla"
export function spotProtocolGoesToTla(): string {
  const subject: SubjectOrNone = "protocol";
  return firstRoute(false, "", false, "", subject, true, "lemmascript", true, "lemmascript").backend;
}
test("spotProtocolGoesToTla", () => assert.equal(spotProtocolGoesToTla(), "tla"));

// pdd_refute: language_setting_beats_protocol
//@ skip
//@ ensures \result === "lemmascript"
export function refuteProtocolGoesToTla(): string {
  const subject: SubjectOrNone = "protocol";
  return firstRoute(false, "", false, "", subject, true, "lemmascript", true, "lemmascript").backend;
}

// pdd_spot: a state machine in TypeScript goes to LemmaScript, its language's default, first.
//@ ensures \result === "lemmascript"
export function spotStateMachineLanguageFirst(): string {
  const subject: SubjectOrNone = "state-machine";
  return firstRoute(false, "", false, "", subject, false, "", true, "lemmascript").backend;
}
test("spotStateMachineLanguageFirst", () => assert.equal(spotStateMachineLanguageFirst(), "lemmascript"));

// pdd_refute: state_machine_skips_its_language
//@ skip
//@ ensures \result === "tla"
export function refuteStateMachineLanguageFirst(): string {
  const subject: SubjectOrNone = "state-machine";
  return firstRoute(false, "", false, "", subject, false, "", true, "lemmascript").backend;
}

// pdd_spot: the state machine's route keeps TLA+ as the model its subject names.
//@ ensures \result === "tla"
export function spotStateMachineKeepsModel(): string {
  const subject: SubjectOrNone = "state-machine";
  return firstRoute(false, "", false, "", subject, false, "", true, "lemmascript").model;
}
test("spotStateMachineKeepsModel", () => assert.equal(spotStateMachineKeepsModel(), "tla"));

// pdd_spot: when LemmaScript refuses the state machine, TLA+ is asked next, although LemmaScript names no fallback.
//@ ensures \result === "tla"
export function spotRefusedStateMachineGoesToTla(): string {
  const route: Route = { backend: "lemmascript", via: "language-default", model: "tla" };
  return afterAnswer(route, false, true, false, "", ["lemmascript"]).backend;
}
test("spotRefusedStateMachineGoesToTla", () => assert.equal(spotRefusedStateMachineGoesToTla(), "tla"));

// pdd_refute: refused_state_machine_becomes_trusted
//@ skip
//@ ensures \result === ""
export function refuteRefusedStateMachineGoesToTla(): string {
  const route: Route = { backend: "lemmascript", via: "language-default", model: "tla" };
  return afterAnswer(route, false, true, false, "", ["lemmascript"]).backend;
}

// pdd_spot: a state machine in a language no backend verifies in place goes straight to TLA+.
//@ ensures \result === "tla"
export function spotStateMachineWithoutLanguage(): string {
  const subject: SubjectOrNone = "state-machine";
  return firstRoute(false, "", false, "", subject, false, "", false, "").backend;
}
test("spotStateMachineWithoutLanguage", () => assert.equal(spotStateMachineWithoutLanguage(), "tla"));

// pdd_spot: stateful code in a language no backend verifies in place gets no backend: it stays a trusted boundary.
//@ ensures \result === ""
export function spotNoBackendStaysTrusted(): string {
  const subject: SubjectOrNone = "stateful-or-async";
  return firstRoute(false, "", false, "", subject, false, "", false, "").backend;
}
test("spotNoBackendStaysTrusted", () => assert.equal(spotNoBackendStaysTrusted(), ""));

// pdd_refute: stateful_code_goes_to_tla
//@ skip
//@ ensures \result === "tla"
export function refuteNoBackendStaysTrusted(): string {
  const subject: SubjectOrNone = "stateful-or-async";
  return firstRoute(false, "", false, "", subject, false, "", false, "").backend;
}

// pdd_spot: the language's default refuses stateful code and names no fallback, so the unit stays a trusted boundary.
//@ ensures \result === "trusted"
export function spotRefusalWithoutFallbackStaysTrusted(): Action {
  const route: Route = { backend: "lemmascript", via: "language-default", model: "" };
  return afterAnswer(route, false, true, false, "", ["lemmascript"]).action;
}
test("spotRefusalWithoutFallbackStaysTrusted", () => assert.equal(spotRefusalWithoutFallbackStaysTrusted(), "trusted"));

// pdd_refute: refusal_without_fallback_asks_another
//@ skip
//@ ensures \result === "fallback"
export function refuteRefusalWithoutFallbackStaysTrusted(): Action {
  const route: Route = { backend: "lemmascript", via: "language-default", model: "" };
  return afterAnswer(route, false, true, false, "", ["lemmascript"]).action;
}

// pdd_spot: a fallback that already refused the unit is named, not asked again.
//@ ensures \result === "repeat"
export function spotTriedFallbackRepeats(): Action {
  const route: Route = { backend: "verus", via: "language-default", model: "" };
  return afterAnswer(route, false, false, true, "verus", ["verus", "lemmascript"]).action;
}
test("spotTriedFallbackRepeats", () => assert.equal(spotTriedFallbackRepeats(), "repeat"));

// pdd_spot: on a later answer the repeated backend is the fallback, although the route's model was tried too.
//@ ensures \result === "lemmascript"
export function spotRepeatNamesTheFallback(): string {
  const route: Route = { backend: "verus", via: "language-default", model: "tla" };
  return afterAnswer(route, false, false, true, "lemmascript", ["verus", "tla", "lemmascript"]).backend;
}
test("spotRepeatNamesTheFallback", () => assert.equal(spotRepeatNamesTheFallback(), "lemmascript"));

// pdd_refute: repeat_names_the_model_on_a_later_answer
//@ skip
//@ ensures \result === "tla"
export function refuteRepeatNamesTheFallback(): string {
  const route: Route = { backend: "verus", via: "language-default", model: "tla" };
  return afterAnswer(route, false, false, true, "lemmascript", ["verus", "tla", "lemmascript"]).backend;
}

// pdd_spot: a backend that takes the unit is kept, even an explicit choice.
//@ ensures \result === "accept"
export function spotTakenIsKept(): Action {
  const route: Route = { backend: "verus", via: "plan", model: "" };
  return afterAnswer(route, true, true, false, "", ["verus"]).action;
}
test("spotTakenIsKept", () => assert.equal(spotTakenIsKept(), "accept"));
