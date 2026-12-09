import assert from "node:assert/strict";
import { test } from "node:test";

import { Node, Project, SyntaxKind, type SourceFile } from "ts-morph";

import { callsTo, checkAllowlist, guardMessage, hit, plantedViolation, repositoryRoot, type GuardRule, type Hit } from "./support/guard.ts";

/**
 * The hermetic-tests class: a test waits for what it expects by the event or state that shows it happened, never for a
 * set time, so a slow machine makes it slower, never wrong. tests/support/eventually.ts is the one place that pauses.
 */
const eventuallyModule = /(^|\/)tests?\/support\/eventually\.ts$/;
const inEventually = (file: SourceFile) => eventuallyModule.test(file.getFilePath().split("\\").join("/"));
const timerCallees = new Set(["setTimeout", "globalThis.setTimeout"]);
const clockCalls = new Set(["Date.now", "performance.now", "process.hrtime", "process.hrtime.bigint"]);

/** Whether `node` calls the function named `name`, or is a function that does. */
const callsName = (node: Node, name: string) =>
  (Node.isIdentifier(node) && node.getText() === name)
  || ((Node.isArrowFunction(node) || Node.isFunctionExpression(node)) && node.getDescendantsOfKind(SyntaxKind.CallExpression).some(call => call.getExpression().getText() === name));

/** HT-1: a promise a timer settles, or timers/promises' setTimeout, used to wait a set time before looking again. */
const sleepWaits: GuardRule = {
  id: "HT-1",
  why: "a test waits for the event or state it expects, never for a set time, so a slow machine can't fail it",
  fix: "wait with tests/support/eventually.ts (eventually, untilEvent, untilExit, untilFile) on the test's t.signal, or hold the step the test is racing until the test has seen what it needs; fake timers (t.mock.timers) are fine",
  find: project => project.getSourceFiles().filter(file => !inEventually(file)).flatMap(file => {
    const found: Hit[] = [];
    for (const created of file.getDescendantsOfKind(SyntaxKind.NewExpression)) {
      if (created.getExpression().getText() !== "Promise") continue;
      const [executor] = created.getArguments();
      if (!executor || !(Node.isArrowFunction(executor) || Node.isFunctionExpression(executor))) continue;
      const settle = executor.getParameters()[0]?.getName();
      if (!settle) continue;
      const timed = executor.getDescendantsOfKind(SyntaxKind.CallExpression).some(call => {
        const [callback] = call.getArguments();
        return timerCallees.has(call.getExpression().getText()) && !!callback && callsName(callback, settle);
      });
      if (timed) found.push(hit(created));
    }
    return found;
  }).concat(callsTo(project, ["node:timers/promises", "timers/promises"], ["setTimeout"])
    .filter(call => !inEventually(call.getSourceFile()))
    .map(call => hit(call))),
};

/** Whether `node` subtracts from, or from, a reading of the clock: Date.now(), performance.now() or process.hrtime. */
const clockDifference = (node: Node) =>
  Node.isBinaryExpression(node) && node.getOperatorToken().getKind() === SyntaxKind.MinusToken
  && [node.getLeft(), node.getRight()].some(side => [side, ...side.getDescendants()].some(part => Node.isCallExpression(part) && clockCalls.has(part.getExpression().getText())));

/** HT-2: an assertion on how much wall-clock time passed. */
const elapsedAsserted: GuardRule = {
  id: "HT-2",
  why: "a test never asserts how long something took by the wall clock, which a loaded machine stretches",
  fix: "assert the order of events or the state reached instead, or measure with fake timers (t.mock.timers); a limit on time belongs to the runner's per-test timeout",
  find: project => project.getSourceFiles().flatMap(file => file.getDescendantsOfKind(SyntaxKind.CallExpression).filter(call => {
    const callee = call.getExpression().getText();
    if (callee !== "assert" && !callee.startsWith("assert.")) return false;
    const scope = call.getFirstAncestor(node => Node.isFunctionLikeDeclaration(node)) ?? file;
    const differences = new Set(scope.getDescendantsOfKind(SyntaxKind.VariableDeclaration)
      .filter(variable => { const value = variable.getInitializer(); return !!value && [value, ...value.getDescendants()].some(clockDifference); })
      .map(variable => variable.getName()));
    return call.getArguments().some(argument => [argument, ...argument.getDescendants()].some(part => clockDifference(part) || (Node.isIdentifier(part) && differences.has(part.getText()))));
  }).map(call => hit(call))),
};

/** HT-4: a write to a child's stdin with no 'error' listener on it, which throws EPIPE once the child has gone. */
const unguardedStdin: GuardRule = {
  id: "HT-4",
  why: "a test that writes to a child's stdin listens for the pipe's 'error', so a child that has already exited can't crash the test with EPIPE",
  fix: "add child.stdin.on(\"error\", …) before writing, or hand the input with spawn's input option or execFile's input",
  find: project => project.getSourceFiles().flatMap(file => file.getDescendantsOfKind(SyntaxKind.CallExpression).filter(call => {
    const callee = call.getExpression();
    if (!Node.isPropertyAccessExpression(callee) || !["write", "end"].includes(callee.getName())) return false;
    if (callee.getName() === "end" && call.getArguments().length === 0) return false;
    const stdin = callee.getExpression();
    if (!Node.isPropertyAccessExpression(stdin) || stdin.getName() !== "stdin") return false;
    const child = stdin.getExpression().getText().replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    const scope = call.getFirstAncestor(node => Node.isFunctionLikeDeclaration(node)) ?? file;
    return !new RegExp(`${child}\\.stdin\\??\\.(on|once|addListener)\\(\\s*["'\`]error["'\`]`).test(scope.getText());
  }).map(call => hit(call))),
};

/** The test sources the rules read: every test file and test helper, without fixtures. */
let tests: Project | undefined;
function testSources(): Project {
  if (tests) return tests;
  const project = new Project({ tsConfigFilePath: `${repositoryRoot}/tsconfig.json`, skipAddingFilesFromTsConfig: true, compilerOptions: { allowJs: true, checkJs: false, noEmit: true } });
  for (const pattern of ["tests/**/*.ts", "src/**/*.test.ts", "packages/*/test/**/*.ts", "packages/*/src/**/*.test.ts", "apps/*/test/**/*.ts"]) project.addSourceFilesAtPaths(`${repositoryRoot}/${pattern}`);
  for (const file of project.getSourceFiles()) if (/\/fixtures\/|\/node_modules\//.test(file.getFilePath())) project.removeSourceFile(file);
  return (tests = project);
}

const allowlist = new URL("./hermetic-tests.allow.json", import.meta.url);
for (const rule of [sleepWaits, elapsedAsserted, unguardedStdin]) {
  test(`class guard ${rule.id}: ${rule.why}`, t => {
    const hits = rule.find(testSources());
    const { problems, allowed } = checkAllowlist(rule.id, hits, allowlist);
    t.diagnostic(`${rule.id}: ${hits.length} hit(s) in the test sources, ${allowed} allowed`);
    assert.equal(problems.length, 0, guardMessage(rule, problems, allowlist));
  });
}

test("HT-1 finds a promise a timer settles and timers/promises' setTimeout, and not eventually.ts or a timer that settles nothing", () => {
  plantedViolation(sleepWaits, {
    "tests/waits.test.ts": [
      "await new Promise(resolve => setTimeout(resolve, 50));",
      "await new Promise(r => globalThis.setTimeout(() => r(undefined), 5));",
      "export const sleep = (ms: number) => new Promise<void>(function (done) { setTimeout(done, ms); });",
    ].join("\n"),
    "tests/promises.test.ts": 'import { setTimeout as delay } from "node:timers/promises";\nawait delay(10);\n',
    "tests/support/eventually.ts": 'import { setTimeout as pause } from "node:timers/promises";\nexport const wait = () => pause(1);\nexport const tick = () => new Promise(resolve => setTimeout(resolve, 1));\n',
    "tests/clean.test.ts": "const timer = setTimeout(() => {}, 10);\nclearTimeout(timer);\nawait new Promise(resolve => setImmediate(resolve));\n",
  }, 4);
});

test("HT-2 finds an assertion on a wall-clock difference, inline or through a variable, and not one on a count", () => {
  plantedViolation(elapsedAsserted, {
    "tests/elapsed.test.ts": [
      'import assert from "node:assert/strict";',
      "const started = Date.now();",
      "assert.ok(Date.now() - started < 500);",
      "function measure() { const begin = performance.now(); const took = performance.now() - begin; assert(took < 100); }",
      "assert.equal([1, 2].length - 1, 1);",
    ].join("\n"),
  }, 2);
});

test("HT-4 finds a stdin write with no 'error' listener on that child, and not one with a listener or a bare end()", () => {
  plantedViolation(unguardedStdin, {
    "tests/stdin.test.ts": [
      'import { spawn } from "node:child_process";',
      'function bare() { const child = spawn("cat"); child.stdin.write("x"); child.stdin.end("y"); }',
      'function guarded() { const child = spawn("cat"); child.stdin.on("error", () => {}); child.stdin.write("x"); }',
      'function closed() { const child = spawn("cat"); child.stdin?.end(); }',
    ].join("\n"),
  }, 2);
});
