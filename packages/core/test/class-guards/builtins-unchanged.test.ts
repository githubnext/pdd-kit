import assert from "node:assert/strict";
import { test } from "node:test";

import { Node, ts, type CallExpression } from "ts-morph";

import { guardRule, hit, plantedViolation, type GuardRule } from "./support/guard.ts";

/** The globals with no declaration of their own: TypeScript knows them by name. */
const undeclared = ["globalThis", "undefined", "NaN", "Infinity"];

/**
 * Whether identifier `name` is a global the runtime defines: one that only the standard library's declarations declare,
 * or, with `declarationFiles`, any declaration file (Node's `process`, `require` and `global` too). A local that only
 * shares the name is never one.
 */
function global(name: Node, declarationFiles: boolean): boolean {
  if (!Node.isIdentifier(name)) return false;
  const symbol = name.getSymbol();
  if (symbol === undefined) return false;
  const declarations = symbol.getDeclarations();
  if (declarations.length === 0) return undeclared.includes(name.getText());
  const program = name.getProject().getProgram().compilerObject;
  return declarations.every(declaration => {
    const file = declaration.getSourceFile();
    return program.isSourceFileDefaultLibrary(file.compilerNode) || (declarationFiles && file.isDeclarationFile());
  });
}

/** `node` without the parentheses, casts and non-null assertions around its value. */
function unwrapped(node: Node): Node {
  let at = node;
  while (Node.isParenthesizedExpression(at) || Node.isAsExpression(at) || Node.isTypeAssertion(at) || Node.isNonNullExpression(at) || Node.isSatisfiesExpression(at)) at = at.getExpression();
  return at;
}

/** The name a member chain starts from: `Array` for `Array.prototype.at`, `Math` for `(Math as any)["floor"]`. */
function root(node: Node): Node {
  let at = unwrapped(node);
  while (Node.isPropertyAccessExpression(at) || Node.isElementAccessExpression(at)) at = unwrapped(at.getExpression());
  return at;
}

/** Whether member chain `node` starts from a built-in: a standard-library global, or Node's `global`, which is the global object. */
const builtinMember = (node: Node) => {
  const start = root(node);
  return start !== unwrapped(node) && (global(start, false) || (Node.isIdentifier(start) && start.getText() === "global" && global(start, true)));
};

const assignments = new Set([ts.SyntaxKind.EqualsToken, ...Array.from({ length: ts.SyntaxKind.LastCompoundAssignment - ts.SyntaxKind.FirstCompoundAssignment + 1 }, (_, index) => ts.SyntaxKind.FirstCompoundAssignment + index)]);

/** What a write to `target` writes: `target` itself, or each place a destructuring assignment's pattern writes. */
function places(target: Node): Node[] {
  const at = unwrapped(target);
  if (Node.isArrayLiteralExpression(at)) return at.getElements().flatMap(element => places(Node.isSpreadElement(element) ? element.getExpression() : element));
  if (Node.isObjectLiteralExpression(at)) {
    return at.getProperties().flatMap(property => {
      if (Node.isPropertyAssignment(property)) return places(property.getInitializerOrThrow());
      if (Node.isShorthandPropertyAssignment(property)) return [property.getNameNode()];
      if (Node.isSpreadAssignment(property)) return places(property.getExpression());
      return [];
    });
  }
  if (Node.isBinaryExpression(at) && at.getOperatorToken().getKind() === ts.SyntaxKind.EqualsToken) return places(at.getLeft());
  return [at];
}

/** The places `node` writes: an assignment's target (compound ones and destructurings too), `++`, `--`, `delete`, or a for-of or for-in head. */
function written(node: Node): Node[] {
  if (Node.isBinaryExpression(node) && assignments.has(node.getOperatorToken().getKind())) return places(node.getLeft());
  if ((Node.isPrefixUnaryExpression(node) || Node.isPostfixUnaryExpression(node)) && [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(node.getOperatorToken())) return [node.getOperand()];
  if (Node.isDeleteExpression(node)) return [node.getExpression()];
  if ((Node.isForOfStatement(node) || Node.isForInStatement(node)) && !Node.isVariableDeclarationList(node.getInitializer())) return places(node.getInitializer());
  return [];
}

/** The reflective calls that define, write or delete a member of their first argument, or set its prototype. */
const reflectiveWriters: Record<string, readonly string[]> = {
  Object: ["defineProperty", "defineProperties", "assign", "setPrototypeOf"],
  Reflect: ["set", "defineProperty", "deleteProperty", "setPrototypeOf"],
};

/** Whether call `node` is `Object.defineProperty(…)` or another of `reflectiveWriters`, on the global `Object` or `Reflect`. */
function reflectiveWrite(node: CallExpression): boolean {
  const callee = unwrapped(node.getExpression());
  if (!Node.isPropertyAccessExpression(callee)) return false;
  const owner = unwrapped(callee.getExpression());
  return Node.isIdentifier(owner) && (reflectiveWriters[owner.getText()] ?? []).includes(callee.getName()) && global(owner, false);
}

/** Text that, run as code by a sloppy-mode function, hands back the global object. */
const returnsThis = /\breturn\s+this\s*;?\s*$/;

/**
 * BI-1: shipped code leaves the runtime's built-ins as they are, as ESLint's no-extend-native and no-global-assign
 * require. DC-1 already keeps out eval, the Function constructor and node:vm, as no-new-func does. LemmaScript's proofs
 * take the built-ins to be the standard ones, and the LemmaScript backend assumes that code outside a unit, which it
 * can't fully read, never replaces one (its ASSUMES line); this rule checks that assumption over pdd-kit's own code.
 */
const builtinsUnchanged: GuardRule = {
  id: "BI-1",
  why: "shipped code never changes a built-in: no write to a standard global's members or prototype, no assignment to a global, and no code text that returns the global object",
  fix: "keep the change in a module of its own: wrap the built-in in a function, or pass a replacement in as a parameter",
  find: project => project.getSourceFiles().flatMap(file => file.getDescendants().flatMap(node => {
    const found = written(node).flatMap(place => {
      if (Node.isIdentifier(place)) return global(place, true) ? [hit(node, `assigns the global ${place.getText()}`)] : [];
      return builtinMember(place) ? [hit(node, `writes a member of the built-in ${root(place).getText()}`)] : [];
    });
    if (Node.isCallExpression(node) && reflectiveWrite(node)) {
      const [target] = node.getArguments();
      if (target && (builtinMember(target) || global(unwrapped(target), true))) found.push(hit(node, `writes a member of the built-in ${root(target).getText()}`));
    }
    if ((Node.isStringLiteral(node) || Node.isNoSubstitutionTemplateLiteral(node)) && returnsThis.test(node.getLiteralText())) found.push(hit(node, "code text that returns the global object"));
    return found;
  })),
};

guardRule(builtinsUnchanged, new URL("./builtins-unchanged.allow.json", import.meta.url));

test("BI-1 finds writes to a built-in, assignments to a global, and code text returning this, and nothing that only shares a name", () => {
  const hits = plantedViolation(builtinsUnchanged, {
    "src/members.ts": [
      "Math.floor = Math.ceil;",
      "(Math as { max: unknown }).max += \"\";",
      "Object.prototype.toString = () => \"\";",
      "delete (JSON as { parse?: unknown }).parse;",
      "[Math.round] = [Math.trunc];",
      "globalThis.fetch = async () => new Response();",
      "global.setTimeout = global.setInterval;",
      "",
    ].join("\n"),
    "src/reflective.ts": [
      "Object.defineProperty(Array.prototype, \"last\", { value: 1 });",
      "Reflect.set(globalThis, \"Math\", {});",
      "Object.assign(Math, { floor: Math.ceil });",
      "",
    ].join("\n"),
    "src/globals.ts": "Math = {} as Math;\nundefined = 1 as never;\n",
    "src/text.ts": "export const code = \"return this\";\nexport const strict = `'use strict'; return this;`;\n",
    "types/node.d.ts": "declare var process: { env: Record<string, string | undefined>; exitCode?: number };\ndeclare var global: typeof globalThis;\n",
    "src/near-misses.ts": [
      "process.env.PDD_KIT_HOME = \"/tmp\";",
      "process.exitCode = 1;",
      "Object.assign(process.env, { HOME: \"/tmp\" });",
      "export function local(Math: { floor: number }, JSON: Record<string, number>): void {",
      "  Math.floor = 1;",
      "  JSON[\"parse\"] = 2;",
      "}",
      "const table: Record<string, number> = {};",
      "table.Math = 1;",
      "Object.defineProperty(table, \"x\", { value: 1 });",
      "Object.create(null).prototype = 1;",
      "export const read = Math.floor(1.5) + Array.prototype.length;",
      "export const sentence = \"the tool may return this value\";",
      "for (const name of Object.keys(table)) table[name] = 0;",
      "",
    ].join("\n"),
  }, 14);
  assert.deepEqual(hits.map(found => `${found.file}:${found.line}`).sort(), [
    "src/globals.ts:1", "src/globals.ts:2",
    ...[1, 2, 3, 4, 5, 6, 7].map(line => `src/members.ts:${line}`),
    ...[1, 2, 3].map(line => `src/reflective.ts:${line}`),
    "src/text.ts:1", "src/text.ts:2",
  ]);
});
