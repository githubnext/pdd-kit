import { test } from "node:test";

import { Node, ts, type Expression, type Project } from "ts-morph";

import { guardRule, hit, plantedViolation, type GuardRule } from "./support/guard.ts";

/**
 * Part of the lsc-fidelity class. LemmaScript's accessor check assumes that a write through a key it can't read, on a
 * value with no type, doesn't replace a built-in such as one of Math's members: `(x as any)[k].floor = f` with `k`
 * holding "Math". This rule makes that assumption hold in pdd-kit's own shipped code.
 */

const assignments = new Set([
  ts.SyntaxKind.EqualsToken,
  ts.SyntaxKind.PlusEqualsToken,
  ts.SyntaxKind.MinusEqualsToken,
  ts.SyntaxKind.AsteriskEqualsToken,
  ts.SyntaxKind.AsteriskAsteriskEqualsToken,
  ts.SyntaxKind.SlashEqualsToken,
  ts.SyntaxKind.PercentEqualsToken,
  ts.SyntaxKind.LessThanLessThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
  ts.SyntaxKind.AmpersandEqualsToken,
  ts.SyntaxKind.BarEqualsToken,
  ts.SyntaxKind.CaretEqualsToken,
  ts.SyntaxKind.AmpersandAmpersandEqualsToken,
  ts.SyntaxKind.BarBarEqualsToken,
  ts.SyntaxKind.QuestionQuestionEqualsToken,
]);

/** The expressions a write changes: an assignment's left side, or what `++` or `--` steps. */
function writeTargets(project: Project): Expression[] {
  return project.getSourceFiles().flatMap(file => file.getDescendants().flatMap(node => {
    if (Node.isBinaryExpression(node) && assignments.has(node.getOperatorToken().getKind())) return [node.getLeft()];
    if ((Node.isPrefixUnaryExpression(node) || Node.isPostfixUnaryExpression(node))
      && [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(node.getOperatorToken())) return [node.getOperand()];
    return [];
  }));
}

/** Whether `key` is a key the reader sees: a string, a number, or a template with nothing substituted. */
const literalKey = (key: Node) => Node.isStringLiteral(key) || Node.isNumericLiteral(key) || Node.isNoSubstitutionTemplateLiteral(key);

/** The element access in `target`'s chain whose key is computed and whose receiver has no type (any or unknown), if one. */
function untypedComputedAccess(target: Node): Node | undefined {
  for (let at: Node = target; ;) {
    if (Node.isParenthesizedExpression(at) || Node.isNonNullExpression(at) || Node.isAsExpression(at) || Node.isTypeAssertion(at)) at = at.getExpression();
    else if (Node.isPropertyAccessExpression(at)) at = at.getExpression();
    else if (Node.isElementAccessExpression(at)) {
      const key = at.getArgumentExpression();
      const receiver = at.getExpression().getType();
      if (key && !literalKey(key) && (receiver.isAny() || receiver.isUnknown())) return at;
      at = at.getExpression();
    } else return undefined;
  }
}

/** CK-1: no shipped code writes through a computed key on a value with no type. */
const computedKeyWrites: GuardRule = {
  id: "CK-1",
  why: "shipped code never writes through a computed key on a value with no type (any or unknown), so no such write can replace a built-in LemmaScript takes as given",
  fix: "give the value a type whose keys you name, such as a Record or a Map, or check the key against the names you mean to write before writing",
  find: project => writeTargets(project).flatMap(target => {
    const access = untypedComputedAccess(target);
    return access ? [hit(target.getParentOrThrow(), `through ${access.getText()}`)] : [];
  }),
};

guardRule(computedKeyWrites, new URL("./computed-key-writes.allow.json", import.meta.url));

test("CK-1 finds a write, plain or compound, through a computed key on a value with no type, in TypeScript or JavaScript, and leaves typed values, named keys and reads alone", () => {
  plantedViolation(computedKeyWrites, {
    "src/writes.ts": [
      "export function writes(x: object, k: string, value: () => number) {",
      "  (x as any)[k].floor = value;",
      "  const anyValue: any = JSON.parse('{}');",
      "  anyValue[k] = 1;",
      "  anyValue[k] += 1;",
      "  anyValue[k] ??= 2;",
      "  anyValue[k]++;",
      "  --anyValue[k].count;",
      "  const parsed = JSON.parse('{}');",
      "  parsed.rules[k] = 3;",
      "  const unknownValue: unknown = {};",
      "  (unknownValue as any)[`${k}!`] = 4;",
      "  (unknownValue as Record<string, unknown>)[k] = 5;",
      "}",
    ].join("\n"),
    "src/untyped.mjs": "export function set(target, key, value) { target[key] = value; }\n",
    "src/clean.ts": [
      "export function clean(k: string, i: number) {",
      "  const anyValue: any = {};",
      "  anyValue[\"floor\"] = 1;",
      "  anyValue[0] = 2;",
      "  anyValue.count = 3;",
      "  const counts: Record<string, number> = {};",
      "  counts[k] = 4;",
      "  const list: number[] = [];",
      "  list[i] = 5;",
      "  const read = anyValue[k];",
      "  const seen = new Map<string, number>();",
      "  seen.set(k, read);",
      "}",
    ].join("\n"),
  }, 9);
});
