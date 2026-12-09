/**
 * Class guard: a trust account says `trust account: justified` only on positive evidence for every obligation, never
 * because it noticed nothing wrong. Every account records what it had to check and what the tools' output shows in a
 * ledger (packages/core/src/backends/trust-kit/ledger.ts), and the ledger's verdict, proved in ledger-rules.ts, makes
 * the last line. These rules keep that door the only one. They follow each name to the declaration it resolves to, so an
 * alias, a namespace import or a method reached through any binding counts as what it is.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { Node, type SourceFile, type Symbol as MorphSymbol } from "ts-morph";

import { guardRule, hit, plantedViolation, type GuardRule, type Hit } from "./support/guard.ts";

const allowlist = new URL("./trust-verdict.allow.json", import.meta.url);

const isLedgerDoor = (file: SourceFile) => file.getFilePath().endsWith("/backends/trust-kit/ledger.ts");
const isLedgerRules = (file: SourceFile) => file.getFilePath().endsWith("/backends/trust-kit/ledger-rules.ts");
/** Where trust accounts and the mutation scorer live: the backends, and the workflows' library. */
const inAccounts = (file: SourceFile) => /\/(?:backends|workflows\/lib)\//.test(file.getFilePath());
const isReader = (file: SourceFile) => /\/readers\/[^/]+$/.test(file.getFilePath());

/** The text of a string or template literal, `${…}` standing for each substitution; undefined for any other node. */
function literalText(node: Node): string | undefined {
  if (Node.isStringLiteral(node) || Node.isNoSubstitutionTemplateLiteral(node)) return node.getLiteralText();
  if (Node.isTemplateExpression(node)) return [node.getHead().compilerNode.text, ...node.getTemplateSpans().map(span => `\${…}${span.getLiteral().compilerNode.text}`)].join("");
  return undefined;
}

/** The symbol a name resolves to, through any import or re-export alias. */
function resolved(node: Node): MorphSymbol | undefined {
  const symbol = node.getSymbol();
  return symbol?.isAlias() ? symbol.getAliasedSymbol() : symbol;
}

/** Whether `symbol` is declared in a file `where` accepts, under one of `names` when they are given. */
const declaredIn = (symbol: MorphSymbol | undefined, where: (file: SourceFile) => boolean, names?: readonly string[]) =>
  symbol !== undefined && (names === undefined || names.includes(symbol.getName())) && symbol.getDeclarations().some(declaration => where(declaration.getSourceFile()));

/**
 * Each use in `file`, outside its imports and exports, of a name that resolves, through any binding, to a declaration
 * `where` accepts, under one of `names`: never the module itself, which a namespace import names.
 */
const references = (file: SourceFile, where: (file: SourceFile) => boolean, names?: readonly string[]) =>
  file.getDescendants().filter(node => {
    if (!Node.isIdentifier(node) || node.getFirstAncestor(up => Node.isImportDeclaration(up) || Node.isExportDeclaration(up))) return false;
    const symbol = resolved(node);
    return declaredIn(symbol, where, names) && !symbol!.getDeclarations().some(declaration => Node.isSourceFile(declaration));
  });

/** Whether `symbol` is a function that gives back records and unread: declared as one, or as a variable holding one. */
const returnsUnread = (symbol: MorphSymbol | undefined) => !!symbol?.getDeclarations().some(declaration => {
  const function_ = Node.isVariableDeclaration(declaration) ? declaration.getInitializer() : declaration;
  return (Node.isFunctionDeclaration(function_) || Node.isArrowFunction(function_) || Node.isFunctionExpression(function_)) && function_.getReturnType().getProperty("unread") !== undefined;
});

/** The expression a name is called through: the property access it ends, or the name itself. */
const calleeOf = (name: Node) => {
  const parent = name.getParent();
  return Node.isPropertyAccessExpression(parent) && parent.getNameNode() === name ? parent : name;
};

const verdictLine = /(?:^|\n)trust account\b/;

/** TV-1: the last line of an account is made only by the ledger's verdict. */
const verdictText: GuardRule = {
  id: "TV-1",
  why: "a trust account's last line, `trust account: …`, is made only by the ledger's verdict, which says justified only on evidence for every obligation",
  fix: "record the account's obligations, evidence and problems in a ledger (packages/core/src/backends/trust-kit/ledger.ts) and print the lines its verdict gives back",
  find: project => project.getSourceFiles().filter(file => !isLedgerDoor(file)).flatMap(file => file.getDescendants().filter(node => {
    const text = literalText(node);
    return text !== undefined && verdictLine.test(text);
  }).map(node => hit(node))),
};

/** TV-2: no account decides a verdict of its own, and only the door uses the proved decision. */
const verdictDoor: GuardRule = {
  id: "TV-2",
  why: "only the ledger's verdict decides an account, and only packages/core/src/backends/trust-kit/ledger.ts uses the proved decision in ledger-rules.ts, so no account counts its own problems into a verdict or judges facts it gathered itself",
  fix: "fill a TrustLedger (source, obligation, evidence, refusal, unread, incomplete, records, nothingToCheck) and print what its verdict() gives back",
  find: project => project.getSourceFiles().filter(file => !isLedgerDoor(file) && !isLedgerRules(file)).flatMap(file => {
    const found: Hit[] = [];
    for (const node of file.getDescendants()) {
      if (!inAccounts(file)) continue;
      const named = Node.isFunctionDeclaration(node) || Node.isMethodDeclaration(node) || Node.isVariableDeclaration(node) || Node.isPropertyAssignment(node) ? node : undefined;
      const declared = Node.isVariableDeclaration(named) || Node.isPropertyAssignment(named) ? named.getInitializer() : named;
      if (named?.getName() === "verdict" && (Node.isFunctionDeclaration(declared) || Node.isMethodDeclaration(declared) || Node.isArrowFunction(declared) || Node.isFunctionExpression(declared))) {
        found.push(hit(named.getNameNode() ?? named, "a verdict of its own"));
      }
      if (Node.isCallExpression(node)) {
        const callee = node.getExpression();
        const target = resolved(Node.isPropertyAccessExpression(callee) ? callee.getNameNode() : callee);
        if (target?.getName() === "verdict" && !declaredIn(target, isLedgerDoor)) found.push(hit(node, "a verdict other than the ledger's"));
      }
    }
    for (const node of references(file, isLedgerRules)) found.push(hit(node, "the proved decision used outside the door"));
    return found;
  }),
};

/** TV-3: every record a tool-output reader couldn't read reaches the ledger as unread. */
const readerUnread: GuardRule = {
  id: "TV-3",
  why: "every record a tool-output reader (readers/) couldn't read reaches the ledger as unread, one line each, never dropped, counted or folded into another reason",
  fix: "hand the reader's result straight to the ledger, `ledger.records(read(...), subject, lines)`, which records each unread line and gives back the records",
  find: project => project.getSourceFiles().filter(file => !isReader(file)).flatMap(file => references(file, isReader).filter(name => returnsUnread(resolved(name))).flatMap(name => {
    const callee = calleeOf(name);
    const call = callee.getParent();
    if (!Node.isCallExpression(call) || call.getExpression() !== callee) return [hit(callee, "a reader used as a value")];
    const through = call.getParent();
    const intoRecords = Node.isCallExpression(through) && through.getArguments()[0] === call && Node.isPropertyAccessExpression(through.getExpression())
      && declaredIn(resolved((through.getExpression() as import("ts-morph").PropertyAccessExpression).getNameNode()), isLedgerDoor, ["records"]);
    return intoRecords ? [] : [hit(call, "its unread doesn't go straight to the ledger")];
  })),
};

/**
 * The obligation sources: the only functions that say what an account must check, or that it read every input and
 * found nothing to check. Each is a helper of its backend, with tests for each clause. A backend's move to the ledger
 * adds its own, as `{ file, symbol }`, the file from the repository's root.
 */
const obligationSources: readonly { file: string; symbol: string }[] = [];

/** TV-4: obligations are enumerated only by the named obligation sources. */
function obligationSource(sources: readonly { file: string; symbol: string }[]): GuardRule {
  return {
    id: "TV-4",
    why: "an account's obligations, and the word that there are none, come only from its backend's named obligation source, so no account can check less than its sources hold",
    fix: "enumerate the obligations in the backend's obligation source, listed in packages/core/test/class-guards/trust-verdict.test.ts, and use the ledger's obligation and nothingToCheck only there",
    find: project => project.getSourceFiles().filter(file => !isLedgerDoor(file)).flatMap(file => references(file, isLedgerDoor, ["obligation", "nothingToCheck"]).map(node => hit(node)))
      .filter(found => !sources.some(source => source.file === found.file && source.symbol === found.symbol)),
  };
}

guardRule(verdictText, allowlist);
guardRule(verdictDoor, allowlist);
guardRule(readerUnread, allowlist);
guardRule(obligationSource(obligationSources), allowlist);

/** The ledger's real door and rules, planted beside each rule's planted violations, where they must add no hit. */
const ledger = {
  "src/backends/trust-kit/ledger.ts": readFileSync(new URL("../../src/backends/trust-kit/ledger.ts", import.meta.url), "utf8"),
  "src/backends/trust-kit/ledger-rules.ts": readFileSync(new URL("../../src/backends/trust-kit/ledger-rules.ts", import.meta.url), "utf8"),
};

test("TV-1 finds every literal that makes a `trust account` line outside the door, and no mention of one inside a sentence", () => {
  plantedViolation(verdictText, {
    ...ledger,
    "src/backends/x/trust.ts": [
      "export const pass = () => \"trust account: justified\";",
      "export const fail = (n: number) => `trust account: ${n} problem(s)`;",
      "export const split = () => \"trust account\" + \": justified\";",
      "export const shown = (n: number) => `checked ${n}\\ntrust account: justified`;",
      "export const told = \"Trust gate passed (`trust account: justified`).\";",
    ].join("\n"),
  }, 4);
});

test("TV-2 finds a verdict of an account's own, a call to one, and the proved decision used outside the door, however it is imported", () => {
  const hits = plantedViolation(verdictDoor, {
    ...ledger,
    "src/backends/x/trust.ts": [
      "import { TrustLedger } from \"../trust-kit/ledger.ts\";",
      "import * as rules from \"../trust-kit/ledger-rules.ts\";",
      "export const verdict = (problems: number) => problems === 0;",
      "export const decide = (problems: number) => verdict(problems);",
      "export function account(): boolean {",
      "  const ledger = new TrustLedger();",
      "  ledger.source(\"a.ts\");",
      "  const facts = { sources: [\"a.ts\"], empty: [\"a.ts\"], obligations: [], evidence: [], refusals: [], unread: [], incomplete: [] };",
      "  const typed: rules.Ledger = facts;",
      "  return ledger.verdict().justified && rules.justified(typed);",
      "}",
    ].join("\n"),
  }, 4);
  assert.deepEqual(hits.map(found => found.detail), ["a verdict of its own", "a verdict other than the ledger's", "the proved decision used outside the door", "the proved decision used outside the door"]);
});

test("TV-3 finds a reader's result that doesn't go straight to the ledger, and such a reader used as a value, and passes one that does or a reader that gives back no unread", () => {
  plantedViolation(readerUnread, {
    ...ledger,
    "src/readers/depfile.ts": "export function readDepfile(text: string): { records: string[]; unread: string[] } {\n  return { records: text.split(\" \"), unread: [] };\n}\nexport const isRule = (line: string): boolean => line.endsWith(\":\");\n",
    "src/backends/x/trust.ts": [
      "import { TrustLedger } from \"../trust-kit/ledger.ts\";",
      "import * as readers from \"../../readers/depfile.ts\";",
      "import { isRule, readDepfile as read } from \"../../readers/depfile.ts\";",
      "export function account(text: string): string[] {",
      "  const ledger = new TrustLedger();",
      "  const lines: string[] = [];",
      "  const files = ledger.records(read(text), \"a.d\", lines);",
      "  const more = ledger.records(readers.readDepfile(text), \"b.d\", lines);",
      "  const kept = read(text);",
      "  for (const line of kept.unread) lines.push(ledger.unread(line));",
      "  const reader = readers.readDepfile;",
      "  if (isRule(text) || [text].some(isRule)) lines.push(text);",
      "  lines.push(...read(text).records, ...files, ...more, ...reader(text).records);",
      "  return lines;",
      "}",
    ].join("\n"),
  }, 3);
});

test("TV-4 finds obligations enumerated, or none declared, outside the named obligation sources, through any binding", () => {
  const files = {
    ...ledger,
    "src/backends/x/trust.ts": [
      "import { TrustLedger } from \"../trust-kit/ledger.ts\";",
      "export function functionsToProve(ledger: TrustLedger, names: string[]): void {",
      "  for (const name of names) ledger.obligation(\"a.ts\", \"proof\", name, \"a.ts\");",
      "  if (!names.length) ledger.nothingToCheck(\"a.ts\");",
      "}",
      "export function account(): TrustLedger {",
      "  const ledger = new TrustLedger();",
      "  ledger.source(\"a.ts\");",
      "  functionsToProve(ledger, [\"f\"]);",
      "  ledger.obligation(\"a.ts\", \"proof\", \"g\", \"a.ts\");",
      "  const declare = ledger.nothingToCheck.bind(ledger);",
      "  declare(\"a.ts\");",
      "  return ledger;",
      "}",
    ].join("\n"),
  };
  plantedViolation(obligationSource([]), files, 4);
  const hits = plantedViolation(obligationSource([{ file: "src/backends/x/trust.ts", symbol: "functionsToProve" }]), files, 2);
  assert.deepEqual(hits.map(found => found.symbol), ["account", "account"]);
});
