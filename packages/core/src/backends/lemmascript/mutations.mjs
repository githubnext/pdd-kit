// Finds where a LemmaScript file changes an array or object that lsc's Lean doesn't follow the change to, and where it
// calls a function the check can't read. Takes the TypeScript compiler API lsc carries (`ts`), a program and one of its
// source files; mutations.ts runs it and words each problem.

/** The methods that change their receiver: Array's, Map's and Set's mutators, whatever the receiver's type says. */
export const mutators = ["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "add", "delete", "clear"];
/** The mutators whose result is their receiver itself, so a fresh name's change through one of them must discard it. */
export const returnsReceiver = ["sort", "reverse", "fill", "copyWithin", "set", "add"];
/** The methods that read their receiver and return nothing that holds it: a fresh name stays unshared through them. */
export const nonAliasing = ["includes", "indexOf", "lastIndexOf", "join", "at", "slice", "concat", "flat", "with", "toSorted", "toReversed", "get", "has"];
/** The array, map and set methods that hand their receiver to a callback or return a live view of it: admitted as calls, they share a fresh name. */
export const sharing = ["map", "filter", "forEach", "reduce", "reduceRight", "every", "some", "find", "findIndex", "findLast", "findLastIndex", "flatMap", "keys", "values", "entries"];
/** The constructors a `new` may call: the standard library's collections and errors, which change nothing that exists. */
const constructors = ["Map", "Set", "Array", "Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError", "EvalError", "URIError", "AggregateError"];
/** The standard library's collection types, by the name of their declaration. */
const collections = ["Array", "ReadonlyArray", "Map", "ReadonlyMap", "Set", "ReadonlySet"];

const wrapper = (ts, node) => ts.isParenthesizedExpression(node) || ts.isNonNullExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || (ts.isSatisfiesExpression?.(node) ?? false);
const skipWrappers = (ts, node) => {
  let at = node;
  while (wrapper(ts, at)) at = at.expression;
  return at;
};
const outerWrapper = (ts, node) => {
  let at = node;
  while (at.parent && wrapper(ts, at.parent)) at = at.parent;
  return at;
};
const functionOf = (ts, node) => {
  for (let at = node.parent; at; at = at.parent) if (ts.isFunctionLike(at) && at.body) return at;
  return undefined;
};
const within = (inner, outer) => {
  for (let at = inner; at; at = at.parent) if (at === outer) return true;
  return false;
};
const nameOf = (ts, fn) => {
  if (fn.name && ts.isIdentifier(fn.name)) return fn.name.text;
  if (fn.parent && ts.isVariableDeclaration(fn.parent) && ts.isIdentifier(fn.parent.name)) return fn.parent.name.text;
  return "a function";
};
const isLoop = (ts, node) => ts.isForStatement(node) || ts.isForInStatement(node) || ts.isForOfStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node);

/**
 * The problems in `source`, a file of `program`, read with `ts`: each change to an array or object lsc's Lean doesn't
 * follow, and each call to a function the check can't read, as `{ line, function, rule, name?, kind?, detail, by? }`.
 * `files` holds the unit's files by the program's names for them, the ones the check reads; `lines`, the lines of the
 * functions lsc extracts from this file (or undefined to read every function), leaves out a function lsc doesn't
 * translate, such as a node:test callback in a SPOT file; `externs`, the names this file's `//@ extern` lines name.
 *
 * - A change (a property or element write, a compound assignment, `++`/`--`, `delete`, a destructuring or for-in/of
 *   target, a call of a method in `mutators`) is admitted only straight into a fresh name: one bound in its function by
 *   `const` or `let` to an object or array literal or the standard library's `new Map`/`Set`/`Array`. The result of a
 *   method in `returnsReceiver` must be discarded, the change mustn't sit in a for-of or for-in over that name, and no
 *   use that shares the name can run before it: one that ends first, sits inside it, shares a loop with it that the
 *   name's binding is outside, or sits in a nested function. A use shares the name unless it reads a property or
 *   element, is a change admitted here, calls a method in `nonAliasing`, is a for-of's iterable, a spread, or a bare
 *   `return name;`.
 * - A call (a tagged template too) is admitted only to a function declared, or a `const` bound to an arrow or function
 *   expression, in a function this check reads or at the top of another of the unit's files; a name or dotted name in
 *   `externs`, the ones an `//@ extern` names, which are trusted; `Math.*`, `Array.isArray`, `String.fromCharCode`; a method of a string, number,
 *   boolean or bigint; or a method in `mutators`, `nonAliasing` or `sharing` of a standard-library array, map or set.
 *   A `new` only of a standard-library collection or error. A standard-library call is handed functions only as an
 *   arrow or function expression written in place or the name of a function admitted above. Anything else is refused.
 */
export function mutationProblems(ts, program, source, files, lines = undefined, externs = new Set()) {
  const checker = program.getTypeChecker();
  const found = [];
  const lineOf = node => source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1;
  const library = declaration => program.isSourceFileDefaultLibrary(declaration.getSourceFile());
  const fromLibrary = symbol => (symbol?.declarations ?? []).length > 0 && symbol.declarations.every(library);
  const resolved = symbol => symbol && (symbol.flags & ts.SymbolFlags.Alias) ? checker.getAliasedSymbol(symbol) : symbol;
  const report = (node, fn, rule, fields) => found.push({ line: lineOf(node), function: nameOf(ts, fn), rule, ...fields });
  const text = node => node.getText(source).replace(/\s+/g, " ");

  // The functions lsc translates: each outermost function whose line, or its statement's, is one lsc extracts.
  const outermost = [];
  const visitTop = node => {
    if (ts.isFunctionLike(node) && node.body && !functionOf(ts, node)) {
      const statement = node.parent && ts.isVariableDeclaration(node.parent) ? node.parent.parent?.parent : undefined;
      if (lines === undefined || lines.has(lineOf(node)) || (statement && lines.has(lineOf(statement)))) outermost.push(node);
      return;
    }
    ts.forEachChild(node, visitTop);
  };
  visitTop(source);
  const checked = new Set(outermost);
  const readFunction = fn => {
    for (let at = fn; at; at = at.parent) if (checked.has(at)) return true;
    return false;
  };
  /** Whether `fn`, a function with a body, is one this check reads: in this file, one of `outermost` or inside one; in another of the unit's files, at its top. */
  const read = fn => fn.getSourceFile() === source ? readFunction(fn) : files.has(fn.getSourceFile().fileName) && !functionOf(ts, fn);
  /** Whether every declaration of `symbol` is a function this check reads; an overload's signature counts for nothing. */
  const readable = symbol => {
    const verdicts = (resolved(symbol)?.declarations ?? []).map(declaration => {
      if (ts.isFunctionDeclaration(declaration)) {
        if (declaration.body) return read(declaration);
        const ambient = (declaration.modifiers ?? []).some(modifier => modifier.kind === ts.SyntaxKind.DeclareKeyword);
        return ambient ? false : undefined;
      }
      if (ts.isVariableDeclaration(declaration) && declaration.initializer && ts.isVariableDeclarationList(declaration.parent) && (declaration.parent.flags & ts.NodeFlags.Const)) {
        const value = skipWrappers(ts, declaration.initializer);
        return (ts.isArrowFunction(value) || ts.isFunctionExpression(value)) && read(value);
      }
      return false;
    }).filter(verdict => verdict !== undefined);
    return verdicts.length > 0 && verdicts.every(Boolean);
  };

  /** The assignment, update, delete or loop that writes the field `access` names, at any depth of destructuring; else undefined. */
  const writes = access => {
    const assignment = node => ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
    let place = outerWrapper(ts, access);
    const at = place.parent;
    if (at && (((ts.isPrefixUnaryExpression(at) || ts.isPostfixUnaryExpression(at)) && (at.operator === ts.SyntaxKind.PlusPlusToken || at.operator === ts.SyntaxKind.MinusMinusToken)) || ts.isDeleteExpression(at))) return at;
    for (let parent = place.parent; parent; place = parent, parent = parent.parent) {
      if (assignment(parent) && parent.left === place) return parent;
      if ((ts.isForOfStatement(parent) || ts.isForInStatement(parent)) && parent.initializer === place) return parent;
      const pattern = ts.isArrayLiteralExpression(parent) || ts.isObjectLiteralExpression(parent) || ts.isSpreadElement(parent) || ts.isSpreadAssignment(parent)
        || ts.isShorthandPropertyAssignment(parent) || (ts.isPropertyAssignment(parent) && parent.initializer === place) || ts.isParenthesizedExpression(parent);
      if (!pattern) return undefined;
    }
    return undefined;
  };
  /** Whether a loop of `fn` that doesn't hold `binding` holds both `a` and `b`, so its back edge runs one before the other on the same object. */
  const sharedLoop = (a, b, fn, binding) => {
    for (let at = a.parent; at && at !== fn; at = at.parent) if (isLoop(ts, at) && within(b, at) && !within(binding, at)) return true;
    return false;
  };
  const methodName = callee => ts.isPropertyAccessExpression(callee) ? callee.name.text : undefined;

  // Fresh names: a const or let bound to an object or array literal, or to the standard library's new Map, Set or Array.
  const fresh = new Map();
  for (const top of outermost) {
    const visit = node => {
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer && ts.isVariableDeclarationList(node.parent) && (node.parent.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const))) {
        const value = skipWrappers(ts, node.initializer);
        const made = ts.isObjectLiteralExpression(value) || ts.isArrayLiteralExpression(value)
          || (ts.isNewExpression(value) && ts.isIdentifier(value.expression) && ["Map", "Set", "Array"].includes(value.expression.text) && fromLibrary(checker.getSymbolAtLocation(value.expression)));
        const loop = node.parent.parent && (ts.isForOfStatement(node.parent.parent) || ts.isForInStatement(node.parent.parent));
        if (made && !loop) fresh.set(checker.getSymbolAtLocation(node.name), { declaration: node, fn: functionOf(ts, node), shares: [], changes: [], walks: [] });
      }
      ts.forEachChild(node, visit);
    };
    visit(top);
  }

  // Every use of each fresh name, sorted into the changes it takes, the uses that share it and the loops that walk it.
  const changeOf = use => {
    const outer = outerWrapper(ts, use);
    const parent = outer.parent;
    if (!parent || !(ts.isPropertyAccessExpression(parent) || ts.isElementAccessExpression(parent)) || parent.expression !== outer) return undefined;
    const written = writes(parent);
    if (written) return { node: written, target: parent, resultUsed: false };
    const place = outerWrapper(ts, parent);
    if (place.parent && ts.isCallExpression(place.parent) && place.parent.expression === place && mutators.includes(methodName(parent))) {
      const call = place.parent;
      return { node: call, target: call, resultUsed: returnsReceiver.includes(methodName(parent)) && !(call.parent && ts.isExpressionStatement(call.parent)) };
    }
    return undefined;
  };
  for (const top of outermost) {
    const visit = node => {
      if (ts.isIdentifier(node)) {
        const symbol = node.parent && ts.isShorthandPropertyAssignment(node.parent) && node.parent.name === node ? checker.getShorthandAssignmentValueSymbol(node.parent) : checker.getSymbolAtLocation(node);
        const name = symbol && fresh.get(symbol);
        if (name && node !== name.declaration.name) {
          const outer = outerWrapper(ts, node);
          const parent = outer.parent;
          const change = changeOf(node);
          if (functionOf(ts, node) !== name.fn) name.shares.push({ node: outer, anywhere: true });
          else if (change) name.changes.push(change);
          else if (parent && (ts.isPropertyAccessExpression(parent) || ts.isElementAccessExpression(parent)) && parent.expression === outer) {
            const place = outerWrapper(ts, parent);
            const call = place.parent && ts.isCallExpression(place.parent) && place.parent.expression === place ? place.parent : undefined;
            if (call && !nonAliasing.includes(methodName(parent))) name.shares.push({ node: call });
          } else if (parent && (ts.isForOfStatement(parent) || ts.isForInStatement(parent)) && parent.expression === outer) name.walks.push(parent);
          else if (parent && (ts.isSpreadElement(parent) || ts.isSpreadAssignment(parent))) {
            // A spread copies the elements; the name itself stays unshared.
          } else if (parent && ts.isReturnStatement(parent)) {
            // A bare return ends the function.
          } else name.shares.push({ node: outer });
        }
      }
      ts.forEachChild(node, visit);
    };
    visit(top);
  }

  const admitted = new Set();
  for (const [, name] of fresh) {
    for (const change of name.changes) {
      const fn = name.fn ?? source;
      const where = functionOf(ts, change.node) ?? fn;
      // A share runs before the change when it ends first, sits inside the change (`out.push(out)`, `out[0] = out`), holds
      // it, shares a loop with it that the binding is outside, or sits in a nested function, which may run at any time.
      const before = name.shares.find(share => share.anywhere || share.node.getEnd() <= change.node.getStart(source) || within(share.node, change.node) || within(change.node, share.node) || sharedLoop(share.node, change.node, fn, name.declaration));
      const walk = name.walks.find(loop => within(change.node, loop.statement));
      if (change.resultUsed) report(change.node, where, "result-used", { name: name.declaration.name.text, detail: text(change.node) });
      else if (walk) report(change.node, where, "while-walked", { name: name.declaration.name.text, detail: text(change.node), by: { text: text(walk.expression), line: lineOf(walk) } });
      else if (before) report(change.node, where, "after-share", { name: name.declaration.name.text, detail: text(change.node), by: { text: text(before.node), line: lineOf(before.node) } });
      // Each target is admitted alone: one assignment can write a fresh name and a parameter (`[out[0], input[0]] = …`).
      admitted.add(change.target);
    }
  }

  // Every change not admitted through a fresh name, and every call the check can't read.
  const kindOf = target => {
    const at = skipWrappers(ts, target);
    if (at.kind === ts.SyntaxKind.ThisKeyword) return { kind: "this", name: "this" };
    if (!ts.isIdentifier(at)) return { kind: "held", name: text(at) };
    const declaration = checker.getSymbolAtLocation(at)?.valueDeclaration;
    return { kind: declaration && ts.isParameter(declaration) ? "parameter" : "other", name: at.text };
  };
  /** Whether every member of `type`, undefined and null left out, passes `test`. */
  const every = (type, test) => {
    const members = checker.getNonNullableType(type);
    return members.isUnion() ? members.types.every(test) : test(members);
  };
  const primitive = type => (type.flags & (ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.BigIntLike)) !== 0;
  const collection = type => Boolean(checker.isArrayType?.(type) || checker.isTupleType?.(type) || collections.includes(type.getSymbol()?.getName()));
  /** Whether the standard library's own `callee`, a property access, is a function or method on the lists. */
  const libraryCall = callee => {
    const object = skipWrappers(ts, callee.expression);
    const member = callee.name.text;
    if (ts.isIdentifier(object) && fromLibrary(checker.getSymbolAtLocation(object))) {
      if (object.text === "Math") return true;
      if ((object.text === "Array" && member === "isArray") || (object.text === "String" && member === "fromCharCode")) return true;
    }
    if (!fromLibrary(resolved(checker.getSymbolAtLocation(callee.name)))) return false;
    const type = checker.getTypeAtLocation(object);
    if (every(type, primitive)) return true;
    return every(type, collection) && (mutators.includes(member) || nonAliasing.includes(member) || sharing.includes(member));
  };
  /** `node` as a name or dotted name (`fs.readFileSync`), or undefined when it is anything else. */
  const dotted = node => {
    const at = skipWrappers(ts, node);
    if (ts.isIdentifier(at)) return at.text;
    if (!ts.isPropertyAccessExpression(at)) return undefined;
    const object = dotted(at.expression);
    return object === undefined ? undefined : `${object}.${at.name.text}`;
  };
  /** Whether the call or `new` `call` (or the tagged template) is one this check admits; "library" when the standard library's. */
  const knownCall = call => {
    const callee = skipWrappers(ts, ts.isTaggedTemplateExpression(call) ? call.tag : call.expression);
    if (!ts.isNewExpression(call) && externs.has(dotted(callee))) return "extern";
    if (ts.isNewExpression(call)) return ts.isIdentifier(callee) && constructors.includes(callee.text) && fromLibrary(checker.getSymbolAtLocation(callee)) ? "library" : false;
    if (ts.isIdentifier(callee)) return readable(checker.getSymbolAtLocation(callee));
    if (!ts.isPropertyAccessExpression(callee)) return false;
    const symbol = resolved(checker.getSymbolAtLocation(callee.name));
    if ((symbol?.declarations ?? []).some(declaration => ts.isFunctionDeclaration(declaration) || ts.isVariableDeclaration(declaration))) return readable(symbol);
    return libraryCall(callee) ? "library" : false;
  };
  /** The first function `call`, a standard library's, is handed that isn't written in place or the name of one this check reads. */
  const unreadCallback = call => (call.arguments ?? []).find(argument => {
    const value = skipWrappers(ts, ts.isSpreadElement(argument) ? argument.expression : argument);
    if (ts.isArrowFunction(value) || ts.isFunctionExpression(value)) return false;
    if (ts.isIdentifier(value) && readable(checker.getSymbolAtLocation(value))) return false;
    return checker.getNonNullableType(checker.getTypeAtLocation(value)).getCallSignatures().length > 0 || checker.getTypeAtLocation(value).isUnion() && checker.getTypeAtLocation(value).types.some(member => member.getCallSignatures().length > 0);
  });
  for (const top of outermost) {
    const visit = node => {
      const fn = functionOf(ts, node) ?? top;
      if ((ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node))) {
        const written = writes(node);
        if (written && !admitted.has(node)) {
          const loop = ts.isForOfStatement(written) || ts.isForInStatement(written);
          report(loop ? node : written, fn, "changes", { ...kindOf(node.expression), detail: text(loop ? node : written) });
        }
      }
      if (ts.isCallExpression(node) || ts.isNewExpression(node) || ts.isTaggedTemplateExpression(node)) {
        const known = knownCall(node);
        const callee = ts.isCallExpression(node) ? skipWrappers(ts, node.expression) : undefined;
        if (!known) report(node, fn, "unread-callee", { detail: text(node) });
        else if (callee && ts.isPropertyAccessExpression(callee) && mutators.includes(callee.name.text) && !admitted.has(node)) report(node, fn, "changes", { ...kindOf(callee.expression), detail: text(node) });
        if (known === "library") {
          const callback = unreadCallback(node);
          if (callback) report(node, fn, "unread-callback", { detail: text(node), by: { text: text(callback), line: lineOf(callback) } });
        }
      }
      ts.forEachChild(node, visit);
    };
    visit(top);
  }
  const seen = new Set();
  return found.filter(problem => {
    const key = JSON.stringify(problem);
    return seen.has(key) ? false : (seen.add(key), true);
  });
}
