// Checks where a LemmaScript file reads a field of a discriminated union, against an allowlist pdd-kit can trust, and
// asks the pinned lsc's own pipeline for the Lean it emits and the clauses it parsed. Run as
// `node union-fields.mjs <pinned lsc version> <file.ts>`: it prints `{ "problems": [...], "lean": {...} }` or
// `{ "problem": "..." }`. union-fields.ts says why the allowlist is what it is.
import { accessSync, constants, existsSync, readFileSync, realpathSync, statSync } from "node:fs";
import { createRequire } from "node:module";
import { basename, delimiter, dirname, extname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

/** Each rule a read or a binding breaks, as union-fields.ts words it. */
export const rules = ["after-call", "clause-after-call", "lean-unpinned", "lean-types-differ", "lean-undeclared", "lean-unmatched", "lean-ambiguous", "unnarrowed", "through-expression", "computed", "shadowed", "reassigned", "mutated", "not-const", "loop-variable", "aliased", "destructured-parameter", "destructured", "quantifier-over-union", "quantifier-shadows", "clause-unnarrowed", "clause-through-expression"];

/* ---------- Code: the TypeScript itself, read with the TypeScript compiler lsc carries ---------- */

/** The function a node is in: the nearest enclosing function-like with a body, or undefined at module scope. */
function functionOf(ts, node) {
  for (let at = node.parent; at; at = at.parent) if (ts.isFunctionLike(at) && at.body) return at;
  return undefined;
}

/** A name for a function, as a person finds it in the file. */
function nameOf(ts, fn) {
  if (fn.name && ts.isIdentifier(fn.name)) return fn.name.text;
  if (ts.isVariableDeclaration(fn.parent) && ts.isIdentifier(fn.parent.name)) return fn.parent.name.text;
  if (ts.isPropertyAssignment(fn.parent) && ts.isIdentifier(fn.parent.name)) return fn.parent.name.text;
  return "a function";
}

const skipWrappers = (ts, node) => {
  let at = node;
  while (ts.isParenthesizedExpression(at) || ts.isNonNullExpression(at) || ts.isAsExpression(at) || ts.isTypeAssertionExpression(at) || (ts.isSatisfiesExpression?.(at) ?? false)) at = at.expression;
  return at;
};

/** The node a wrapped expression stands for, from the wrapped one up: `(s)!` as `s` reads `s`. */
const outerWrapper = (ts, node) => {
  let at = node;
  while (at.parent && (ts.isParenthesizedExpression(at.parent) || ts.isNonNullExpression(at.parent) || ts.isAsExpression(at.parent) || ts.isTypeAssertionExpression(at.parent) || (ts.isSatisfiesExpression?.(at.parent) ?? false))) at = at.parent;
  return at;
};

/**
 * The code problems in `source`, a TypeScript source file of `program`, read with `ts`, the compiler API that lsc's
 * ts-morph carries: each union field read or union binding outside the allowlist, as `{ line, function, rule, name,
 * field, union, detail? }`. A union here is a union with two or more object types, as lsc's discriminated unions are,
 * and its tag is the discriminant of the one declaration in `typeDecls`, its Typed IR's, that lsc made for it: named as
 * the union's type alias, with the members' string literals for that discriminant as its variants' tags. A union with
 * no such declaration, or more than one, has no tag to narrow on. Each read it allows is pushed onto `allowed` as
 * `{ function, receiver, union, field, variant }`: its outermost function, the name it reads through, the union's
 * declaration, and the variant its test picks.
 *
 * Any call lsc doesn't lower to a pure expression can change a union's tag at runtime, through the union's name or any
 * other name for the same object, while lsc's Lean treats it as changing nothing; so can a write into any object but a
 * fresh local literal holding no existing object, written straight into, since any other name, whatever its type, may
 * refer to the union's own object. So any union read, its tag included, through a name or a member path, that such an effect can run
 * before in execution order is refused (`after-call`), naming the effect: a loop or a nested function that holds both
 * counts whole. `lsc.pure` holds the ids (`array.includes`, ...) of lsc's builtins it lowers to a pure expression whose
 * result can't hold the value; `Math.*`, `Array.isArray` and `String.fromCharCode` are pure as lsc's resolve has them.
 * `lsc.builtins` holds every builtin id: a builtin's own work writes no property of an element, so a read in a callback
 * handed to one doesn't count the builtin itself. Each outermost function's first effect, or null, is set in
 * `functionEffects` by its name, for the clauses that hold after the body has run.
 */
export function codeProblems(ts, program, source, typeDecls = [], allowed = [], lsc = { pure: [], builtins: [] }, functionEffects = new Map()) {
  const pureIds = new Set(lsc.pure);
  const builtinIds = new Set(lsc.builtins);
  const checker = program.getTypeChecker();
  const found = [];
  const lineOf = node => source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1;
  const objects = type => (type.flags & ts.TypeFlags.Union) ? type.types.filter(member => member.flags & ts.TypeFlags.Object) : [];
  const isUnion = type => objects(type).length >= 2;
  const unionName = type => checker.typeToString(type);
  /** The string literal a member's property holds, as a key a literal in the source compares with; undefined unless it is one string literal, the only tag lsc narrows on. */
  const literalKey = type => (type.flags & ts.TypeFlags.StringLiteral) ? JSON.stringify(type.value) : undefined;
  /** The literal key of the tag `member` carries as its property `discriminant`, or undefined. */
  const tagOf = (member, discriminant) => {
    const own = member.getProperty(discriminant);
    const declaration = own?.valueDeclaration ?? own?.declarations?.[0];
    return own && declaration ? literalKey(checker.getTypeOfSymbolAtLocation(own, declaration)) : undefined;
  };
  /**
   * The declaration lsc made for a union, as `{ name, discriminant, keys }`, `keys` the literal key of each member's
   * tag: the one declaration in `typeDecls` named as the union's type alias is, whose discriminant every object member
   * carries as one string literal, a different one each, with exactly its variants' tags. Undefined for a union with no
   * alias, or when no declaration matches or more than one does.
   */
  const declCache = new Map();
  const unionDecl = type => {
    if (declCache.has(type)) return declCache.get(type);
    const members = objects(type);
    const name = type.aliasSymbol?.name;
    const matches = name === undefined ? [] : typeDecls.filter(decl => {
      if (decl?.kind !== "discriminated-union" || decl.name !== name || typeof decl.discriminant !== "string" || !Array.isArray(decl.variants)) return false;
      const keys = members.map(member => tagOf(member, decl.discriminant));
      const tagsOfDecl = decl.variants.map(variant => JSON.stringify(variant.name)).sort();
      return keys.every(key => key !== undefined) && new Set(keys).size === keys.length && JSON.stringify([...keys].sort()) === JSON.stringify(tagsOfDecl);
    });
    const found = matches.length === 1 ? { name, discriminant: matches[0].discriminant, keys: new Set(members.map(member => tagOf(member, matches[0].discriminant))) } : undefined;
    declCache.set(type, found);
    return found;
  };
  /** The discriminant lsc chose for a union and its members' tags, as a map holding that one property; empty when {@link unionDecl} finds none. */
  const tagKeys = type => {
    const decl = unionDecl(type);
    return decl === undefined ? new Map() : new Map([[decl.discriminant, decl.keys]]);
  };
  /** The member of `union` whose tag is the literal `key`, or undefined. */
  const memberTagged = (union, key) => {
    const decl = unionDecl(union);
    return decl === undefined ? undefined : objects(union).find(member => tagOf(member, decl.discriminant) === key);
  };
  const tags = type => new Set(tagKeys(type).keys());
  /** The type a name or property was declared with, not what TypeScript narrowed it to at `node`. */
  const declaredType = node => {
    const inner = skipWrappers(ts, node);
    const symbol = ts.isIdentifier(inner) || ts.isPropertyAccessExpression(inner) ? checker.getSymbolAtLocation(ts.isPropertyAccessExpression(inner) ? inner.name : inner) : undefined;
    const declaration = symbol?.valueDeclaration;
    return symbol && declaration ? checker.getTypeOfSymbolAtLocation(symbol, declaration) : checker.getTypeAtLocation(inner);
  };
  let top;
  /** The function a problem is reported in: the nearest named one, up to the outermost. */
  const named = fn => {
    for (let at = fn; at; at = functionOf(ts, at)) if (nameOf(ts, at) !== "a function") return nameOf(ts, at);
    return top ? nameOf(ts, top) : "the module";
  };
  const report = (node, fn, rule, fields) => found.push({ line: lineOf(node), function: named(fn), rule, ...fields });

  /** Every name a binding pattern or name binds. */
  const boundNames = name => ts.isIdentifier(name) ? [name] : name.elements.flatMap(element => ts.isOmittedExpression(element) ? [] : boundNames(element.name));

  /** The outermost functions: one scope each for the rules on names, nested functions included. */
  const outermost = [];
  const visitTop = node => {
    if (ts.isFunctionLike(node) && node.body && !functionOf(ts, node)) {
      outermost.push(node);
      return;
    }
    ts.forEachChild(node, visitTop);
  };
  visitTop(source);

  for (top of outermost) {
    const counts = new Map();
    const unions = new Map();
    const count = identifier => counts.set(identifier.text, (counts.get(identifier.text) ?? 0) + 1);
    const walk = node => {
      if (ts.isParameter(node)) {
        const type = checker.getTypeAtLocation(node);
        for (const identifier of boundNames(node.name)) count(identifier);
        if (!ts.isIdentifier(node.name) && isUnion(type)) report(node, functionOf(ts, node.name) ?? top, "destructured-parameter", { union: unionName(type) });
        else if (ts.isIdentifier(node.name) && isUnion(type)) unions.set(checker.getSymbolAtLocation(node.name), { name: node.name, type, fn: functionOf(ts, node.name) ?? top });
      } else if (ts.isVariableDeclaration(node)) {
        for (const identifier of boundNames(node.name)) count(identifier);
        const list = node.parent;
        const loop = list && ts.isVariableDeclarationList(list) && list.parent && (ts.isForOfStatement(list.parent) || ts.isForInStatement(list.parent));
        const fn = functionOf(ts, node) ?? top;
        if (ts.isIdentifier(node.name)) {
          const type = checker.getTypeAtLocation(node.name);
          if (isUnion(type)) {
            if (loop) report(node, fn, "loop-variable", { name: node.name.text, union: unionName(type) });
            else if (!(ts.getCombinedNodeFlags(node) & ts.NodeFlags.Const)) report(node, fn, "not-const", { name: node.name.text, union: unionName(type) });
            unions.set(checker.getSymbolAtLocation(node.name), { name: node.name, type, fn });
          }
        } else {
          const type = node.initializer ? declaredType(node.initializer) : checker.getTypeAtLocation(node.name);
          if (isUnion(type) || (loop && isUnion(checker.getTypeAtLocation(node.name)))) report(node, fn, "destructured", { union: unionName(type) });
        }
      } else if (ts.isCatchClause(node) && node.variableDeclaration) {
        for (const identifier of boundNames(node.variableDeclaration.name)) count(identifier);
        ts.forEachChild(node.block, walk);
        return;
      } else if ((ts.isFunctionDeclaration(node) || ts.isClassDeclaration(node)) && node.name && node !== top) {
        count(node.name);
      }
      ts.forEachChild(node, walk);
    };
    walk(top);

    for (const [symbol, binding] of unions) {
      if ((counts.get(binding.name.text) ?? 0) > 1) report(binding.name, binding.fn, "shadowed", { name: binding.name.text, union: unionName(binding.type) });
    }

    /** The assignment, update, delete or loop that writes the field `access` names, as a destructuring target at any depth too; else undefined. */
    const writes = access => {
      const assignment = node => ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
      let place = outerWrapper(ts, access);
      const at = place.parent;
      if (at && (((ts.isPrefixUnaryExpression(at) || ts.isPostfixUnaryExpression(at)) && (at.operator === ts.SyntaxKind.PlusPlusToken || at.operator === ts.SyntaxKind.MinusMinusToken)) || ts.isDeleteExpression(at))) return at;
      // A destructuring target, at any depth: climb through the array and object patterns, their spreads and their
      // default values, to the assignment or loop they are the target of.
      for (let parent = place.parent; parent; place = parent, parent = parent.parent) {
        if (assignment(parent) && parent.left === place) return parent;
        if ((ts.isForOfStatement(parent) || ts.isForInStatement(parent)) && parent.initializer === place) return parent;
        const pattern = ts.isArrayLiteralExpression(parent) || ts.isObjectLiteralExpression(parent) || ts.isSpreadElement(parent) || ts.isSpreadAssignment(parent)
          || ts.isShorthandPropertyAssignment(parent) || (ts.isPropertyAssignment(parent) && parent.initializer === place) || ts.isParenthesizedExpression(parent);
        if (!pattern) return undefined;
      }
      return undefined;
    };

    /** The receiver kind lsc's builtins table keys a method on: array, string, map or set. */
    const receiverKind = type => {
      if (checker.isArrayType?.(type) || checker.isTupleType?.(type)) return "array";
      if (type.flags & ts.TypeFlags.StringLike) return "string";
      const name = type.getSymbol?.()?.getName?.();
      return name === "Map" || name === "ReadonlyMap" ? "map" : name === "Set" || name === "ReadonlySet" ? "set" : undefined;
    };
    /** The id in lsc's builtins table (`array.push`, ...) a method call has by its receiver's kind, or undefined. */
    const builtinId = call => {
      const callee = skipWrappers(ts, call.expression);
      if (!ts.isPropertyAccessExpression(callee)) return undefined;
      const kind = receiverKind(checker.getTypeAtLocation(callee.expression));
      return kind === undefined ? undefined : `${kind}.${callee.name.text}`;
    };
    /**
     * Whether `call` is one lsc lowers to a pure expression: `Math.*`, `Array.isArray` and `String.fromCharCode` of the
     * standard library (tools/src/resolve.ts, classifyCall), or a builtin method in `pure`.
     */
    const isPure = call => {
      const callee = skipWrappers(ts, call.expression);
      if (ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression)) {
        const space = callee.expression.text, member = callee.name.text;
        const library = (checker.getSymbolAtLocation(callee.expression)?.declarations ?? []).some(declaration => program.isSourceFileDefaultLibrary(declaration.getSourceFile()));
        if (library && (space === "Math" || (space === "Array" && member === "isArray") || (space === "String" && member === "fromCharCode"))) return true;
      }
      return pureIds.has(builtinId(call));
    };
    /** Whether `node` is a loop statement. */
    const isLoop = node => ts.isForStatement(node) || ts.isForInStatement(node) || ts.isForOfStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node);
    /** Whether `inner` is `outer` or inside it. */
    const within = (inner, outer) => {
      for (let at = inner; at; at = at.parent) if (at === outer) return true;
      return false;
    };
    /**
     * Whether `literal` is an object or array literal holding no existing object: each field and element is a primitive
     * value or a literal like it, nested as deep as it goes. A spread, a method, or a value of object type is not.
     */
    const holdsNoObject = literal => {
      const primitive = value => {
        const at = skipWrappers(ts, value);
        if (ts.isObjectLiteralExpression(at) || ts.isArrayLiteralExpression(at)) return holdsNoObject(at);
        const type = checker.getTypeAtLocation(at);
        return !(type.flags & (ts.TypeFlags.Object | ts.TypeFlags.NonPrimitive | ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.TypeParameter | ts.TypeFlags.Intersection))
          && !((type.flags & ts.TypeFlags.Union) && type.types.some(member => member.flags & (ts.TypeFlags.Object | ts.TypeFlags.NonPrimitive)));
      };
      if (ts.isArrayLiteralExpression(literal)) return literal.elements.every(element => !ts.isSpreadElement(element) && !ts.isOmittedExpression(element) && primitive(element));
      if (!ts.isObjectLiteralExpression(literal)) return false;
      return literal.properties.every(property =>
        (ts.isPropertyAssignment(property) && primitive(property.initializer))
        || (ts.isShorthandPropertyAssignment(property) && primitive(property.name)));
    };
    /**
     * Whether `target`, the object a write goes into, is a fresh local literal: a name bound in this function to an object
     * or array literal that holds no existing object, used nowhere but as the object of a property or element access, so
     * no other name can refer to it or to anything in it.
     * Only a write straight into that name counts: what one of its fields holds (`h.r` in `h.r.name = x`) may be any
     * object. A write into anything else may change the very object a union name holds, whatever its type says.
     */
    const freshLiteral = target => {
      const root = skipWrappers(ts, target);
      if (!ts.isIdentifier(root)) return false;
      const symbol = checker.getSymbolAtLocation(root);
      const declaration = symbol?.valueDeclaration;
      if (!declaration || !ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name) || !within(declaration, top)) return false;
      const initializer = declaration.initializer && skipWrappers(ts, declaration.initializer);
      if (!initializer || !holdsNoObject(initializer)) return false;
      let fresh = true;
      const uses = node => {
        if (!fresh) return;
        if (ts.isIdentifier(node) && node !== declaration.name && checker.getSymbolAtLocation(node) === symbol) {
          const outer = outerWrapper(ts, node);
          if (!(outer.parent && (ts.isPropertyAccessExpression(outer.parent) || ts.isElementAccessExpression(outer.parent)) && outer.parent.expression === outer)) fresh = false;
        }
        ts.forEachChild(node, uses);
      };
      uses(top);
      return fresh;
    };
    /**
     * Every effect in the outermost function, nested functions included: a call lsc doesn't lower to a pure expression,
     * which its Lean treats as changing nothing while at runtime it can change any object it can reach, a union's tag
     * through any name for it among them; and a write into any object but a fresh local literal. Each is `{ node, builtin }`,
     * `builtin` for a method in lsc's builtins table, whose own work writes no property of an element.
     */
    const effects = [];
    /** An effect as `` `text` on line N ``. */
    const describeEffect = effect => {
      const text = effect.node.getText(source).replace(/\s+/g, " ");
      return `\`${text.length > 60 ? `${text.slice(0, 57)}...` : text}\` on line ${lineOf(effect.node)}`;
    };
    const collect = node => {
      if ((ts.isCallExpression(node) && !isPure(node)) || ts.isNewExpression(node) || ts.isTaggedTemplateExpression(node)) {
        effects.push({ node, builtin: ts.isCallExpression(node) && builtinIds.has(builtinId(node)) });
      } else if ((ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) && writes(node) && !freshLiteral(node.expression)) {
        effects.push({ node: writes(node), builtin: false });
      }
      ts.forEachChild(node, collect);
    };
    collect(top);
    {
      const name = nameOf(ts, top);
      const first = effects[0] && describeEffect(effects[0]);
      functionEffects.set(name, functionEffects.get(name) ?? first ?? null);
    }
    /** Whether a loop, or a function nested in the outermost one, holds both `a` and `b`: it runs them again and again, in any order. */
    const repeated = (a, b) => {
      for (let at = a.parent; at && at !== top; at = at.parent) if ((isLoop(at) || (ts.isFunctionLike(at) && at.body)) && within(b, at)) return true;
      return false;
    };
    /**
     * Whether `effect` can run before `read`, in the order the outermost function runs: when a loop or a nested function
     * holds both; when the read sits in a function handed to the call, unless the call is a builtin, which only runs it;
     * and when the effect ends before the read starts, even in a nested function, which may be called first. A read in
     * the call's own arguments runs before it.
     */
    const canRunBefore = (effect, read) => {
      if (repeated(effect.node, read)) return true;
      if (within(read, effect.node)) return (functionOf(ts, read) ?? top) !== (functionOf(ts, effect.node) ?? top) && !effect.builtin;
      return effect.node.getEnd() <= read.getStart(source);
    };
    /** The first effect that can run before `read`, as `` `text` on line N ``, or undefined. */
    const effectBefore = read => {
      const effect = effects.find(candidate => canRunBefore(candidate, read));
      return effect === undefined ? undefined : describeEffect(effect);
    };

    /**
     * `{ kind, key }`, kind "eq" or "ne", when `node` is `name.tag === "literal"` or `name.tag !== "literal"`, the only forms lsc 0.6.6 narrows
     * (tools/src/condition-facts.ts:352-389): strict, the discriminant read on the left of the name bound to `symbol`, a
     * string literal of exactly one member on the right; `key` is that literal. Else undefined.
     */
    const tagTest = (node, symbol, union) => {
      const test = skipWrappers(ts, node);
      if (!ts.isBinaryExpression(test)) return undefined;
      const op = test.operatorToken.kind;
      const kind = op === ts.SyntaxKind.EqualsEqualsEqualsToken ? "eq" : op === ts.SyntaxKind.ExclamationEqualsEqualsToken ? "ne" : undefined;
      if (!kind) return undefined;
      const key = side => {
        const at = skipWrappers(ts, side);
        return ts.isStringLiteral(at) || ts.isNoSubstitutionTemplateLiteral(at) ? JSON.stringify(at.text) : undefined;
      };
      const tag = side => {
        const at = skipWrappers(ts, side);
        return ts.isPropertyAccessExpression(at) && ts.isIdentifier(skipWrappers(ts, at.expression)) && checker.getSymbolAtLocation(skipWrappers(ts, at.expression)) === symbol ? tagKeys(union).get(at.name.text) : undefined;
      };
      const keys = tag(test.left);
      const value = key(test.right);
      return keys !== undefined && value !== undefined && keys.has(value) ? { kind, key: value } : undefined;
    };
    /** Whether a statement always leaves the block: a return or throw, or a block that ends in one. */
    const exits = statement => ts.isReturnStatement(statement) || ts.isThrowStatement(statement) || (ts.isBlock(statement) && statement.statements.length > 0 && exits(statement.statements[statement.statements.length - 1]));
    /**
     * The variant (its tag) a test lsc narrows on picks for `read`, a read of `field` from the union bound to `symbol`,
     * when the read sits where that test holds for that name, within its own function, and the member it picks carries
     * `field`; else undefined.
     */
    const narrowed = (read, symbol, union, field) => {
      const own = functionOf(ts, read);
      const carries = key => memberTagged(union, key)?.getProperty(field) !== undefined ? JSON.parse(key) : undefined;
      for (let child = read, parent = read.parent; parent && parent !== own; child = parent, parent = parent.parent) {
        if (ts.isIfStatement(parent)) {
          const test = tagTest(parent.expression, symbol, union);
          if (child === parent.thenStatement && test?.kind === "eq") return carries(test.key);
        } else if (ts.isConditionalExpression(parent)) {
          const test = tagTest(parent.condition, symbol, union);
          if (child === parent.whenTrue && test?.kind === "eq") return carries(test.key);
        } else if (ts.isBinaryExpression(parent) && child === parent.right) {
          const test = tagTest(parent.left, symbol, union);
          if (parent.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken && test?.kind === "eq") return carries(test.key);
        } else if (ts.isCaseClause(parent) && parent.parent && ts.isCaseBlock(parent.parent)) {
          const switched = skipWrappers(ts, parent.parent.parent.expression);
          const clauses = parent.parent.clauses;
          const index = clauses.indexOf(parent);
          const previous = clauses[index - 1];
          const fallsIn = previous !== undefined && (previous.statements.length === 0 || !(exits(previous.statements[previous.statements.length - 1]) || ts.isBreakStatement(previous.statements[previous.statements.length - 1]) || ts.isContinueStatement(previous.statements[previous.statements.length - 1])));
          const literal = skipWrappers(ts, parent.expression);
          const value = ts.isStringLiteral(literal) || ts.isNoSubstitutionTemplateLiteral(literal) ? JSON.stringify(literal.text) : undefined;
          if (!fallsIn && value !== undefined && ts.isPropertyAccessExpression(switched) && ts.isIdentifier(skipWrappers(ts, switched.expression)) && checker.getSymbolAtLocation(skipWrappers(ts, switched.expression)) === symbol && tagKeys(union).get(switched.name.text)?.has(value)) return carries(value);
        } else if ((ts.isBlock(parent) || ts.isSourceFile(parent)) && parent.statements) {
          const index = parent.statements.indexOf(child);
          for (let earlier = 0; earlier < index; earlier++) {
            const statement = parent.statements[earlier];
            const test = ts.isIfStatement(statement) && !statement.elseStatement && exits(statement.thenStatement) ? tagTest(statement.expression, symbol, union) : undefined;
            if (test?.kind === "ne") {
              const others = [...(tagKeys(union).values().next().value ?? [])].filter(key => key !== test.key);
              return others.length === 1 ? carries(others[0]) : undefined;
            }
          }
        }
      }
      return undefined;
    };


    const visit = node => {
      if (ts.isIdentifier(node)) {
        const symbol = node.parent && ts.isShorthandPropertyAssignment(node.parent) && node.parent.name === node ? checker.getShorthandAssignmentValueSymbol(node.parent) : checker.getSymbolAtLocation(node);
        const binding = symbol && unions.get(symbol);
        if (binding && node !== binding.name) {
          const fn = functionOf(ts, node) ?? top;
          const outer = outerWrapper(ts, node);
          const parent = outer.parent;
          const union = binding.type;
          const before = parent && (ts.isPropertyAccessExpression(parent) || ts.isElementAccessExpression(parent)) && parent.expression === outer && !writes(parent)
            ? effectBefore(parent) : undefined;
          if (parent && (ts.isPropertyAccessExpression(parent) || ts.isElementAccessExpression(parent)) && parent.expression === outer && writes(parent)) {
            report(parent, fn, "mutated", { name: node.text, union: unionName(union) });
          } else if (before !== undefined) {
            const field = ts.isPropertyAccessExpression(parent) ? parent.name.text : ts.isStringLiteral(skipWrappers(ts, parent.argumentExpression)) ? skipWrappers(ts, parent.argumentExpression).text : undefined;
            report(parent, fn, "after-call", { name: node.text, ...field === undefined ? {} : { field }, union: unionName(union), detail: before });
          } else if (parent && (ts.isPropertyAccessExpression(parent) || ts.isElementAccessExpression(parent)) && parent.expression === outer) {
            const key = ts.isElementAccessExpression(parent) ? skipWrappers(ts, parent.argumentExpression) : undefined;
            const field = ts.isPropertyAccessExpression(parent) ? parent.name.text : key && (ts.isStringLiteral(key) || ts.isNoSubstitutionTemplateLiteral(key)) ? key.text : undefined;
            if (field === undefined) report(parent, fn, "computed", { name: node.text, union: unionName(union) });
            else if (!tags(union).has(field)) {
              const variant = narrowed(parent, symbol, union, field);
              if (variant === undefined) report(parent, fn, "unnarrowed", { name: node.text, field, union: unionName(union) });
              else allowed.push({ function: nameOf(ts, top), receiver: node.text, union: unionDecl(union).name, field, variant });
            }
          } else if (parent && ts.isBinaryExpression(parent) && parent.left === outer && parent.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && parent.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
            report(parent, fn, "reassigned", { name: node.text, union: unionName(union) });
          } else if (parent && (ts.isPrefixUnaryExpression(parent) || ts.isPostfixUnaryExpression(parent))) {
            report(parent, fn, "reassigned", { name: node.text, union: unionName(union) });
          } else if (parent && (ts.isCallExpression(parent) || ts.isNewExpression(parent)) && parent.arguments?.includes(outer)) {
            // Passed to a function, which reads it under its own rules.
          } else if (parent && ts.isReturnStatement(parent)) {
            // Returned whole.
          } else if (parent && ts.isShorthandPropertyAssignment(parent)) {
            report(parent, fn, "aliased", { name: node.text, union: unionName(union), detail: "an object literal" });
          } else {
            report(outer, fn, "aliased", { name: node.text, union: unionName(union), detail: parent ? ts.SyntaxKind[parent.kind] : "?" });
          }
        }
      } else if ((ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) && !ts.isIdentifier(skipWrappers(ts, node.expression)) || ((ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) && ts.isIdentifier(skipWrappers(ts, node.expression)) && !unions.has(checker.getSymbolAtLocation(skipWrappers(ts, node.expression))))) {
        const object = skipWrappers(ts, node.expression);
        const type = declaredType(object);
        if (isUnion(type)) {
          const field = ts.isPropertyAccessExpression(node) ? node.name.text : (ts.isStringLiteral(node.argumentExpression) ? node.argumentExpression.text : undefined);
          const before = writes(node) ? undefined : effectBefore(node);
          if (writes(node)) report(node, functionOf(ts, node) ?? top, "mutated", { name: object.getText(source), union: unionName(type) });
          else if (before !== undefined) report(node, functionOf(ts, node) ?? top, "after-call", { name: object.getText(source), ...field === undefined ? {} : { field }, union: unionName(type), detail: before });
          else if (field === undefined || !tags(type).has(field)) report(node, functionOf(ts, node) ?? top, "through-expression", { field: field ?? "a computed key", union: unionName(type), detail: object.getText(source) });
        }
      }
      ts.forEachChild(node, visit);
    };
    visit(top.body);
    for (const parameter of top.parameters) visit(parameter);
  }
  return found;
}

/* ---------- Clauses: the //@ lines, as lsc parsed them into its Typed IR ---------- */

/** The keys under which lsc's Typed IR keeps a clause. */
const clauseKeys = new Set(["requires", "ensures", "invariants", "decreases", "decreasing"]);
/** The statements that exist only for the proof. */
const ghostStatements = new Set(["assert", "ghostLet", "ghostAssign"]);

/**
 * The clause problems in lsc's Typed IR `functions`, given the module's `typeDecls`: a `forall` or `exists` over a
 * union or rebinding a union's name, and a union field read with no `name.tag === "variant"` (the discriminant on the
 * left, one variant's tag on the right) before it in the clause, through `==>`, `&&` or the true branch of `?:`. Each is
 * `{ function, rule, name, field?, union }`. Each read it allows is pushed onto `allowed` as `{ function, receiver,
 * union, field, variant }`, the variant its guard picks. A union whose name more than one declaration has is one lsc's
 * declarations don't settle: no guard narrows it.
 *
 * With `functionEffects`, what codeProblems found for each function, a union read, its tag included, in a clause that
 * holds after the body has run some of it (an `ensures`, a loop's invariant or `decreases`, an `assert` or other ghost
 * statement) is refused when the function has an effect, a call that can change the union at runtime while lsc's Lean
 * keeps it (`clause-after-call`). A `requires` and the function's own `decreases` hold at entry, before any call. A
 * function codeProblems didn't see counts as having one.
 */
export function clauseProblems(functions, typeDecls, allowed = [], functionEffects = undefined) {
  const declared = typeDecls.filter(decl => decl?.kind === "discriminated-union");
  const unions = new Set(declared.map(decl => decl.name));
  const once = declared.filter(decl => declared.filter(other => other.name === decl.name).length === 1);
  const tagsOf = new Map(once.map(decl => [decl.name, new Set([decl.discriminant].filter(Boolean))]));
  const declOf = new Map(once.map(decl => [decl.name, decl]));
  const base = name => String(name).replace(/<.*$/, "");
  const unionOf = ty => ty?.kind === "user" && unions.has(base(ty.name)) ? base(ty.name) : ty?.kind === "optional" ? unionOf(ty.inner) : undefined;
  const found = [];
  for (const fn of functions) {
    const unionParams = new Set((fn.params ?? []).filter(param => unionOf(param.ty)).map(param => param.name));
    /** "eq" or "ne" when `expr` tests the tag of the union variable `name` against a literal. */
    const tagTest = expr => {
      if (expr?.kind !== "binop" || expr.op !== "===") return undefined;
      const read = expr.left, other = expr.right;
      const union = read?.kind === "field" && read.obj?.kind === "var" ? unionOf(read.obj.ty) : undefined;
      const decl = union && declOf.get(union);
      return decl && decl.discriminant === read.field && other?.kind === "str" && (decl.variants ?? []).filter(variant => variant.name === other.value).length === 1 ? { name: read.obj.name, variant: other.value } : undefined;
    };
    const effect = functionEffects === undefined ? null : functionEffects.has(fn.name) ? functionEffects.get(fn.name) : "a call pdd-kit couldn't find in the function's TypeScript";
    const visit = (node, clause, guards, post = false) => {
      if (Array.isArray(node)) {
        for (const child of node) visit(child, clause, guards, post);
        return;
      }
      if (!node || typeof node !== "object") return;
      const inClause = clause || ghostStatements.has(node.kind);
      const afterEntry = post || ghostStatements.has(node.kind);
      if (inClause && afterEntry && effect !== null && node.kind === "field" && node.obj && unionOf(node.obj.ty)) {
        found.push({ function: fn.name, rule: "clause-after-call", ...node.obj.kind === "var" ? { name: node.obj.name } : {}, field: node.field, union: unionOf(node.obj.ty), detail: effect });
        return;
      }
      if (inClause && (node.kind === "forall" || node.kind === "exists")) {
        const union = unionOf(node.varTy);
        if (union) found.push({ function: fn.name, rule: "quantifier-over-union", name: node.var, union });
        if (unionParams.has(node.var)) found.push({ function: fn.name, rule: "quantifier-shadows", name: node.var, union: unionOf((fn.params ?? []).find(param => param.name === node.var)?.ty) });
        visit(node.body, inClause, guards.filter(guard => guard.name !== node.var), afterEntry);
        return;
      }
      if (inClause && node.kind === "field" && node.obj && !node.isDiscriminant) {
        const union = unionOf(node.obj.ty);
        if (union && node.obj.kind === "var") {
          const carried = guard => guard.name === node.obj.name && (declOf.get(union)?.variants ?? []).find(variant => variant.name === guard.variant)?.fields?.some(field => field.name === node.field);
          const guard = [...guards].reverse().find(carried);
          if (tagsOf.get(union)?.has(node.field)) {
            // A discriminant read.
          } else if (guard === undefined) found.push({ function: fn.name, rule: "clause-unnarrowed", name: node.obj.name, field: node.field, union });
          else allowed.push({ function: fn.name, receiver: node.obj.name, union, field: node.field, variant: guard.variant });
        } else if (union) found.push({ function: fn.name, rule: "clause-through-expression", field: node.field, union });
      }
      if (inClause && node.kind === "binop" && ["==>", "&&"].includes(node.op)) {
        const test = tagTest(node.left);
        visit(node.left, inClause, guards, afterEntry);
        visit(node.right, inClause, test ? [...guards, test] : guards, afterEntry);
        return;
      }
      if (inClause && node.kind === "conditional") {
        const test = tagTest(node.cond);
        visit(node.cond, inClause, guards, afterEntry);
        visit(node.then, inClause, test ? [...guards, test] : guards, afterEntry);
        visit(node.else, inClause, guards, afterEntry);
        return;
      }
      for (const [key, value] of Object.entries(node)) {
        if (key === "ty" || key === "varTy" || key === "binderTy" || key === "nameTypes") continue;
        const atEntry = node === fn && (key === "requires" || key === "decreases");
        visit(value, inClause || clauseKeys.has(key), guards, afterEntry || (clauseKeys.has(key) && !atEntry));
      }
    };
    visit(fn, false, []);
  }
  const seen = new Set();
  return found.filter(problem => {
    const key = JSON.stringify(problem);
    return seen.has(key) ? false : (seen.add(key), true);
  });
}

/* ---------- The Lean lsc generated: the reads its own IR leaves unpinned ---------- */

/** The declarations whose `name` is a function of the module, as lsc's Lean transform names them. */
const functionKinds = new Set(["def", "method", "def-by-method"]);

/**
 * The union field reads in lsc's Lean IR (`decls`, what `transformModuleLean` returns for both files, after the peephole
 * pass) that its Lean reads through a fallback for some variant, whatever the TypeScript tests: a read of a field two or
 * more variants carry that no narrowing pinned to one variant (`lean-unpinned`), a pinned read of such a field whose
 * type differs by variant, which lsc may pin by the read's type alone (`lean-types-differ`), and a read through a union
 * lsc reported no declaration for, or more than one (`lean-undeclared`). With `allowed`, the reads the TypeScript and
 * clause allowlists took and the variant each one's test picks, each pinned read is tied to the allowed reads of the
 * same function, receiver, union and field. A read lsc left unpinned of a field one variant alone carries is pinned to
 * that variant all the same: its Lean matches on it and gives the others the default, so it is tied the same way. The Lean IR keeps no source position, so it can't be tied to one of them:
 * it must read through a plain name, and those reads must all pick one variant, the one lsc pinned. Then whichever of
 * them it came from, its test picks that variant. A pinned read that has no such reads, reads through anything but a
 * name, or is pinned to another variant is named (`lean-unmatched`); one whose reads pick different variants is named
 * too (`lean-ambiguous`), since nothing ties it to the right one. Each is `{ function, rule, name, field, union,
 * variants, reads, detail? }`. This is the second layer: it catches a test the allowlists take but lsc doesn't narrow,
 * or narrows to another variant.
 */
export function leanProblems(decls, typeDecls, allowed) {
  const declared = typeDecls.filter(decl => decl?.kind === "discriminated-union" && Array.isArray(decl.variants));
  const unions = new Map(declared.filter(decl => declared.filter(other => other.name === decl.name).length === 1).map(decl => [decl.name, decl.variants]));
  const readKey = read => JSON.stringify([read.function, read.receiver, read.union, read.field]);
  const picks = new Map();
  for (const read of allowed ?? []) picks.set(readKey(read), new Set([...picks.get(readKey(read)) ?? [], read.variant]));
  const found = new Map();
  const visit = (node, owner) => {
    if (Array.isArray(node)) {
      for (const child of node) visit(child, owner);
      return;
    }
    if (!node || typeof node !== "object") return;
    const here = functionKinds.has(node.kind) && typeof node.name === "string" ? node.name : owner;
    if (node.kind === "field" && typeof node.fromUnion === "string") {
      const variants = unions.get(node.fromUnion) ?? [];
      const carriers = variants.filter(variant => variant.fields.some(field => field.name === node.field));
      const types = new Set(carriers.map(variant => JSON.stringify(variant.fields.find(field => field.name === node.field)?.type)));
      const receiver = node.obj?.kind === "var" && typeof node.obj.name === "string" ? node.obj.name : undefined;
      const picked = receiver === undefined ? undefined : picks.get(readKey({ function: here, receiver, union: node.fromUnion, field: node.field }));
      const ctor = node.ctor ?? (carriers.length === 1 ? carriers[0].name : undefined);
      const rule = carriers.length === 0 ? "lean-undeclared"
        : carriers.length > 1 && node.ctor === undefined ? "lean-unpinned"
        : carriers.length > 1 && types.size > 1 ? "lean-types-differ"
        : allowed === undefined ? undefined
        : picked !== undefined && picked.size > 1 ? "lean-ambiguous"
        : picked?.has(ctor) ? undefined
        : "lean-unmatched";
      if (rule !== undefined) {
        const problem = { function: here ?? "the module", rule, ...receiver === undefined ? {} : { name: receiver }, field: node.field, union: node.fromUnion, variants: carriers.map(variant => variant.name), reads: ctor ?? carriers[0]?.name ?? "", ...rule === "lean-ambiguous" ? { detail: [...picked].sort().join(" and ") } : {} };
        found.set(JSON.stringify([problem.function, problem.rule, problem.name, problem.field, problem.union]), problem);
      }
    }
    for (const value of Object.values(node)) visit(value, here);
  };
  visit(decls, undefined);
  return [...found.values()];
}

/**
 * The ids of the builtins in lsc's table (`BUILTINS`, tools/src/builtins.ts) that it lowers to a pure expression whose
 * result can't hold an argument: a bool, an int, or a lookup by key. Handing a union to one of them can't change it or
 * let it out, so codeProblems leaves those calls out.
 */
export function pureBuiltins(builtins) {
  return Object.entries(builtins).filter(([, spec]) => spec.pure && (spec.argIsKey || ["bool", "int"].includes(spec.ret({ kind: "array", elem: { kind: "unknown" } }, [], { inSpec: false })?.kind))).map(([id]) => id);
}

/* ---------- The lsc that `lsc gen` runs ---------- */

/** Whether `path` is a file this process may execute, as an exec search on PATH takes it: a regular file, links followed, with execute permission. */
function runnable(path) {
  try {
    if (!statSync(path).isFile()) return false;
    accessSync(path, constants.X_OK);
    return true;
  } catch {
    return false;
  }
}

/**
 * The pinned lemmascript package behind the `lsc` that `lsc gen` runs: the first runnable `lsc` on `env.PATH`, as an
 * exec search finds it from the current folder (an empty entry is that folder), which must resolve, links followed, to
 * exactly the `bin` entry of a lemmascript package at `version`. So `ts-morph` comes from its own tree. A wrapper, a
 * shim or a copy that can't be tied to its package is refused, and so is any `lsc` on Windows, where no link ties the
 * command to its package.
 */
export function lscEntry(version, env = process.env, platform = process.platform) {
  if (platform === "win32") throw new Error("on Windows the lsc command can't be tied to the lemmascript package it runs");
  for (const folder of (env.PATH ?? "").split(delimiter)) {
    const lsc = resolve(folder || ".", "lsc");
    if (!runnable(lsc)) continue;
    const entry = realpathSync(lsc);
    const root = dirname(dirname(dirname(entry)));
    let manifest;
    try {
      manifest = JSON.parse(readFileSync(join(root, "package.json"), "utf8"));
    } catch {
      manifest = undefined;
    }
    const bin = typeof manifest?.bin === "string" ? manifest.bin : manifest?.bin?.lsc;
    if (manifest?.name !== "lemmascript" || typeof bin !== "string" || resolve(root, bin) !== entry) throw new Error(`the lsc on PATH, ${lsc}, runs ${entry}, which isn't the lsc of a lemmascript package`);
    if (manifest.version !== version) throw new Error(`the lsc on PATH, ${lsc}, is lemmascript ${manifest.version}, not ${version}`);
    return { entry, dist: dirname(entry) };
  }
  throw new Error("no runnable lsc is on PATH");
}

/**
 * lsc's own pipeline for `file`, as `lsc gen --backend=lean` runs it (tools/src/lsc.ts, `runFile`): the TypeScript
 * program it reads, its Typed IR (functions and type declarations) and the Lean it emits, by the file names `gen`
 * writes. The caller compares that Lean with what `gen` wrote, so the clauses checked are the ones in that Lean.
 */
async function pipeline(version, file) {
  const { entry, dist } = lscEntry(version);
  const load = name => import(pathToFileURL(join(dist, name)).href);
  const morph = createRequire(entry)("ts-morph");
  const { findUp, loadConfigOptions, parseFileOptions, resolveOptions } = await load("config.js");
  const { extractModule } = await load("extract.js");
  const { resolveModule } = await load("resolve.js");
  const { narrowModule } = await load("narrow.js");
  const { autoHavocModule } = await load("autohavoc.js");
  const { transformModuleLean } = await load("transform.js");
  const { peepholeModule } = await load("peephole.js");
  const { emitLeanFile, resetLeanModule } = await load("lean-emit.js");
  const { BUILTINS } = await load("builtins.js");
  const tsConfigFilePath = findUp("tsconfig.json", file) ?? undefined;
  const project = tsConfigFilePath ? new morph.Project({ tsConfigFilePath }) : new morph.Project({ compilerOptions: { strict: true, target: morph.ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"] } });
  const source = project.addSourceFileAtPath(file);
  project.resolveSourceFileDependencies();
  const text = source.getFullText();
  const loaded = loadConfigOptions(file, undefined);
  const options = resolveOptions({ ...loaded.explicit, ...parseFileOptions(text, file) }, file);
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(source, options))));
  const override = text.match(/\/\/@ lean-module ([A-Za-z0-9_.\-]+)/)?.[1];
  const leanBase = override ?? basename(file, extname(file));
  const specImport = existsSync(join(dirname(file), `${leanBase}.spec.lean`)) ? `«${leanBase}.spec»` : undefined;
  let { typesFile, defFile } = transformModuleLean(typed, specImport, override);
  if (typesFile) typesFile = peepholeModule(typesFile, "lean");
  defFile = peepholeModule(defFile, "lean");
  resetLeanModule();
  const lean = {};
  const typesText = typesFile ? emitLeanFile(typesFile) : null;
  if (typesText) lean[`${leanBase}.types.lean`] = typesText;
  lean[`${leanBase}.def.lean`] = emitLeanFile(defFile);
  const program = project.getProgram().compilerObject;
  const pure = pureBuiltins(BUILTINS);
  const builtins = Object.keys(BUILTINS);
  return { ts: morph.ts, program, source: program.getSourceFile(source.getFilePath()), typed, decls: [...typesFile?.decls ?? [], ...defFile.decls], lean, pure, builtins };
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [version, file] = process.argv.slice(2);
  try {
    const { ts, program, source, typed, decls, lean, pure, builtins } = await pipeline(version, resolve(file));
    const allowed = [];
    const functionEffects = new Map();
    const problems = [...codeProblems(ts, program, source, typed.typeDecls ?? [], allowed, { pure, builtins }, functionEffects), ...clauseProblems(typed.functions ?? [], typed.typeDecls ?? [], allowed, functionEffects)];
    problems.push(...leanProblems(decls, typed.typeDecls ?? [], allowed));
    console.log(JSON.stringify({ problems, lean }));
  } catch (error) {
    console.log(JSON.stringify({ problem: error instanceof Error ? error.message : String(error) }));
  }
}
