import { printedPath } from "../../workflows/lib/printed-path.ts";
import { gobraSource, scanGoSource, type GoToken, type ScannedGo } from "../../workflows/lib/go-lex.ts";

const problems = {
  directive: "contains a Gobra in-file CLI directive ##(...), which can inject flags such as --noVerify and skip verification",
  annotation: "contains a misplaced Gobra annotation delimiter that can change the Go code or literals seen by the verifier",
  executable: "mixes executable Go and a Gobra annotation; keep Go statements outside comments and ghost declarations entirely inside them",
  "line-ending": "contains a lone carriage return, which Gobra reads as a line break and Go does not",
  "named-integer": "defines a named integer type or alias whose bounds Gobra can omit from overflow checks",
  "interface": "uses interface values whose equality Gobra can misrepresent, for example a boxed NaN",
  "complement": "uses ^, which Gobra can translate without the operand's integer width",
  outline: "uses Gobra outline(...), whose body bypasses --overflow checking in the pinned Gobra",
  "loop-condition": "uses arithmetic or an integer conversion in a loop condition; Gobra checks it for overflow only before the first iteration. Compute it inside the loop and test it with if instead",
  float: "uses float32/float64, which the pinned Gobra encodes as Int (so NaN == NaN proves true)",
  "backend-annotation": "uses Gobra #backend[...] annotation, which passes unchecked pragmas to Viper",
  cgo: 'imports "C" (cgo), which Gobra does not verify',
  import: "uses an import; Gobra's imported types and constants may differ from the ones Go builds",
  unsafe: 'imports "unsafe", which breaks Gobra\'s memory model',
  assume: "uses Gobra assume, which introduces an unproven assumption",
  termination: "uses decreases _, which assumes termination without proving it",
  shadow: "declares a name absent from the production build that shadows a predeclared Go identifier",
  "assignment-index": "uses a computed assignment index, which Gobra does not check for overflow. Compute it before the assignment instead",
  parallel: "uses a parallel assignment or multiple return expressions, which Gobra can evaluate after updating an earlier destination",
  inhale: "uses Gobra inhale, which introduces unproven permissions or facts",
};

export type GobraSoundnessKind = keyof typeof problems;

export interface GobraSoundnessProblem {
  file: string;
  line: number;
  kind: GobraSoundnessKind;
  message: string;
}

function annotationMismatch(text: string, go: ScannedGo, gobra: ScannedGo): number | undefined {
  const delimiters = new Set<number>();
  for (const comment of go.comments) {
    if (!comment.annotation) continue;
    delimiters.add(comment.start);
    if (comment.kind === "block") delimiters.add(comment.bodyStart + comment.body.length);
  }
  let start = 0;
  let end = -1;
  for (const match of text.matchAll(/\/\/[ \t\v\f\r\n]?@[ \t\v\f\r\n]*|\/\*[ \t\v\f\r\n]?@[\t\r\f]*|@[ \t\v\f\r\n]?\*\//g)) {
    if (!delimiters.has(match.index)) return match.index;
    if (match.index !== end) start = match.index;
    end = match.index + match[0].length;
    if (match[0].startsWith("@")) {
      while (start > 0 && /[\t\r\f]/.test(text[start - 1]!)) start--;
    }
    const left = text.slice(Math.max(0, start - 2), start);
    const right = text.slice(end, end + 2);
    if (left.endsWith("/") && /^[/*]/.test(right)) return start;
    if (/[#\p{L}\p{Nd}_]$/u.test(left) && /^[\p{L}\p{Nd}_]/u.test(right)) return start;
  }
  if (go !== gobra) {
    for (let i = 0; i < text.length; i++) {
      if (go.code[i] !== gobra.code[i] && /\S/.test(go.code[i]!)) return i;
    }
  }
  return undefined;
}

const proofClause = /^(?:requires|ensures|preserves|invariant|decreases|assert)\b/;
const goStatement = /^(?:return|if|else|for|switch|select|case|default|break|continue|goto|fallthrough|defer|go|var|const|func)\b/;
const goCallOrLabel = /^[\p{L}_][\p{L}\p{Nd}_]*\s*[.([:]/u;
const goAssignment = /(?:\+\+|--|<-|(?<![=<>!])=(?!=|>))/;

function inlineEdit(before: string, body: string): boolean {
  if (!before || /[;{}]$/.test(before) || proofClause.test(body)) return false;
  if (/^(?:@$|as\s+|unfolding\b|(?:addressable|with):)/.test(body)) return false;
  return !/\bfunc$/.test(before) || !/^[\p{L}_][\p{L}\p{Nd}_]*$/u.test(body);
}

function executableAnnotation(go: ScannedGo, gobra: ScannedGo): number | undefined {
  const annotations = go.comments.filter(c => c.annotation);
  for (let i = 0; i < annotations.length; i++) {
    const first = annotations[i]!;
    let end = first.end;
    while (i + 1 < annotations.length && !go.uncommented.slice(end, annotations[i + 1]!.start).trim()) {
      end = annotations[++i]!.end;
    }
    const code = gobra.code.slice(first.start, end);
    const before = go.uncommented.slice(go.uncommented.lastIndexOf("\n", first.start) + 1, first.start).trimEnd();
    if (inlineEdit(before, code.trim())) return first.start;

    let depth = 0;
    let from = 0;
    let ghost: number | undefined;
    for (const token of code.matchAll(/[(){}[\];\n]|$/g)) {
      if (/[({\[]/.test(token[0])) {
        depth++;
        continue;
      }
      if (/[)}\]]/.test(token[0])) {
        if (--depth < 0) return first.start + token.index;
        continue;
      }
      if (depth) continue;
      const raw = gobra.uncommented.slice(first.start + from, first.start + token.index).trim();
      if (token[0] === "\n" && (/^(?:requires|ensures|preserves|invariant|assert|#backend)$/.test(raw)
        || (/[+*/%&|^=<>!.,?:-]$/.test(raw) && !/(?:\+\+|--)$/.test(raw)))) continue;
      const part = code.slice(from, token.index);
      const statement = part.trim();
      const offset = first.start + from + part.search(/\S/);
      from = token.index + 1;
      if (!statement) continue;
      if (/^ghost\b/.test(statement)) {
        const rest = statement.slice(5).trimStart();
        if (!rest || proofClause.test(rest) || /^(?:pure|trusted|opaque|atomic|mayInit|opensInvariants)$/.test(rest)) ghost = offset;
        continue;
      }
      if (proofClause.test(statement) || /^(?:defer\s+)?(?:fold|unfold)\b/.test(statement)) continue;
      if (/^(?:with|addressable):/.test(statement)) continue;
      if (ghost !== undefined && /^(?:(?:pure\s+)?func|var|type|const)\b/.test(statement)) {
        ghost = undefined;
        continue;
      }
      if (goStatement.test(statement) || goCallOrLabel.test(statement) || goAssignment.test(statement)) return offset;
      if (/^[+*/%&|^=<>!.,?:{}(\[\d-]/.test(statement)) return offset;
    }
    if (depth || ghost !== undefined) return ghost ?? first.start;
  }
  return undefined;
}

const endsOperand = (token: GoToken | undefined) => token !== undefined && (token.kind !== "punct" || /[\d)\]}]/.test(token.text));

const integers = new Set(["int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64", "uintptr", "byte", "rune"]);
const predeclared = new Set([
  ...integers, "any", "bool", "comparable", "complex64", "complex128", "error", "float32", "float64", "string",
  "true", "false", "iota", "nil", "append", "cap", "clear", "close", "complex", "copy", "delete", "imag", "len",
  "make", "max", "min", "new", "panic", "print", "println", "real", "recover",
]);

function* declarations(tokens: readonly GoToken[]) {
  for (const [i, token] of tokens.entries()) {
    if (!/^(?:func|pred|spec|type|const|var)$/.test(token.text)) continue;
    const grouped = /^(?:type|const|var)$/.test(token.text) && tokens[i + 1]?.text === "(";
    let depth = 0;
    let name = true;
    for (let j = i + (grouped ? 2 : 1); j < tokens.length; j++) {
      const part = tokens[j]!;
      const prev = tokens[j - 1]!;
      if (!depth && grouped && (prev.text === ";" || (part.line > prev.line && endsOperand(prev)))) name = true;
      if (name && part.kind === "ident") {
        yield { kind: token.text, index: j, name: part };
        if (tokens[j + 1]?.text === ",") { j++; continue; }
        name = false;
      }
      if (!grouped || (!depth && part.text === ")")) break;
      if (part.kind !== "punct") continue;
      if (/[({\[]/.test(part.text)) depth++;
      if (/[)}\]]/.test(part.text)) depth--;
    }
  }
}

function loopCondition(tokens: readonly GoToken[], start: number): GoToken[] {
  let depth = 0;
  let initializer = true;
  for (let i = start; i < tokens.length; i++) {
    const token = tokens[i]!;
    const prev = tokens[i - 1]!;
    if (!depth) {
      if (token.text === "range") return [];
      if (token.text === "{") return tokens.slice(start, i);
      const implicit = i > start && prev.line < token.line && endsOperand(prev);
      if (token.text === ";" || implicit) {
        if (!initializer) return tokens.slice(start, i);
        initializer = false;
        start = token.text === ";" ? i + 1 : i;
      }
    }
    if (token.kind !== "punct") continue;
    if (/[({\[]/.test(token.text)) depth++;
    if (/[)}\]]/.test(token.text)) depth--;
  }
  return [];
}

function risksOverflow(expression: readonly GoToken[], conversions: ReadonlySet<string>): boolean {
  return expression.some(({ text }, index) => {
    const next = expression[index + 1]?.text;
    if (conversions.has(text)) return next === "(";
    if (text === "<") return next === "<";
    if (text === "/") return true;
    if (text !== "-" && text !== "+" && text !== "*") return false;
    if (endsOperand(expression[index - 1])) return true;
    return text === "-" && !/^\d$/.test(next ?? "");
  });
}

function assignmentTarget(tokens: readonly GoToken[], index: number): GoToken[] {
  let start = index;
  while (start > 0) {
    const prev = tokens[start - 1]!;
    if (/^[;{}=]$/.test(prev.text) || (prev.line < tokens[start]!.line && endsOperand(prev))) break;
    start--;
  }
  return tokens.slice(start, index);
}

function multipleExpressions(tokens: readonly GoToken[], start: number): boolean {
  let depth = 0;
  for (let i = start; i < tokens.length; i++) {
    const token = tokens[i]!;
    const previous = tokens[i - 1];
    if (!depth && previous && token.line > previous.line && endsOperand(previous)) break;
    if (token.kind !== "punct") continue;
    if (!depth && token.text === ";") break;
    if (!depth && token.text === ",") return true;
    if (/[({\[]/.test(token.text)) depth++;
    if (/[)}\]]/.test(token.text) && --depth < 0) break;
  }
  return false;
}

export function gobraSoundnessProblems(file: string, text: string, scanned = scanGoSource(text)): GobraSoundnessProblem[] {
  const shown = printedPath(file);
  const found: GobraSoundnessProblem[] = [];
  const refuse = (line: number, kind: GobraSoundnessKind, detail = "") => {
    found.push({ file, line, kind, message: `${shown}:${line}: ${problems[kind]}${detail}` });
  };
  const gobra = gobraSource(file, scanned);
  if (file.endsWith(".go")) {
    const mismatch = annotationMismatch(text, scanned, gobra);
    if (mismatch !== undefined) refuse(text.slice(0, mismatch).split("\n").length, "annotation");
    const executable = executableAnnotation(scanned, gobra);
    if (executable !== undefined) refuse(text.slice(0, executable).split("\n").length, "executable");
  }
  const rawLines = text.split(/\r?\n/);
  const code = gobra.code.split("\n");
  for (const [index, raw] of rawLines.entries()) {
    const line = index + 1;
    if (/##\([^\r\n\u0085\u2028\u2029]*\)/.test(raw)) refuse(line, "directive");
    if (raw.includes("\r")) refuse(line, "line-ending");
    for (const token of code[index]!.match(/#backend|[\p{L}_][\p{L}\p{Nd}_]*/gu) ?? []) {
      if (token === "outline" || token === "assume" || token === "inhale") refuse(line, token);
      if (token === "#backend") refuse(line, "backend-annotation");
      if (token === "float32" || token === "float64") refuse(line, "float");
    }
  }
  const supplemental = /(?:\.gobra|_test\.go|_refute_[^/\\]*\.go)$/.test(file);
  const conversions = new Set(integers);
  for (const { name, kind, index } of declarations(gobra.tokens)) {
    if (kind === "type") {
      conversions.add(name.text);
      let base = index + 1;
      if (gobra.tokens[base]?.text === "=") base++;
      while (gobra.tokens[base]?.text === "(") base++;
      if (integers.has(gobra.tokens[base]?.text ?? "")) refuse(name.line, "named-integer");
    }
    if ((supplemental || scanned.code[name.start] === " ") && predeclared.has(name.text)) refuse(name.line, "shadow", ` ${name.text}`);
  }
  for (const [index, token] of gobra.tokens.entries()) {
    if (token.text === "interface" || token.text === "any") refuse(token.line, "interface");
    if (token.text === "^") refuse(token.line, "complement");
    if (token.text === "for" && risksOverflow(loopCondition(gobra.tokens, index + 1), conversions)) refuse(token.line, "loop-condition");
    if (token.text === "return" && multipleExpressions(gobra.tokens, index + 1)) refuse(token.line, "parallel");
    if (token.text === "=" && gobra.tokens[index + 1]?.text !== "=" && !/^[=!<>]$/.test(gobra.tokens[index - 1]?.text ?? "")) {
      const lhs = assignmentTarget(gobra.tokens, index);
      const discarded = lhs.every(t => t.text === "_" || t.text === ",");
      if (!discarded && gobra.tokens[index + 1]?.text !== "range" && multipleExpressions(lhs, 0)) refuse(token.line, "parallel");
      const target = lhs.map(part => part.text);
      const firstIndex = target.indexOf("[");
      const lastIndex = target.lastIndexOf("]");
      if (firstIndex >= 0 && risksOverflow(lhs.slice(firstIndex + 1, lastIndex), conversions)) refuse(token.line, "assignment-index");
    }
    if (token.text === "decreases") {
      let next = index + 1;
      while (gobra.tokens[next]?.text === "(") next++;
      if (gobra.tokens[next]?.text === "_") refuse(token.line, "termination");
    }
  }
  for (const imp of gobra.imports) {
    if (imp.path === "C") refuse(imp.line, "cgo");
    else if (imp.path === "unsafe") refuse(imp.line, "unsafe");
    else refuse(imp.line, "import");
  }
  if (!gobra.imports.length) {
    const declaration = gobra.tokens.find(token => token.text === "import");
    if (declaration) refuse(declaration.line, "import");
  }
  return found;
}
