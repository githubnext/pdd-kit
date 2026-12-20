import { gobraCode, scanGoSource, type GoComment, type ScannedGo } from "../../workflows/lib/go-lex.ts";
import type { SourceMarker } from "../types.ts";
import { gobraSoundnessProblems, type GobraSoundnessKind } from "./soundness.ts";

export { scanGoSource, type GoComment, type ScannedGo };

export function gobraContractClauses(text: string, file = "source.go"): string[] {
  const specs = file.endsWith(".gobra") ? text : scanGoSource(text).comments.filter(c => c.annotation).map(c => c.body).join("\n");
  const { code, uncommented } = scanGoSource(specs);
  const clauses: string[] = [];
  let from = 0;
  let clause: string | undefined;
  for (const separator of code.matchAll(/[;\n]|$/g)) {
    const keyword = /^\s*(?:requires|ensures|preserves)(?![\p{L}\p{Nd}_])/u.exec(code.slice(from, separator.index));
    if (keyword) {
      clause = "";
      from += keyword[0].length;
    }
    if (clause !== undefined) {
      const part = uncommented.slice(from, separator.index).trim();
      if (part) clause += (clause ? " " : "") + part;
      if (separator[0] !== "\n" || /[\p{L}\p{Nd}_\])}"'`]$/u.test(clause)) {
        if (clause) clauses.push(clause);
        clause = undefined;
      }
    }
    from = separator.index + 1;
  }
  return clauses;
}

const soundnessMarkerNames: Record<GobraSoundnessKind, string> = {
  directive: "in-file Gobra CLI directive ##(...)",
  annotation: "misplaced Gobra annotation delimiter",
  executable: "executable Go in a Gobra annotation",
  "line-ending": "lone carriage return",
  "named-integer": "named integer type",
  interface: "interface equality",
  complement: "width-dependent bitwise operation",
  outline: "outline",
  "loop-condition": "unchecked loop condition",
  float: "float32/float64",
  "backend-annotation": "#backend[...]",
  cgo: 'import "C" (cgo)',
  import: "unverified import",
  unsafe: 'import "unsafe"',
  assume: "assume",
  termination: "decreases _",
  shadow: "shadowed predeclared name",
  "assignment-index": "unchecked assignment index",
  parallel: "parallel assignment or return",
  inhale: "inhale",
};

export function gobraMarkers(text: string, file = "source.go"): SourceMarker[] {
  const rawLines = text.split("\n");
  const scanned = scanGoSource(text);
  const markers: SourceMarker[] = gobraSoundnessProblems(file, text, scanned).map(problem => ({
    line: problem.line,
    marker: soundnessMarkerNames[problem.kind],
    text: rawLines[problem.line - 1]!.trim(),
  }));
  for (const [index, code] of gobraCode(file, scanned).split("\n").entries()) {
    for (const marker of code.match(/[\p{L}_][\p{L}\p{Nd}_]*/gu) ?? []) {
      if (marker === "trusted" || marker === "axiom") markers.push({ line: index + 1, marker, text: rawLines[index]!.trim() });
    }
  }
  return markers;
}
