export interface GoComment {
  line: number;
  start: number;
  end: number;
  kind: "line" | "block";
  annotation: boolean;
  raw: string;
  bodyStart: number;
  body: string;
}

export interface GoImport {
  path: string;
  line: number;
}

export interface ScannedGo {
  code: string;
  uncommented: string;
  comments: GoComment[];
  imports: GoImport[];
  tokens: GoToken[];
}

export interface GoMasked {
  code: string;
  uncommented: string;
  comments: { line: number; text: string }[];
}

export interface GoToken {
  kind: "ident" | "string" | "rune" | "punct";
  text: string;
  line: number;
  start: number;
}

function unquoteGoString(lit: string): string {
  const content = lit.slice(1, -1);
  if (lit.startsWith("`")) return content.replace(/\r/g, "");
  return content.replace(/\\(?:[0-7]{3}|x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}|.)/g, escape => {
    if (escape.length === 2) return escape;
    const value = /[0-7]/.test(escape[1]!) ? parseInt(escape.slice(1), 8) : parseInt(escape.slice(2), 16);
    return value <= 0x10ffff ? String.fromCodePoint(value) : escape;
  });
}

function parseGoImports(tokens: readonly GoToken[]): GoImport[] {
  const imports: GoImport[] = [];
  for (let i = 0; i < tokens.length; i++) {
    if (tokens[i]!.text !== "import") continue;
    const grouped = tokens[i + 1]?.text === "(";
    if (grouped) i++;
    while (++i < tokens.length) {
      const token = tokens[i]!;
      if (token.text === ")") break;
      if (token.text === ";") continue;
      if (token.text === "importRequires") {
        while (i + 1 < tokens.length) {
          const part = tokens[++i]!;
          if (part.text === ";") break;
          if (tokens[i + 1]?.line !== part.line && (part.kind !== "punct" || /[\d)\]}]/.test(part.text))) break;
        }
        continue;
      }
      const path = token.kind === "ident" || token.text === "." ? tokens[++i] : token;
      if (path?.kind !== "string") break;
      imports.push({ path: unquoteGoString(path.text), line: path.line });
      if (!grouped) break;
    }
  }
  return imports;
}

export function scanGoSource(text: string): ScannedGo {
  const codeChars: string[] = [];
  const plainChars: string[] = [];
  const comments: GoComment[] = [];
  const tokens: GoToken[] = [];
  let line = 1;
  let i = 0;

  const blank = (slice: string) => slice.replace(/[^\r\n]/g, " ");
  const identifier = /[\p{L}_][\p{L}\p{Nd}_]*/uy;

  while (i < text.length) {
    const ch = text[i]!;
    const next = text[i + 1];

    if (ch === "/" && (next === "/" || next === "*")) {
      const start = i;
      const startLine = line;
      const kind = next === "/" ? "line" : "block";
      i += 2;
      if (kind === "line") {
        while (i < text.length && text[i] !== "\n" && !text.startsWith("\r\n", i)) i++;
      } else {
        while (i < text.length && !text.startsWith("*/", i)) {
          if (text[i] === "\n") line++;
          i++;
        }
        if (i < text.length) i += 2;
      }
      const raw = text.slice(start, i);
      const masked = blank(raw);
      codeChars.push(masked);
      plainChars.push(masked);
      const open = /^\/[/*][ \t\v\f\r\n]?@/.exec(raw);
      const close = kind === "line" ? i : start + (/@[ \t\v\f\r\n]?\*\/$/.exec(raw)?.index ?? 0);
      const bodyStart = start + (open?.[0].length ?? 0);
      const annotation = open !== null && bodyStart <= close;
      comments.push({ start, end: i, line: startLine, kind, raw, annotation, bodyStart, body: annotation ? text.slice(bodyStart, close) : "" });
      continue;
    }

    if (ch === "`") {
      const start = i;
      const startLine = line;
      i++;
      while (i < text.length && text[i] !== "`") {
        if (text[i] === "\n") line++;
        i++;
      }
      if (i < text.length) i++;
      const lit = text.slice(start, i);
      codeChars.push(blank(lit));
      plainChars.push(lit);
      tokens.push({ kind: "string", text: lit, line: startLine, start });
      continue;
    }

    if (ch === '"' || ch === "'") {
      const quote = ch;
      const start = i;
      const startLine = line;
      i++;
      while (i < text.length && text[i] !== quote && text[i] !== "\n") {
        if (text[i] === "\\" && i + 1 < text.length && text[i + 1] !== "\n") i += 2;
        else i++;
      }
      if (i < text.length && text[i] === quote) i++;
      const lit = text.slice(start, i);
      codeChars.push(blank(lit));
      plainChars.push(lit);
      tokens.push({ kind: quote === '"' ? "string" : "rune", text: lit, line: startLine, start });
      continue;
    }

    if (ch === "\n") {
      line++;
      codeChars.push(ch);
      plainChars.push(ch);
      i++;
      continue;
    }

    if (ch === " " || ch === "\t" || ch === "\r") {
      codeChars.push(ch);
      plainChars.push(ch);
      i++;
      continue;
    }

    identifier.lastIndex = i;
    const word = identifier.exec(text)?.[0];
    if (word) {
      i += word.length;
      codeChars.push(word);
      plainChars.push(word);
      tokens.push({ kind: "ident", text: word, line, start: i - word.length });
      continue;
    }

    codeChars.push(ch);
    plainChars.push(ch);
    tokens.push({ kind: "punct", text: ch, line, start: i });
    i++;
  }

  return {
    code: codeChars.join(""),
    uncommented: plainChars.join(""),
    comments,
    tokens,
    imports: parseGoImports(tokens),
  };
}

export function gobraSource(file: string, scanned: ScannedGo): ScannedGo {
  if (!file.endsWith(".go")) return scanned;
  const parts: string[] = [];
  let from = 0;
  for (const comment of scanned.comments) {
    if (!comment.annotation) continue;
    parts.push(scanned.uncommented.slice(from, comment.bodyStart), comment.body);
    from = comment.bodyStart + comment.body.length;
  }
  if (!parts.length) return scanned;
  parts.push(scanned.uncommented.slice(from));
  return scanGoSource(parts.join(""));
}

export function gobraCode(file: string, scanned: ScannedGo): string {
  return gobraSource(file, scanned).code;
}

export function maskGoSource(text: string): GoMasked {
  const scanned = scanGoSource(text);
  return {
    code: scanned.code,
    uncommented: scanned.uncommented,
    comments: scanned.comments
      .filter(comment => comment.kind === "line")
      .map(comment => ({ line: comment.line, text: comment.raw })),
  };
}
