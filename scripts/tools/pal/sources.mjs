// What PAL's build needs to ship the source of a library it bundles, for conda-licenses.mjs (darwin-x64) and
// msys2-sources.mjs (Windows).

/**
 * Whether a package's licenses ask the release to carry its source beside the binary: some license, read as an SPDX
 * expression (AND binds tighter than OR), can't be met without a GPL-family license (GPL, LGPL or AGPL, SPDX or the
 * loose names conda-forge sometimes records, such as "LGPLv2.1"). GCC's runtime library exception frees what it covers.
 * MSYS2's "spdx:" prefix is dropped, and a "documentation:" license covers only documentation, which the package
 * doesn't ship. A license that is missing, empty or not well formed (unbalanced parentheses, or an empty alternative or
 * part, as "spdx:" alone or "LGPL-2.1-only OR ") fails closed: it asks for the source.
 */
export function needsSource(licenses) {
  return licenses.some(license => {
    if (typeof license !== "string" || license.trim() === "") return true;
    if (license.startsWith("documentation:")) return false;
    try {
      return copyleft(license.replace(/^spdx:/, ""));
    } catch {
      return true;
    }
  });
}

/** Whether the expression can't be met without a GPL-family license; it throws on unbalanced parentheses and on an empty expression, alternative or part. */
function copyleft(expression) {
  let text = expression.trim();
  while (text.startsWith("(") && closing(text, 0) === text.length - 1) text = text.slice(1, -1).trim();
  if (text === "") throw new Error("an empty license expression");
  const choices = topLevel(text, "OR");
  if (choices.length > 1) return choices.every(copyleft);
  const parts = topLevel(text, "AND");
  if (parts.length > 1) return parts.some(copyleft);
  if (/\bWITH\s+GCC-exception\b/i.test(text)) return false;
  return /GPL/i.test(text);
}

/** The index of the parenthesis that closes the one at `open`. */
function closing(text, open) {
  let depth = 0;
  for (let i = open; i < text.length; i++) {
    if (text[i] === "(") depth++;
    else if (text[i] === ")" && --depth === 0) return i;
  }
  throw new Error(`unbalanced parentheses in ${text}`);
}

/** `text` split at each `operator` outside parentheses. */
function topLevel(text, operator) {
  const pieces = [];
  const at = new RegExp(`^\\s${operator}\\s`, "i");
  let depth = 0;
  let from = 0;
  for (let i = 0; i < text.length; i++) {
    if (text[i] === "(") depth++;
    else if (text[i] === ")" && --depth < 0) throw new Error(`unbalanced parentheses in ${text}`);
    else if (depth === 0 && at.test(text.slice(i, i + operator.length + 2))) {
      pieces.push(text.slice(from, i));
      from = i + operator.length + 2;
    }
  }
  if (depth !== 0) throw new Error(`unbalanced parentheses in ${text}`);
  pieces.push(text.slice(from));
  return pieces;
}

/**
 * licenses/<package>/SOURCE.txt for a library the package bundles under the LGPL: where its exact source is, which the
 * tool set release carries, and that the person may relink.
 */
export function sourceNote({ name, version, license, origin, files, sources }) {
  return [
    `${name} ${version} (${license}), ${origin}, is in this package as ${files.join(", ")}.`,
    "Its complete source is in the same pdd-kit tool set release as this package, unchanged:",
    ...sources.map(source => `- ${source.file}, from ${source.url}, SHA-256 ${source.sha256}`),
    `You may modify ${name} and relink: build it from this source, changed or not, and put your build in place of`,
    `${files.join(", ")}. The programs here load it as a shared library, so they use yours with no other change.`,
    "",
  ].join("\n");
}
