// What PAL's build needs to ship the source of a library it bundles, for conda-licenses.mjs (darwin-x64) and
// msys2-sources.mjs (Windows).

/**
 * Whether a package's licenses ask the release to carry its source beside the binary: some license is the LGPL or the
 * GPL with no other choice in its expression, and not GCC's runtime library exception. Each license is an SPDX
 * expression as conda-forge and MSYS2 record them; MSYS2's "spdx:" prefix is dropped, and a "documentation:" license
 * covers only documentation, which the package doesn't ship.
 */
export function needsSource(licenses) {
  return licenses.some(license => {
    if (license.startsWith("documentation:")) return false;
    return license
      .replace(/^spdx:/, "")
      .split(/\s+OR\s+/)
      .every(choice => /\bL?GPL-/.test(choice.replace(/\bGPL-[0-9.]+(-only|-or-later)?\s+WITH\s+GCC-exception-[0-9.]+/g, "")));
  });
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
