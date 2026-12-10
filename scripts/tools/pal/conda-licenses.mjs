// Copies into <stage>/licenses/ the license files of each conda package that PAL's package bundles a file of, when the
// package's LLVM came from conda-forge (darwin-x64): `node conda-licenses.mjs <conda environment> <stage>`.
// Each library in the package's lib/, and each of Clang's builtin headers under lib/clang/, is matched to the package that
// installed a file of that path in the environment (its conda-meta records), and that package's own license files
// (info/licenses/ in micromamba's package cache) go to licenses/<package>/, with conda.txt listing each package, version and
// license. A bundled file that no package installed, or a package with no license file, stops the build.
import { cpSync, existsSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, relative } from "node:path";

const [environment, stage] = process.argv.slice(2);
const owners = new Map();
for (const record of readdirSync(join(environment, "conda-meta")).filter(name => name.endsWith(".json"))) {
  const conda = JSON.parse(readFileSync(join(environment, "conda-meta", record), "utf8"));
  for (const file of conda.files) owners.set(file, conda);
}
const bundled = readdirSync(join(stage, "lib")).filter(name => name.endsWith(".dylib")).map(name => `lib/${name}`);
if (existsSync(join(stage, "lib/clang"))) {
  for (const entry of readdirSync(join(stage, "lib/clang"), { recursive: true, withFileTypes: true })) {
    if (entry.isFile()) bundled.push(relative(stage, join(entry.parentPath, entry.name)));
  }
}
const used = new Map();
const missing = [];
for (const file of bundled) {
  const conda = owners.get(file);
  if (conda) used.set(conda.name, conda);
  else missing.push(`${file}, which no conda package installed`);
}
for (const conda of used.values()) {
  const licenses = join(conda.extracted_package_dir ?? "", "info/licenses");
  if (!conda.extracted_package_dir || !existsSync(licenses) || readdirSync(licenses).length === 0) missing.push(`${conda.name}, which has no license file`);
  else cpSync(licenses, join(stage, "licenses", conda.name), { recursive: true });
}
if (missing.length > 0) {
  process.stderr.write(`conda-licenses.mjs: no license found for ${missing.join("; ")}\n`);
  process.exit(1);
}
const rows = [...used.values()].map(conda => `${conda.name} ${conda.version} ${conda.build}: ${conda.license}`);
writeFileSync(join(stage, "licenses", "conda.txt"), `${rows.sort().join("\n")}\n`);
