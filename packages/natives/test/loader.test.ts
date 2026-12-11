import assert from "node:assert/strict";
import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";

import { writeJsBinding } from "@napi-rs/cli";

import { temporary } from "../../core/test/support/hermetic.ts";

const natives = fileURLToPath(new URL("..", import.meta.url));
const outputs: string[] = [];
after(() => {
  for (const output of outputs) rmSync(output, { recursive: true, force: true });
});

/**
 * The loader `napi build` writes as packages/natives/index.js: napi-rs's own template, filled in with this package's
 * name, version, binary name and module format, and the exports index.d.ts declares, in its order.
 */
async function generatedLoader(): Promise<string> {
  const manifest = JSON.parse(readFileSync(join(natives, "package.json"), "utf8"));
  const declared = readFileSync(join(natives, "index.d.ts"), "utf8");
  const idents = [...declared.matchAll(/^export declare (?:function|const|class|enum) (\w+)/gm)].map(match => match[1]!).filter(name => name !== "__napiBindingTarget");
  const output = temporary("pdd-kit-natives-loader-");
  outputs.push(output);
  await writeJsBinding({
    platform: true,
    idents,
    esm: /\s--esm\b/.test(manifest.scripts.build),
    binaryName: manifest.napi.binaryName,
    packageName: manifest.napi.packageName ?? manifest.name,
    version: manifest.version,
    outputDir: output,
  });
  return readFileSync(join(output, "index.js"), "utf8");
}

/** Where `loader` first differs from `generated`, by line, or nothing when the two are the same text. */
function drift(loader: string, generated: string): string | undefined {
  if (loader === generated) return undefined;
  const ours = loader.split("\n");
  const theirs = generated.split("\n");
  const at = ours.findIndex((line, index) => line !== theirs[index]);
  const line = at === -1 ? ours.length : at;
  return `line ${line + 1} is ${JSON.stringify(ours[line] ?? "(the end)")} where napi build writes ${JSON.stringify(theirs[line] ?? "(the end)")}`;
}

test("index.js is the loader napi build writes for this package, byte for byte", async () => {
  const found = drift(readFileSync(join(natives, "index.js"), "utf8"), await generatedLoader());
  assert.equal(found, undefined, `packages/natives/index.js differs from what napi build writes: ${found}. It is generated, so don't edit it: run npm run build:native, which writes it again, and commit what it wrote.`);
});

test("a loader edited by hand differs from what napi build writes, at the line edited", async () => {
  const generated = await generatedLoader();
  const lines = generated.split("\n");
  const edited = [...lines.slice(0, 10), `${lines[10]} `, ...lines.slice(11)].join("\n");
  assert.equal(drift(edited, generated), `line 11 is ${JSON.stringify(`${lines[10]} `)} where napi build writes ${JSON.stringify(lines[10])}`);
  assert.equal(drift(lines.slice(0, -2).join("\n"), generated), `line ${lines.length - 1} is "(the end)" where napi build writes ${JSON.stringify(lines.at(-2))}`);
});
