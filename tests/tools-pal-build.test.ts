import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { llvmInstall } from "../packages/core/src/backends/pulse-c/index.ts";
import { palLlvmDarwinX64, palLlvmMajor } from "../packages/core/src/backends/pulse-c/llvm.ts";
import { temporary } from "../packages/core/test/support/hermetic.ts";

// The tool set's PAL build installs LLVM on Linux as root. It must do that only through the pulse-c backend's own
// install, which trusts apt.llvm.org's key by its pinned SHA-256 and for that archive alone, never through a script
// that adds a key nothing pinned to apt's global trust.
const repo = fileURLToPath(new URL("..", import.meta.url));

test("PAL's tool set build installs LLVM with the backend's llvmInstall, and nothing that trusts an unpinned key", () => {
  const build = readFileSync(join(repo, "scripts/tools/pal/build.sh"), "utf8");
  assert.match(build, /sh -c "\$LLVM_INSTALL"/);
  for (const banned of ["llvm.sh", "trusted.gpg", "apt-key", "add-apt-repository"]) assert.ok(!build.includes(banned), `build.sh names ${banned}`);
  const pins = execFileSync(process.execPath, [join(repo, "scripts/tools/pal/pins.mjs"), repo], { encoding: "utf8" });
  const printed = /^LLVM_INSTALL='((?:[^']|'\\'')*)'$/m.exec(pins)?.[1]?.replaceAll("'\\''", "'");
  assert.equal(printed, llvmInstall.argv.at(-1));
});

// Homebrew builds no LLVM for Intel macOS, so the darwin-x64 build takes conda-forge's packages of it. It must install
// exactly the files the code pins, each checked by its SHA-256, and never let a solver pick a version at build time.
test("PAL's darwin-x64 build installs LLVM only from the pinned conda-forge files, offline, with no channel to resolve from", () => {
  for (const { url, sha256 } of palLlvmDarwinX64.packages) {
    assert.match(url, /^https:\/\/conda\.anaconda\.org\/conda-forge\/(osx-64|noarch)\/[^/]+\.conda$/);
    assert.match(sha256, /^[0-9a-f]{64}$/);
  }
  for (const name of ["llvmdev", "clangdev", "libclang-cpp"]) {
    const pinned = new RegExp(`/osx-64/${name}-${palLlvmMajor}\\.[0-9.]+-[^/]+\\.conda$`);
    assert.ok(palLlvmDarwinX64.packages.some(({ url }) => pinned.test(url)), `no pinned ${name} of LLVM ${palLlvmMajor}`);
  }
  const build = readFileSync(join(repo, "scripts/tools/pal/build.sh"), "utf8");
  const installs = build.split("\n").filter(line => line.includes("micromamba\" create") || /micromamba" (install|update)/.test(line));
  assert.equal(installs.length, 1);
  assert.match(installs[0]!, /--offline/);
  assert.match(installs[0]!, /--file "\$work\/conda\/explicit\.txt"/);
  assert.doesNotMatch(installs[0]!, / (-c|--channel) /);
  const pins = execFileSync(process.execPath, [join(repo, "scripts/tools/pal/pins.mjs"), repo], { encoding: "utf8" });
  const printed = /^LLVM_CONDA='([^']*)'$/m.exec(pins)?.[1];
  assert.equal(printed, palLlvmDarwinX64.packages.map(({ url, sha256 }) => `${url} ${sha256}`).join("\n"));
});

test("the darwin-x64 build copies the license files of each conda package it bundles a file of, and stops on a file no package installed", () => {
  const root = temporary("conda-licenses-");
  const environment = join(root, "env");
  const stage = join(root, "stage");
  mkdirSync(join(environment, "conda-meta"), { recursive: true });
  mkdirSync(join(root, "pkgs/libzstd/info/licenses"), { recursive: true });
  mkdirSync(join(root, "pkgs/clang/info/licenses/clang"), { recursive: true });
  writeFileSync(join(root, "pkgs/libzstd/info/licenses/LICENSE"), "zstd's license\n");
  writeFileSync(join(root, "pkgs/clang/info/licenses/clang/LICENSE.TXT"), "Clang's license\n");
  writeFileSync(join(environment, "conda-meta/zstd-1.6.0-h0.json"), JSON.stringify({ name: "zstd", version: "1.6.0", build: "h0", license: "BSD-3-Clause", files: ["lib/libzstd.1.dylib", "lib/libzstd.dylib"], extracted_package_dir: join(root, "pkgs/libzstd") }));
  writeFileSync(join(environment, "conda-meta/clang-23-23.1.7-h1.json"), JSON.stringify({ name: "clang-23", version: "23.1.7", build: "h1", license: "Apache-2.0 WITH LLVM-exception", files: ["bin/clang-23", "lib/clang/23/include/stddef.h"], extracted_package_dir: join(root, "pkgs/clang") }));
  mkdirSync(join(stage, "lib/clang/23/include"), { recursive: true });
  mkdirSync(join(stage, "licenses"));
  writeFileSync(join(stage, "lib/libzstd.1.dylib"), "");
  writeFileSync(join(stage, "lib/clang/23/include/stddef.h"), "");
  const script = join(repo, "scripts/tools/pal/conda-licenses.mjs");

  const ok = spawnSync(process.execPath, [script, environment, stage], { encoding: "utf8" });
  assert.equal(ok.status, 0, ok.stderr);
  assert.equal(readFileSync(join(stage, "licenses/zstd/LICENSE"), "utf8"), "zstd's license\n");
  assert.equal(readFileSync(join(stage, "licenses/clang-23/clang/LICENSE.TXT"), "utf8"), "Clang's license\n");
  assert.equal(readFileSync(join(stage, "licenses/conda.txt"), "utf8"), "clang-23 23.1.7 h1: Apache-2.0 WITH LLVM-exception\nzstd 1.6.0 h0: BSD-3-Clause\n");

  writeFileSync(join(stage, "lib/libiconv.2.dylib"), "");
  const stray = spawnSync(process.execPath, [script, environment, stage], { encoding: "utf8" });
  assert.equal(stray.status, 1);
  assert.match(stray.stderr, /lib\/libiconv\.2\.dylib, which no conda package installed/);
});
