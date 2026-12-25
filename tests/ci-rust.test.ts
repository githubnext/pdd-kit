import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { delimiter, join } from "node:path";
import { test } from "node:test";

import { temporary } from "../packages/core/test/support/hermetic.ts";

const github = join(import.meta.dirname, "..", ".github");
const skip = process.platform === "win32" ? "the stand-in for rustup is a shell script" : false;

/** What install-rust.sh ran rustup with, for a pin file holding `pin`, or the checked-in one. */
function install(args: string[], pin?: string) {
  const root = temporary("pdd-kit-ci-rust-");
  for (const folder of ["scripts", "rust"]) mkdirSync(join(root, folder));
  cpSync(join(github, "scripts", "install-rust.sh"), join(root, "scripts", "install-rust.sh"));
  writeFileSync(join(root, "rust", "rust-toolchain.toml"), pin ?? readFileSync(join(github, "rust", "rust-toolchain.toml"), "utf8"));
  const log = join(root, "log");
  writeFileSync(join(root, "rustup"), `#!/bin/sh\necho "$*" >> '${log}'\n`, { mode: 0o755 });
  const ran = spawnSync("bash", ["--norc", "--noprofile", join(root, "scripts", "install-rust.sh"), ...args], { encoding: "utf8", env: { ...process.env, PATH: `${root}${delimiter}${process.env.PATH}` } });
  return { status: ran.status, out: `${ran.stdout}${ran.stderr}`, rustup: existsSync(log) ? readFileSync(log, "utf8").trim().split("\n") : [] };
}

test("CI installs the exact Rust its pin names, with what a job adds, and makes it the default", { skip }, () => {
  const ran = install(["--component", "clippy"]);
  assert.equal(ran.status, 0, ran.out);
  const version = /^toolchain install (\d+\.\d+\.\d+) --profile minimal --no-self-update --component clippy$/.exec(ran.rustup[0]!)?.[1];
  assert.ok(version, ran.rustup[0]);
  assert.deepEqual(ran.rustup.slice(1), [`default ${version}`]);
});

test("a pin that names no exact version stops before rustup runs", { skip }, () => {
  for (const channel of ["stable", "1.101", "nightly-2026-12-01"]) {
    const ran = install([], `[toolchain]\nchannel = "${channel}"\n`);
    assert.equal(ran.status, 1, channel);
    assert.match(ran.out, /names no exact Rust version/);
    assert.deepEqual(ran.rustup, [], channel);
  }
});

test("only the source install, which stands for a contributor's machine, takes whatever Rust is stable", () => {
  const floating = readdirSync(join(github, "workflows")).filter(file => /rustup (?:default|toolchain install) stable/.test(readFileSync(join(github, "workflows", file), "utf8")));
  assert.deepEqual(floating, ["source-install.yml"]);
});
