import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";

import { ToolInstallStop } from "../src/backends/install.ts";
import { pulseC } from "../src/backends/pulse-c/index.ts";
import { pinnedRustupInit, requirePinnedRustup, rustupInstallLines, type RustupInitPin } from "../src/backends/rustup.ts";
import { verusTool } from "../src/backends/verus/bundle.ts";
import { verus } from "../src/backends/verus/index.ts";
import { rustupPin } from "../src/backends/verus/release.ts";
import { removeTestFolder } from "./support/test-folders.ts";

const posix = process.platform === "linux" || process.platform === "darwin";
const here = pinnedRustupInit(process.platform, process.arch);
const noRustupHere = ["/usr/bin/rustup", "/bin/rustup"].every(path => !existsSync(path));
const skipInstall = posix && here !== undefined && noRustupHere ? false : "needs a Linux or macOS machine rustupPin pins, with no rustup in /usr/bin or /bin";

/** A stand-in rustup-init that writes the words it ran with to $MARK. */
const standIn = '#!/bin/sh\nprintf "%s " "$@" > "$MARK"\n';

/**
 * Runs the install lines for `pin` with a mirror holding the stand-in as `pin`'s rustup-init for this machine, and a PATH
 * without rustup: what they exit with and print, and the words the stand-in ran with, when it ran.
 */
function install(pin: RustupInitPin) {
  const root = mkdtempSync(join(tmpdir(), "pdd-kit-rustup-"));
  try {
    const folder = join(root, "archive", pin.version, here!.triple);
    mkdirSync(folder, { recursive: true });
    writeFileSync(join(folder, "rustup-init"), standIn);
    chmodSync(join(folder, "rustup-init"), 0o644);
    const mark = join(root, "ran");
    const run = spawnSync("sh", ["-c", rustupInstallLines("rustup", "none", pin).join("\n")], {
      encoding: "utf8",
      env: { PATH: join(root, "no-such-folder") + ":/usr/bin:/bin", HOME: root, MARK: mark, RUSTUP_UPDATE_ROOT: pathToFileURL(root).href },
    });
    return { code: run.status, stderr: run.stderr, ran: existsSync(mark) ? readFileSync(mark, "utf8").trim() : undefined };
  } finally {
    removeTestFolder(root);
  }
}

const standInSha256 = createHash("sha256").update(standIn).digest("hex");
const onlyHere = (sha256: string): RustupInitPin => ({ version: "9.9.9", init: { [`${process.platform}-${process.arch}`]: { triple: here?.triple ?? "", sha256 } } });

test("rustup-init is pinned for six platforms, each by its target triple and the SHA-256 its release lists, as the pool images pin it", () => {
  assert.deepEqual(Object.fromEntries(Object.entries(rustupPin.init).map(([platform, init]) => [platform, init.triple])), {
    "linux-x64": "x86_64-unknown-linux-gnu",
    "linux-arm64": "aarch64-unknown-linux-gnu",
    "darwin-arm64": "aarch64-apple-darwin",
    "darwin-x64": "x86_64-apple-darwin",
    "win32-x64": "x86_64-pc-windows-msvc",
    "win32-arm64": "aarch64-pc-windows-msvc",
  });
  assert.equal(rustupPin.init["linux-x64"].sha256, "b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55");
  assert.equal(rustupPin.init["linux-x64"].sha256, rustupPin.sha256, "the Linux pool image's rustup-init is the one pdd-kit installs");
  assert.equal(rustupPin.init["win32-x64"].sha256, rustupPin.windows.sha256, "the Windows pool image's rustup-init is the one pdd-kit installs");
  assert.equal(pinnedRustupInit("freebsd", "x64"), undefined);
  const lines = rustupInstallLines("rustup", "none").join("\n");
  for (const init of Object.values(rustupPin.init)) assert.ok(lines.includes(`triple=${init.triple} pinned=${init.sha256} ;;`), init.triple);
  assert.ok(lines.includes('"${RUSTUP_UPDATE_ROOT:-https://static.rust-lang.org/rustup}/archive/$version/$triple/rustup-init$exe"'));
  assert.ok(lines.includes(`version=${rustupPin.version}`));
});

test("a rustup-init whose SHA-256 isn't the pinned one stops the install before it runs", { skip: skipInstall }, () => {
  const wrong = "0".repeat(64);
  const { code, stderr, ran } = install(onlyHere(wrong));
  assert.equal(code, 1);
  assert.match(stderr, new RegExp(`rustup-init 9\\.9\\.9 for ${here!.triple} has SHA-256 ${standInSha256}, not the ${wrong} pdd-kit pins, so it didn't run`));
  assert.equal(ran, undefined);
});

test("a rustup-init with the pinned SHA-256 runs with the flags rustup's own install script passes", { skip: skipInstall }, () => {
  const { code, stderr, ran } = install(onlyHere(standInSha256));
  assert.equal(code, 0, stderr);
  assert.equal(ran, "-y --no-modify-path --default-toolchain none");
});

test("a machine the pin has no rustup-init for stops the install before anything is downloaded", { skip: !(posix && noRustupHere) && "needs a Linux or macOS machine with no rustup in /usr/bin or /bin" }, () => {
  const run = spawnSync("sh", ["-c", rustupInstallLines("rustup", "none", { version: "9.9.9", init: {} }).join("\n")], { encoding: "utf8", env: { PATH: "/nonexistent:/usr/bin:/bin", RUSTUP_UPDATE_ROOT: "file:///nonexistent" } });
  assert.equal(run.status, 1);
  assert.match(run.stderr, /^pdd-kit pins no rustup-init of rustup 9\.9\.9 for this machine \([^)]+\), so nothing was installed: install rustup, then run this again$/m);
});

test("pdd-kit's own install stops with ToolInstallStop where it would need rustup-init and pins none, and goes ahead where rustup is on PATH", () => {
  const stop = (() => {
    try {
      requirePinnedRustup("verus", "1.0", "rustup", { PATH: "" }, "freebsd", "x64");
    } catch (error) {
      return error;
    }
  })();
  assert.ok(stop instanceof ToolInstallStop);
  assert.equal(stop.message, "verus 1.0 needs rustup, which isn't on PATH, and pdd-kit pins no rustup-init of rustup 1.29.3 for freebsd-x64, so nothing was installed: install rustup, then run this again.");
  assert.doesNotThrow(() => requirePinnedRustup("verus", "1.0", "rustup", { PATH: "" }, "linux", "arm64"));
  if (!posix) return;
  const bin = mkdtempSync(join(tmpdir(), "pdd-kit-rustup-path-"));
  try {
    writeFileSync(join(bin, "rustup"), "#!/bin/sh\n");
    chmodSync(join(bin, "rustup"), 0o755);
    assert.doesNotThrow(() => requirePinnedRustup("verus", "1.0", "rustup", { PATH: bin }, "freebsd", "x64"));
  } finally {
    removeTestFolder(bin);
  }
});

test("every rustup install pdd-kit runs, prints or writes into CI is the pinned, checked rustup-init, never rustup's install script from sh.rustup.rs", () => {
  const commands = [...verus.setup.install, ...pulseC.setup.install, ...verus.ci.install.map(step => step.run), ...pulseC.ci.install.map(step => step.run), ...verusTool.install("")];
  const text = JSON.stringify(commands);
  assert.doesNotMatch(text, /sh\.rustup\.rs/);
  assert.doesNotMatch(JSON.stringify([verusTool.hosts, pulseC]), /sh\.rustup\.rs/);
  const rustups = commands.map(command => command.argv.join(" ")).filter(command => command.includes("rustup-init"));
  assert.equal(rustups.length, 4, "verus's and pulse-c's setup, pulse-c's CI step and verus's own install");
  for (const command of rustups) assert.match(command, /\[ "\$\{sum%% \*\}" = "\$pinned" \] \|\| \{ echo "rustup-init \$version for \$triple has SHA-256/);
});
