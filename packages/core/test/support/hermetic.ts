/**
 * Folders for tests that don't depend on the machine running them. Loaded first in every test file's process, this
 * module gives the process a temporary folder of its own, behind a link, and points TMPDIR (TEMP and TMP on Windows) at
 * the link. A test makes each folder it needs through the functions below, never under the runner's temporary folder
 * or home directly, which the hermetic-tests class guard (HT-3) checks.
 *
 * The folder is behind a link because macOS's /var is a link to /private/var: a path a test makes there and the real
 * path a tool reports for it must compare as the same, on every machine, not only on a Mac.
 */
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join } from "node:path";
import type { TestContext } from "node:test";

const windows = process.platform === "win32";

// A test file's process inherits the folder its runner made here: its own goes beside that one, not inside, so a path
// doesn't grow at each level.
const inherited = tmpdir();
const parent = basename(inherited) === "link" && basename(dirname(inherited)).startsWith("pdd-kit-tmp-") ? dirname(dirname(inherited)) : inherited;
const own = mkdtempSync(join(parent, "pdd-kit-tmp-"));
const linked = join(own, "link");
mkdirSync(join(own, "real"));
// A junction on Windows, which needs no privilege to make; elsewhere the type is ignored.
symlinkSync(join(own, "real"), linked, "junction");
for (const name of windows ? ["TEMP", "TMP"] : ["TMPDIR"]) process.env[name] = linked;
process.on("exit", () => {
  try {
    rmSync(own, { recursive: true, force: true });
  } catch {
    // A folder a test left unreadable stays behind, as it would have in the runner's temporary folder.
  }
});

/**
 * Removes `folder` once `t` is done, after every after hook it registered: Node runs those in the order they were added,
 * so a hook a helper adds after the folder is made (restoring a mode it changed there, say) still finds the folder.
 * Node aborts a test's signal last, as it cleans the test up.
 */
function removedWith(t: TestContext, folder: string): string {
  t.signal.addEventListener("abort", () => {
    try {
      rmSync(folder, { recursive: true, force: true, maxRetries: 10 });
    } catch {
      // A folder the test left unreadable stays behind, as it would have in the runner's temporary folder.
    }
  }, { once: true });
  return folder;
}

/** A new, empty folder for `t`, in this process's temporary folder, removed once the test is done. */
export function temporary(t: TestContext, prefix = "pdd-kit-test-"): string {
  return removedWith(t, mkdtempSync(join(linked, prefix)));
}

/**
 * A home for the processes `t` starts, to set as their HOME (and USERPROFILE on Windows), so nothing in the person's
 * home reaches them. It holds a git identity, so a test can commit, and empty shell start-up files: on Debian and
 * Ubuntu, `bash -c` reads ~/.bashrc when its stdin is a socket, as it is with Node's default stdio for a child.
 */
export function home(t: TestContext): string {
  const folder = temporary(t, "pdd-kit-home-");
  writeFileSync(join(folder, ".gitconfig"), "[user]\n\tname = pdd-kit tests\n\temail = tests@example.com\n");
  for (const file of [".bashrc", ".profile"]) writeFileSync(join(folder, file), "");
  return folder;
}

/**
 * A new folder for `t` with a short path, for a Unix socket, removed once the test is done. A socket's whole path must
 * fit in 104 bytes on macOS and 108 on Linux, which a folder in a long temporary folder can exceed; /tmp/pk-XXXXXX
 * leaves 90 bytes for the rest. On Windows, whose named pipes have no such limit, it's in this process's temporary folder.
 */
export function shortSocketFolder(t: TestContext): string {
  return removedWith(t, mkdtempSync(windows ? join(linked, "pk-") : "/tmp/pk-"));
}
