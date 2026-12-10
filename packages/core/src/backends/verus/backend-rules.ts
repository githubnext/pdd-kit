/**
 * The decisions the Verus backend makes, kept apart from the files it reads and the programs it runs so that they are
 * proved with LemmaScript: the Rust channel the pinned toolchain names, which of a unit's files are Rust, what the
 * refuted-test step does with each entry of a crate's folders and what its verdict is, and the trust line the prove
 * command runs. The pure functions below are the specification; `rustFiles` runs as one pass over the files.
 *
 * The rules decide from what they are given: listing folders, statting links, reading files and running cargo and
 * Verus stay in index.ts, which acts on each answer only as the rule says, so a skipped entry's link is never statted.
 * Names are compared as text: an entry's name, a toolchain and a unit's files are whatever the system and the caller
 * give, and the proof counts Unicode characters where Node counts UTF-16 code units. The two agree on every answer here,
 * since each test compares with ASCII text: a whole name with a skipped one, a name's end with the suffix `.rs`, and the
 * toolchain's text before its first `-`, the delimiter, wherever in the name that falls. A name with an unpaired
 * surrogate has no value in the proof, and is checked in Node only, by `test/verus-backend-rules-domain.test.ts`.
 */

/** An entry of a crate's folders, as the system lists it: a folder, a regular file, a link, or anything else. */
export type EntryKind = "folder" | "file" | "link" | "other";

/**
 * What the refuted-test step does with an entry: skips it, walks into it, reads it, passes it by, refuses it, or stats
 * the link it is and asks {@link linkStep}.
 */
export type EntryStep = "skip" | "walk" | "read" | "pass" | "statLink" | "refuseOther";

/** What the refuted-test step does with a link it statted: refuses it, or passes it by. */
export type LinkStep = "refuseLink" | "pass";

/** How the refuted tests ran: Verus rejected each, verified one, couldn't tell a failure to be the test's, or was stopped. */
export type RefuteOutcome = "refuted" | "verified" | "unattributed" | "interrupted";

/** The refuted-test step's verdict: it passes, fails, can't judge what it was given, or was stopped. */
export type StepVerdict = "pass" | "fail" | "unjudged" | "interrupted";

/** Whether `name` ends in `.rs`. */
//@ pure
export function isRustName(name: string): boolean {
  // Note: a call is the function itself, which the walk's and the filter's contracts rely on.
  //@ ensures \result === isRustName(name)
  return name.length >= 3 && name.slice(name.length - 3) === ".rs";
}

/** Whether the refuted-test step skips an entry named `name`: build output and version control. */
//@ pure
export function isSkippedName(name: string): boolean {
  // Note: a call is the function itself, which the walk's contracts rely on.
  //@ ensures \result === isSkippedName(name)
  return name === ".git" || name === "target" || name === "node_modules" || name === ".lake";
}

/** The Rust files among `files` from index `i`, in their order, duplicates kept. */
//@ pure
export function rustFrom(files: string[], i: number): string[] {
  //@ type i nat
  //@ decreases files.length - i
  if (i >= files.length) return [];
  if (isRustName(files[i]!)) return [files[i]!].concat(rustFrom(files, i + 1));
  return rustFrom(files, i + 1);
}

/** The Rust channel a rustup toolchain name gives: its text before the first `-`, wherever that is, or all of it. */
export function channelOf(toolchain: string): string {
  // The channel rule names the Rust channel by the toolchain's text before its first dash, 1.100.0 from 1.100.0-x86_64-unknown-linux-gnu, and by the whole name when it has no dash
  //@ ensures toolchain.indexOf("-") < 0 ==> \result === toolchain
  //@ ensures toolchain.indexOf("-") >= 0 ==> \result === toolchain.slice(0, toolchain.indexOf("-"))
  const dash = toolchain.indexOf("-");
  return dash < 0 ? toolchain : toolchain.slice(0, dash);
}

/**
 * The Rust files among a unit's `files`, in their order, duplicates kept, in one pass. The caller places each in the
 * crate and drops repeats after, before the gate gets them.
 */
export function rustFiles(files: string[]): string[] {
  // The unit rule selects each of the unit's files that ends in .rs, in the unit's order with its repeats, and no other
  //@ type k nat
  //@ ensures \result === rustFrom(files, 0)
  const found: string[] = [];
  let k = 0;
  while (k < files.length) {
    //@ invariant k <= files.length
    //@ invariant found.concat(rustFrom(files, k)) === rustFrom(files, 0)
    //@ decreases files.length - k
    if (isRustName(files[k]!)) found.push(files[k]!);
    k = k + 1;
  }
  return found;
}

/**
 * What the refuted-test step does with the entry `name` of a crate's folders, of kind `kind`, from its name and kind
 * alone: a skipped name is skipped before anything else about it is looked up, and only a link it doesn't skip is statted.
 */
export function entryStep(name: string, kind: EntryKind): EntryStep {
  // The crate walk skips build output and version control by name, walks each folder, reads each regular .rs file, stats each other link, refuses any other .rs entry, and passes the rest by
  //@ ensures isSkippedName(name) ==> \result === "skip"
  //@ ensures !isSkippedName(name) && kind === "folder" ==> \result === "walk"
  //@ ensures !isSkippedName(name) && kind === "file" && isRustName(name) ==> \result === "read"
  //@ ensures !isSkippedName(name) && kind === "file" && !isRustName(name) ==> \result === "pass"
  //@ ensures !isSkippedName(name) && kind === "link" ==> \result === "statLink"
  //@ ensures !isSkippedName(name) && kind === "other" && isRustName(name) ==> \result === "refuseOther"
  //@ ensures !isSkippedName(name) && kind === "other" && !isRustName(name) ==> \result === "pass"
  if (isSkippedName(name)) return "skip";
  if (kind === "folder") return "walk";
  if (kind === "link") return "statLink";
  if (kind === "file") return isRustName(name) ? "read" : "pass";
  return isRustName(name) ? "refuseOther" : "pass";
}

/** What the refuted-test step does with the link `name` it statted, which names a folder when `toFolder`. */
export function linkStep(name: string, toFolder: boolean): LinkStep {
  // The crate walk refuses a link named .rs or to a folder, which it doesn't follow, and passes any other link by
  //@ ensures (isRustName(name) || toFolder) ==> \result === "refuseLink"
  //@ ensures !(isRustName(name) || toFolder) ==> \result === "pass"
  return isRustName(name) || toFolder ? "refuseLink" : "pass";
}

/**
 * The refuted-test step's verdict from what it found, in the order it finds it: tests or sources the checks can't
 * read, how many refuted tests the crate names, whether cargo listed its packages and named one at the crate, and how
 * the refuted tests ran. Each answer depends only on what came before it.
 */
export function stepVerdict(unusable: number, refuted: number, packagesListed: boolean, packageFound: boolean, outcome: RefuteOutcome): StepVerdict {
  // The refuted-test step fails on a test or source it can't read and on a refuted test Verus verifies, passes with none or when Verus rejects each, and can't judge a crate cargo names no package at
  //@ ensures unusable > 0 ==> \result === "fail"
  //@ ensures unusable <= 0 && refuted <= 0 ==> \result === "pass"
  //@ ensures unusable <= 0 && refuted > 0 && !(packagesListed && packageFound) ==> \result === "unjudged"
  //@ ensures unusable <= 0 && refuted > 0 && packagesListed && packageFound && outcome === "refuted" ==> \result === "pass"
  //@ ensures unusable <= 0 && refuted > 0 && packagesListed && packageFound && outcome === "verified" ==> \result === "fail"
  //@ ensures unusable <= 0 && refuted > 0 && packagesListed && packageFound && outcome === "unattributed" ==> \result === "unjudged"
  //@ ensures unusable <= 0 && refuted > 0 && packagesListed && packageFound && outcome === "interrupted" ==> \result === "interrupted"
  if (unusable > 0) return "fail";
  if (refuted <= 0) return "pass";
  if (!packagesListed || !packageFound) return "unjudged";
  if (outcome === "refuted") return "pass";
  if (outcome === "verified") return "fail";
  if (outcome === "unattributed") return "unjudged";
  return "interrupted";
}

/**
 * The line the prove command runs the trust account with: against the crate's trusted.txt when that is a file with
 * something in it (`-s`), and otherwise against the crate's TRUSTED comments, over the unit's files only in that branch,
 * and only when the unit names some.
 */
export function trustLine(hasFiles: boolean): string {
  // The prove rule checks a crate against its trusted.txt when the file is there and not empty, and otherwise against its TRUSTED comments, over the unit's files when the unit names any
  //@ ensures hasFiles ==> \result === "if [ -s trusted.txt ]; then pdd-kit tool verus trust --crate . --expect trusted.txt; else pdd-kit tool verus trust --crate . --files \"$files\"; fi"
  //@ ensures !hasFiles ==> \result === "if [ -s trusted.txt ]; then pdd-kit tool verus trust --crate . --expect trusted.txt; else pdd-kit tool verus trust --crate .; fi"
  return "if [ -s trusted.txt ]; then pdd-kit tool verus trust --crate . --expect trusted.txt; else pdd-kit tool verus trust --crate ." + (hasFiles ? " --files \"$files\"" : "") + "; fi";
}

// The spot functions: exact answers, each proved from the contracts above alone, and each run by
// backend-rules.test.ts, which holds their refuted twins. They sit here, beside the pure functions the contracts
// name, so the contracts never have to be carried into another module.

// pdd_spot: the pinned toolchain's channel is its version.
//@ ensures \result === "1.100.0"
export function spotPinnedChannel(): string {
  return channelOf("1.100.0-x86_64-unknown-linux-gnu");
}

// pdd_spot: a toolchain name with no dash is its own channel.
//@ ensures \result === "nightly"
export function spotChannelWithoutDash(): string {
  return channelOf("nightly");
}

// pdd_spot: only the Rust files reach the gate, in the unit's order, a file named .rs included.
//@ ensures \result.length === 3 && \result[0] === "src/lib.rs" && \result[1] === ".rs" && \result[2] === "src/b.rs"
export function spotRustFilesInOrder(): string[] {
  const files = ["src/lib.rs", "Cargo.toml", ".rs", "src/a.rsx", "rs", "src/b.rs"];
  return rustFiles(files);
}

// pdd_spot: a unit with no Rust file hands the gate none.
//@ ensures \result.length === 0
export function spotNoRustFiles(): string[] {
  const files = ["README.md", "build.rsx"];
  return rustFiles(files);
}

// pdd_spot: build output and version control are skipped, whatever kind of entry each is, a link included.
//@ ensures \result === true
export function spotSkipped(): boolean {
  const dir: EntryKind = "folder";
  const regular: EntryKind = "file";
  const symlink: EntryKind = "link";
  return entryStep("target", dir) === "skip" && entryStep(".git", regular) === "skip" && entryStep("node_modules", symlink) === "skip" && entryStep(".lake", dir) === "skip";
}

// pdd_spot: a folder is walked, a regular .rs file read, and any other regular file passed by.
//@ ensures \result === true
export function spotWalkedAndRead(): boolean {
  const dir: EntryKind = "folder";
  const regular: EntryKind = "file";
  return entryStep("src", dir) === "walk" && entryStep("lib.rs", regular) === "read" && entryStep("Cargo.toml", regular) === "pass";
}

// pdd_spot: each link not skipped is statted; one named .rs, or one to a folder, is refused, and one to anything else passed by.
//@ ensures \result === true
export function spotLinks(): boolean {
  const symlink: EntryKind = "link";
  return entryStep("lib.rs", symlink) === "statLink" && entryStep("notes.txt", symlink) === "statLink" && linkStep("lib.rs", false) === "refuseLink" && linkStep("shared", true) === "refuseLink" && linkStep("notes.txt", false) === "pass";
}

// pdd_spot: a .rs entry that is no regular file is refused; any other such entry is passed by.
//@ ensures \result === true
export function spotOtherEntries(): boolean {
  const special: EntryKind = "other";
  return entryStep("pipe.rs", special) === "refuseOther" && entryStep("socket", special) === "pass";
}

// pdd_spot: a test the checks can't read fails the step, whatever else it found.
//@ ensures \result === "fail"
export function spotUnreadableFails(): StepVerdict {
  const rejected: RefuteOutcome = "refuted";
  return stepVerdict(1, 3, true, true, rejected);
}

// pdd_spot: a crate with no refuted test passes at once.
//@ ensures \result === "pass"
export function spotNoRefutedTestPasses(): StepVerdict {
  const accepted: RefuteOutcome = "verified";
  return stepVerdict(0, 0, false, false, accepted);
}

// pdd_spot: cargo naming no package at the crate leaves the step unjudged.
//@ ensures \result === "unjudged"
export function spotNoPackageUnjudged(): StepVerdict {
  const rejected: RefuteOutcome = "refuted";
  return stepVerdict(0, 2, true, false, rejected);
}

// pdd_spot: each outcome of the runs gives its verdict.
//@ ensures \result === true
export function spotOutcomes(): boolean {
  const rejected: RefuteOutcome = "refuted";
  const accepted: RefuteOutcome = "verified";
  const unclear: RefuteOutcome = "unattributed";
  const stopped: RefuteOutcome = "interrupted";
  return stepVerdict(0, 2, true, true, rejected) === "pass" && stepVerdict(0, 2, true, true, accepted) === "fail" && stepVerdict(0, 2, true, true, unclear) === "unjudged" && stepVerdict(0, 2, true, true, stopped) === "interrupted";
}

// pdd_spot: the prove line names the unit's files only when it has some.
//@ ensures \result === true
export function spotTrustLines(): boolean {
  return trustLine(true) === "if [ -s trusted.txt ]; then pdd-kit tool verus trust --crate . --expect trusted.txt; else pdd-kit tool verus trust --crate . --files \"$files\"; fi" && trustLine(false) === "if [ -s trusted.txt ]; then pdd-kit tool verus trust --crate . --expect trusted.txt; else pdd-kit tool verus trust --crate .; fi";
}
