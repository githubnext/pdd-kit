/**
 * The decisions pdd-kit's own installs make, kept apart from the files they write and the programs they run so that
 * they are proved with LemmaScript: whether a tool's name and version each name one folder, so that the tool goes into
 * `<tools home>/<tool>/<version>`, whether a Linux's glibc is at least the floor of each build an install unpacks, and
 * what a stop for a failed install says to do. The pure functions below are the specification; `glibcAtLeast` and
 * `glibcAllows` run as loops over them.
 *
 * A glibc version is a string of dot-separated fields, each read as a number, a missing field as 0, as
 * `version.split(".").map(Number)` read them. The domain is the versions a pin or this machine gives: fields of ASCII
 * digits, each under 2^53 so that Node's number holds it exactly. There, the rules read each field as that number does.
 * A field holding anything else is unreadable, and a version with one is never at least another, nor another at least
 * it: an install that can't read its glibc stops. `test/install-rules-domain.test.ts` checks the rules against the
 * expressions install.ts used before, in the domain and out of it.
 */

/**
 * Whether `name`, a tool's name or version, names exactly one folder inside another, so that joining it to a folder
 * goes one level down: not empty, `.` or `..`, and without `/` or `\`.
 */
export function isOneFolder(name: string): boolean {
  // The folder rule takes a tool's name or version only when it names exactly one folder: not empty, . or .., and without / or \, so a tool goes into <tools home>/<tool>/<version>
  //@ ensures \result <==> (name !== "" && name !== "." && name !== ".." && name.indexOf("/") < 0 && name.indexOf("\\") < 0)
  return name !== "" && name !== "." && name !== ".." && name.indexOf("/") < 0 && name.indexOf("\\") < 0;
}

/** The value of `c`, one character, when it is an ASCII digit; -1 when it is anything else. */
//@ pure
export function digitValue(c: string): number {
  if (c === "0") return 0;
  if (c === "1") return 1;
  if (c === "2") return 2;
  if (c === "3") return 3;
  if (c === "4") return 4;
  if (c === "5") return 5;
  if (c === "6") return 6;
  if (c === "7") return 7;
  if (c === "8") return 8;
  if (c === "9") return 9;
  return -1;
}

/** The number the digits of `s` from index `i` to its next `.` or end make, after `acc`; -1 when one isn't a digit. */
//@ pure
export function fieldFrom(s: string, i: number, acc: number): number {
  //@ type i nat
  //@ decreases s.length - i
  if (i >= s.length) return acc;
  if (s.slice(i, i + 1) === ".") return acc;
  const d = digitValue(s.slice(i, i + 1));
  if (d < 0) return -1;
  return fieldFrom(s, i + 1, acc * 10 + d);
}

/** The index of the `.` that ends the field of `s` starting at `i`, or `s`'s length when no `.` follows. */
//@ pure
export function fieldEnd(s: string, i: number): number {
  //@ type i nat
  //@ type \result nat
  //@ decreases s.length - i
  if (i >= s.length) return s.length;
  if (s.slice(i, i + 1) === ".") return i;
  return fieldEnd(s, i + 1);
}

/** Where field `k` of `s` starts, counting from 0; past `s`'s end when `s` has no field `k`. */
//@ pure
export function fieldStart(s: string, k: number): number {
  //@ type k nat
  //@ type \result nat
  //@ decreases k
  if (k === 0) return 0;
  const previous = fieldStart(s, k - 1);
  if (previous > s.length) return previous;
  return fieldEnd(s, previous) + 1;
}

/** Field `k` of `s` as a number: 0 when `s` has no field `k`, and -1 when the field holds anything but digits. */
//@ pure
export function fieldAt(s: string, k: number): number {
  // Note: a call is the function itself, which glibcAtLeast's loop relies on.
  //@ type k nat
  //@ ensures \result === fieldAt(s, k)
  const start = fieldStart(s, k);
  if (start > s.length) return 0;
  return fieldFrom(s, start, 0);
}

/**
 * Whether `have` is at least `need`, compared a field at a time from field `k`: false at a field either can't read,
 * otherwise decided by the first field that differs, and true when none does. Neither has more fields than characters
 * and one, so past both lengths every field is 0 in both.
 */
//@ pure
export function atLeastFrom(have: string, need: string, k: number): boolean {
  //@ type k nat
  //@ decreases have.length + need.length + 1 - k
  if (k > have.length + need.length) return true;
  const a = fieldAt(have, k);
  const b = fieldAt(need, k);
  if (a < 0 || b < 0) return false;
  if (a !== b) return a > b;
  return atLeastFrom(have, need, k + 1);
}

/** Whether glibc `version` is at least `floor`, each compared a number at a time. */
export function glibcAtLeast(version: string, floor: string): boolean {
  // The glibc rule takes a version as at least a floor when the first dot-separated number that differs, a missing one 0, is larger, or none differs, and never with a field it can't read
  //@ type k nat
  //@ ensures \result === atLeastFrom(version, floor, 0)
  let k = 0;
  let open = true;
  let atLeast = true;
  while (open && k <= version.length + floor.length) {
    //@ invariant k <= version.length + floor.length + 1
    //@ invariant open ==> (atLeast && atLeastFrom(version, floor, k) === atLeastFrom(version, floor, 0))
    //@ invariant !open ==> atLeast === atLeastFrom(version, floor, 0)
    //@ decreases version.length + floor.length + 1 - k
    const have = fieldAt(version, k);
    const need = fieldAt(floor, k);
    if (have < 0 || need < 0) {
      atLeast = false;
      open = false;
    } else if (have !== need) {
      atLeast = have > need;
      open = false;
    }
    k = k + 1;
  }
  return atLeast;
}

/**
 * Whether a Linux may install a build whose parts need glibc `floors`: only when it has a glibc, `host`, and that is at
 * least every floor. A build with no floor needs none.
 */
export function glibcAllows(hasHost: boolean, host: string, floors: string[]): boolean {
  // The floor rule installs a Linux build only on a machine with a glibc at least each floor its parts name, and on any Linux when they name none
  //@ type k nat
  //@ ensures \result <==> ((floors.length === 0 || hasHost) && forall(j: nat, j < floors.length ==> atLeastFrom(host, floors[j], 0)))
  if (floors.length === 0) return true;
  if (!hasHost) return false;
  let allowed = true;
  let k = 0;
  while (k < floors.length) {
    //@ invariant k <= floors.length
    //@ invariant allowed <==> forall(j: nat, j < k ==> atLeastFrom(host, floors[j], 0))
    //@ decreases floors.length - k
    if (!glibcAtLeast(host, floors[k]!)) allowed = false;
    k = k + 1;
  }
  return allowed;
}

/**
 * What a stop for the failed install of `tool` at `version` says to do. Its install downloads from `hosts`, which the
 * machine's network or sandbox must allow; otherwise `remedy` when the tool names one. On Windows, the failure quoted
 * may instead be the tool's own install refusing Windows at its pin: a unit that needs such a tool is checked on Linux.
 */
export function installRemedy(tool: string, version: string, hosts: string[], hasRemedy: boolean, remedy: string, windows: boolean): string {
  // The remedy rule names every host the install downloads from and says to allow them, then the tool's own remedy or pdd-setup, and on Windows first says to check the unit on Linux
  //@ ensures !windows ==> \result === "Its install downloads from " + hosts.join(", ") + ": when a network or sandbox blocks them, allow them; otherwise " + (hasRemedy ? remedy : "check the network, or install it with pdd-setup") + ". Then run this again."
  //@ ensures windows ==> \result === "This is Windows, and its install ran here as it is: when what it said is " + tool + " " + version + " itself not installing on Windows, check this unit on Linux, such as in WSL. " + "Its install downloads from " + hosts.join(", ") + ": when a network or sandbox blocks them, allow them; otherwise " + (hasRemedy ? remedy : "check the network, or install it with pdd-setup") + ". Then run this again."
  const network = "Its install downloads from " + hosts.join(", ") + ": when a network or sandbox blocks them, allow them; otherwise " + (hasRemedy ? remedy : "check the network, or install it with pdd-setup") + ". Then run this again.";
  if (!windows) return network;
  return "This is Windows, and its install ran here as it is: when what it said is " + tool + " " + version + " itself not installing on Windows, check this unit on Linux, such as in WSL. " + network;
}

// The spot functions: exact answers, each proved from the rules' contracts alone, and each run by install-rules.test.ts,
// which holds their refuted twins. They sit here, beside the pure functions the contracts name, so the contracts never
// have to be carried into another module. Each holds the rules' answers in a `let`, which lsc translates as a step of a
// method, so its proof sees each rule only through the rule's contract, never its body.

// pdd_spot: a pin's tool name and versions each name one folder, dots inside a name included.
//@ ensures \result.length === 5
//@ ensures \result[0] === true
//@ ensures \result[1] === true
//@ ensures \result[2] === true
//@ ensures \result[3] === true
//@ ensures \result[4] === true
export function spotOneFolder(): boolean[] {
  let answers = [isOneFolder("verus"), isOneFolder("0.2026.11.29.f823b28"), isOneFolder("1.100.0"), isOneFolder("..."), isOneFolder(".hidden")];
  return answers;
}

// pdd_spot: an empty name, . and .., and a name with / or \ don't name one folder.
//@ ensures \result.length === 5
//@ ensures \result[0] === false
//@ ensures \result[1] === false
//@ ensures \result[2] === false
//@ ensures \result[3] === false
//@ ensures \result[4] === false
export function spotNotOneFolder(): boolean[] {
  let answers = [isOneFolder(""), isOneFolder("."), isOneFolder(".."), isOneFolder("a/b"), isOneFolder("a\\b")];
  return answers;
}

// pdd_spot: a newer glibc is at least an older floor, and an older one isn't, the same glibc included.
//@ ensures \result.length === 3
//@ ensures \result[0] === true
//@ ensures \result[1] === false
//@ ensures \result[2] === true
export function spotNewerAndOlder(): boolean[] {
  let answers = [glibcAtLeast("2.39", "2.38"), glibcAtLeast("2.35", "2.38"), glibcAtLeast("2.38", "2.38")];
  return answers;
}

// pdd_spot: fields compare as numbers, not as text: 2.4 is older than 2.38, and 2.038 is 2.38.
//@ ensures \result.length === 3
//@ ensures \result[0] === false
//@ ensures \result[1] === true
//@ ensures \result[2] === true
export function spotNumbersNotText(): boolean[] {
  let answers = [glibcAtLeast("2.4", "2.38"), glibcAtLeast("2.38", "2.4"), glibcAtLeast("2.038", "2.38")];
  return answers;
}

// pdd_spot: a missing field is 0, so 2 and 2.0 are each at least the other, a third field counts, and an empty version is 0.
//@ ensures \result.length === 5
//@ ensures \result[0] === true
//@ ensures \result[1] === true
//@ ensures \result[2] === false
//@ ensures \result[3] === true
//@ ensures \result[4] === false
export function spotMissingFieldIsZero(): boolean[] {
  let answers = [glibcAtLeast("2", "2.0"), glibcAtLeast("2.0", "2"), glibcAtLeast("2", "2.1"), glibcAtLeast("2.38.1", "2.38"), glibcAtLeast("", "0.1")];
  return answers;
}

// pdd_spot: a field that isn't digits fails the comparison, on either side, once no earlier field decided it.
//@ ensures \result.length === 4
//@ ensures \result[0] === false
//@ ensures \result[1] === false
//@ ensures \result[2] === false
//@ ensures \result[3] === true
export function spotUnreadableFieldFails(): boolean[] {
  let answers = [glibcAtLeast("2.x", "2.0"), glibcAtLeast("2.38", "2.y"), glibcAtLeast("2.38", "2.38-1"), glibcAtLeast("3.x", "2.38")];
  return answers;
}

// pdd_spot: a build that names no glibc installs on any Linux, one found or not.
//@ ensures \result === true
export function spotNoFloors(): boolean {
  const floors: string[] = [];
  let allowed = glibcAllows(false, "", floors);
  return allowed;
}

// pdd_spot: a build that names a glibc doesn't install where no glibc is found.
//@ ensures \result === false
export function spotNoGlibcFound(): boolean {
  let allowed = glibcAllows(false, "", ["2.17"]);
  return allowed;
}

// pdd_spot: a build in parts installs only on a glibc at least the floor of every part.
//@ ensures \result.length === 3
//@ ensures \result[0] === true
//@ ensures \result[1] === false
//@ ensures \result[2] === false
export function spotEveryFloor(): boolean[] {
  let answers = [glibcAllows(true, "2.38", ["2.17", "2.38"]), glibcAllows(true, "2.35", ["2.17", "2.38"]), glibcAllows(true, "2.35", ["2.38", "2.17"])];
  return answers;
}

// pdd_spot: a failed install elsewhere than Windows names its hosts and the default remedy.
//@ ensures \result === "Its install downloads from github.com, apt.llvm.org: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup. Then run this again."
export function spotRemedyElsewhere(): string {
  let text = installRemedy("pal", "124d56f8", ["github.com", "apt.llvm.org"], false, "", false);
  return text;
}

// pdd_spot: a tool's own remedy replaces the default one.
//@ ensures \result === "Its install downloads from registry.npmjs.org: when a network or sandbox blocks them, allow them; otherwise run this again online. Then run this again."
export function spotOwnRemedy(): string {
  let text = installRemedy("lemmascript", "0.6.19", ["registry.npmjs.org"], true, "run this again online", false);
  return text;
}

// pdd_spot: on Windows the remedy first says the failure may be the tool's own, and to check the unit on Linux.
//@ ensures \result === "This is Windows, and its install ran here as it is: when what it said is pal 124d56f8 itself not installing on Windows, check this unit on Linux, such as in WSL. Its install downloads from github.com: when a network or sandbox blocks them, allow them; otherwise check the network, or install it with pdd-setup. Then run this again."
export function spotRemedyOnWindows(): string {
  let text = installRemedy("pal", "124d56f8", ["github.com"], false, "", true);
  return text;
}
