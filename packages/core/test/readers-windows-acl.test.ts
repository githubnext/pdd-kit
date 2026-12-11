import "./support/setup.ts";
import assert from "node:assert/strict";
import { test } from "node:test";

import { ownerOnlyProblem, readFolderAcl, readWhoamiUser } from "../src/readers/windows-acl.ts";

const me = "S-1-5-21-1111111111-2222222222-3333333333-500";
const users = "S-1-5-32-545";
const domainUsers = "S-1-5-21-1111111111-2222222222-3333333333-513";
/** What the account's PowerShell prints for a folder owned by `owner`, protected or not, with `rules`. */
const printed = (rules: string[], owner = me, protectedList = "True") => [`owner ${owner}`, `protected ${protectedList}`, ...rules].join("\r\n") + "\r\n";

test("a folder is the user's alone when they own it, its access list doesn't inherit, and its only entries are theirs", () => {
  assert.equal(ownerOnlyProblem(printed([`rule Allow False ${me}`]), me), undefined);
  assert.equal(ownerOnlyProblem(printed([`rule Allow False ${me}`], "S-1-5-32-544"), me), undefined, "an elevated run's folder is owned by Administrators");
});

test("a folder is refused when another account has an entry, an entry is inherited or isn't an allow, the list inherits, or someone else owns it", () => {
  assert.match(ownerOnlyProblem(printed([`rule Allow False ${me}`, `rule Allow False ${users}`]), me) ?? "", /grants S-1-5-32-545 access/, "an extra entry");
  assert.match(ownerOnlyProblem(printed([`rule Allow False ${me}`, `rule Allow False ${domainUsers}`]), me) ?? "", /grants S-1-5-21-.*-513 access/, "a group with write");
  assert.match(ownerOnlyProblem(printed([`rule Allow True ${me}`]), me) ?? "", /inherited entry/);
  assert.match(ownerOnlyProblem(printed([`rule Allow False ${me}`], me, "False"), me) ?? "", /inherits from the folder above it/);
  assert.match(ownerOnlyProblem(printed([`rule Deny False S-1-1-0`, `rule Allow False ${me}`]), me) ?? "", /another kind than an allow/);
  assert.match(ownerOnlyProblem(printed([`rule Allow False ${me}`], "S-1-5-21-9-9-9-1002"), me) ?? "", /owned by S-1-5-21-9-9-9-1002/);
  assert.match(ownerOnlyProblem(printed([]), me) ?? "", /grants no one access/);
});

test("anything else in what PowerShell printed is unread, and a folder whose list can't be read whole is refused", () => {
  assert.deepEqual(readFolderAcl(printed([`rule Allow False ${me}`])).unread, []);
  assert.equal(readFolderAcl(printed([`rule Allow False ${me}`, "rule Zulassen Falsch S-1-1-0"])).unread.length, 1, "a line in another language");
  assert.equal(readFolderAcl(printed([`rule Allow False BUILTIN\\Users`])).unread.length, 1, "a name, not a SID");
  assert.match(ownerOnlyProblem(printed([`rule Allow False ${me}`, "Get-Acl : access denied"]), me) ?? "", /can't be read/);
  assert.match(ownerOnlyProblem(`protected True\r\nrule Allow False ${me}\r\n`, me) ?? "", /can't be read: it names no owner/);
  assert.match(ownerOnlyProblem("", me) ?? "", /can't be read/);
});

test("whoami's user line reads as the user's SID, and any other line is unread", () => {
  assert.deepEqual(readWhoamiUser(`"runner\\runneradmin","${me}"\r\n`), { records: [me], unread: [] });
  assert.deepEqual(readWhoamiUser("Zugriff verweigert\n").records, []);
  assert.equal(readWhoamiUser("Zugriff verweigert\n").unread.length, 1);
});
