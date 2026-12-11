/**
 * Readers of what Windows prints about this user and a folder's access list: `whoami /user /fo csv /nh`, and the lines
 * the Verus account's PowerShell prints from .NET's own read of a folder's security descriptor, each account named by
 * its full SID, never an alias or a name, so they read alike in every language. They import nothing, since the
 * committed Verus gate carries them.
 */

/** What `whoami /user /fo csv /nh` printed, read whole: the user's SID, and each line that isn't the user's name and SID. */
export type WhoamiUser = { records: string[]; unread: string[] };

/** A SID as Windows writes it in full: `S-1-` and its authority and parts. */
const sidPattern = "S-1-[0-9]+(?:-[0-9]+)+";

/** The SID `whoami /user /fo csv /nh` prints after the user's name, one line `"<domain>\<name>","<SID>"`. */
export function readWhoamiUser(output: string): WhoamiUser {
  const records: string[] = [];
  const unread: string[] = [];
  for (const line of output.split(/\r?\n/).map(entry => entry.trim()).filter(Boolean)) {
    const user = new RegExp(`^"[^"]+","(${sidPattern})"$`).exec(line);
    if (user) records.push(user[1]!);
    else unread.push(`"${line}" isn't a user's name and SID`);
  }
  return { records, unread };
}

/** One entry of a folder's access list: whether it allows or denies, whether it is inherited, and the SID it names. */
export type AclEntry = { allows: boolean; inherited: boolean; sid: string; text: string };

/** A folder's access list, read whole: its owner, whether it is protected from inheritance, and its entries. */
export type FolderAcl = { records: { owner: string; protected: boolean; entries: AclEntry[] }[]; unread: string[] };

/**
 * The PowerShell that prints what readFolderAcl reads, for the folder `$env:PDD_KIT_ACL_FOLDER`: `owner <SID>`,
 * `protected <True|False>`, then `rule <Allow|Deny> <inherited: True|False> <SID>` for each entry. It reads the
 * descriptor with .NET's own types, so it loads no PowerShell module.
 */
export const folderAclScript = [
  "$ErrorActionPreference = 'Stop'",
  "$sid = [System.Security.Principal.SecurityIdentifier]",
  "$acl = ([System.IO.DirectoryInfo]::new($env:PDD_KIT_ACL_FOLDER)).GetAccessControl('Owner, Access')",
  "'owner ' + $acl.GetOwner($sid).Value",
  "'protected ' + $acl.AreAccessRulesProtected",
  "foreach ($rule in $acl.GetAccessRules($true, $true, $sid)) { 'rule ' + $rule.AccessControlType + ' ' + $rule.IsInherited + ' ' + $rule.IdentityReference.Value }",
].join("; ");

/** A folder's owner and access list as folderAclScript prints them; any line this can't read is in `unread`. */
export function readFolderAcl(output: string): FolderAcl {
  let owner: string | undefined;
  let shut: boolean | undefined;
  const entries: AclEntry[] = [];
  const unread: string[] = [];
  for (const line of output.split(/\r?\n/).map(entry => entry.trim()).filter(Boolean)) {
    const owned = new RegExp(`^owner (${sidPattern})$`).exec(line);
    const guarded = /^protected (True|False)$/.exec(line);
    const rule = new RegExp(`^rule (Allow|Deny) (True|False) (${sidPattern})$`).exec(line);
    if (owned && owner === undefined) owner = owned[1]!;
    else if (guarded && shut === undefined) shut = guarded[1] === "True";
    else if (rule) entries.push({ allows: rule[1] === "Allow", inherited: rule[2] === "True", sid: rule[3]!, text: line });
    else unread.push(`"${line}" isn't a folder's owner, its protection or an entry of its access list`);
  }
  if (owner === undefined) unread.push("it names no owner");
  if (shut === undefined) unread.push("it doesn't say whether the access list inherits");
  return owner === undefined || shut === undefined ? { records: [], unread } : { records: [{ owner, protected: shut, entries }], unread };
}

/** The SIDs that may own a folder that is this user's alone: the user, and, for an elevated run, Administrators and SYSTEM. */
const owners = (sid: string) => [sid, "S-1-5-32-544", "S-1-5-18"];

/**
 * Why the folder whose access list folderAclScript printed as `output` isn't the user `sid`'s alone, or nothing when it
 * is: it is owned by the user (or, for an elevated run, Administrators or SYSTEM), its access list doesn't inherit from
 * the folder above it, and every entry is an allow for the user alone, none of them inherited. A list this can't read
 * whole is never the user's alone.
 */
export function ownerOnlyProblem(output: string, sid: string): string | undefined {
  const { records, unread } = readFolderAcl(output);
  if (unread.length || records.length !== 1) return `its access list can't be read: ${unread.join("; ")}`;
  const { owner, protected: shut, entries } = records[0]!;
  if (!owners(sid).includes(owner)) return `it is owned by ${owner}, not by you (${sid})`;
  if (!shut) return "its access list inherits from the folder above it";
  if (entries.length === 0) return "its access list grants no one access";
  for (const entry of entries) {
    if (!entry.allows) return `its access list holds an entry of another kind than an allow: ${entry.text}`;
    if (entry.inherited) return `its access list holds an inherited entry: ${entry.text}`;
    if (entry.sid !== sid) return `its access list grants ${entry.sid} access: ${entry.text}`;
  }
  return undefined;
}
