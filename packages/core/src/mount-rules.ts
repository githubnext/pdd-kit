/**
 * Which mount a path is on, and whether that mount is a Windows drive under WSL, decided from the mounts Linux lists in
 * `/proc/self/mountinfo`. The caller reads that file, takes each line's fields apart, undoes their octal escapes, and
 * resolves the path's links; these functions decide on the plain values it passes in.
 */

/** A mount as one line of mountinfo gives it: the folder it is mounted on, its file system's type and its super options. */
export interface MountEntry {
  mountPoint: string;
  fsType: string;
  superOptions: string;
}

/**
 * Whether the mount point `mountPoint` holds `path`, an absolute path with no links: a mount point holds whole folders,
 * so the path is the mount point itself or goes on below it after a `/`. `/tmp` holds `/tmp/x` but not `/tmpfoo`, and `/`
 * holds every absolute path. A mount point is absolute, so one that doesn't start with `/` holds nothing.
 */
export function holds(mountPoint: string, path: string): boolean {
  // A mount point holds a path when the path is the mount point or starts with it, and goes on after it with a slash or after a mount point that ends with one
  //@ ensures \result <==> (mountPoint.slice(0, 1) === "/" && path.slice(0, mountPoint.length) === mountPoint && (path.length === mountPoint.length || mountPoint.slice(mountPoint.length - 1, mountPoint.length) === "/" || path.slice(mountPoint.length, mountPoint.length + 1) === "/"))
  const size = mountPoint.length;
  return mountPoint.slice(0, 1) === "/" && path.slice(0, size) === mountPoint
    && (path.length === size || mountPoint.slice(size - 1, size) === "/" || path.slice(size, size + 1) === "/");
}

/**
 * The mount `path`, an absolute path with no links, is on, by its index in `mounts`, which lists them in the order they
 * were mounted, as mountinfo does: of the mounts that hold the path, the one with the longest mount point, and at an equal
 * mount point the one mounted last, which hides the others. -1 when none holds it.
 */
export function mountOf(mounts: MountEntry[], path: string): number {
  //@ type pos nat
  //@ ensures \result >= 0 - 1 && \result < mounts.length
  // The path is on no mount exactly when no mount point holds it
  //@ ensures \result < 0 <==> forall(k: nat, k < mounts.length ==> !holds(mounts[k].mountPoint, path))
  // The path is on a mount whose mount point holds it
  //@ ensures \result >= 0 ==> holds(mounts[\result].mountPoint, path)
  // No mount point that holds the path is longer than the one of the mount it is on
  //@ ensures forall(k: nat, \result >= 0 && k < mounts.length && holds(mounts[k].mountPoint, path) ==> mounts[k].mountPoint.length <= mounts[\result].mountPoint.length)
  // A mount listed after the one the path is on, and that holds the path too, has a shorter mount point, so of two mounts on one folder the later one wins
  //@ ensures forall(k: nat, \result >= 0 && \result < k && k < mounts.length && holds(mounts[k].mountPoint, path) ==> mounts[k].mountPoint.length < mounts[\result].mountPoint.length)
  let best = 0 - 1;
  let pos = 0;
  while (pos < mounts.length) {
    //@ invariant pos <= mounts.length
    //@ invariant best >= 0 - 1 && best < pos
    //@ invariant best < 0 <==> forall(k: nat, k < pos ==> !holds(mounts[k].mountPoint, path))
    //@ invariant best >= 0 ==> holds(mounts[best].mountPoint, path)
    //@ invariant forall(k: nat, best >= 0 && k < pos && holds(mounts[k].mountPoint, path) ==> mounts[k].mountPoint.length <= mounts[best].mountPoint.length)
    //@ invariant forall(k: nat, best >= 0 && best < k && k < pos && holds(mounts[k].mountPoint, path) ==> mounts[k].mountPoint.length < mounts[best].mountPoint.length)
    //@ decreases mounts.length - pos
    const mount = mounts[pos]!;
    if (holds(mount.mountPoint, path) && (best < 0 || mount.mountPoint.length >= mounts[best]!.mountPoint.length)) best = pos;
    pos = pos + 1;
  }
  return best;
}

/** Whether `c` separates two of a mount's super options: WSL's 9P mounts use both `,` and `;`. */
export function isOptionSeparator(c: string): boolean {
  // Note: the rule itself, so a proof that imports this file can apply it to a given character.
  //@ ensures \result <==> (c === "," || c === ";")
  return c === "," || c === ";";
}

/** Whether `options`, a mount's super options, holds `item` as a whole option starting at `at`, between separators or the ends. */
export function optionAt(options: string, item: string, at: number): boolean {
  //@ type at nat
  // Note: the rule itself, so a proof that imports this file can apply it at a given place.
  //@ ensures \result <==> (at + item.length <= options.length && options.slice(at, at + item.length) === item && (at === 0 || isOptionSeparator(options.slice(at - 1, at))) && (at + item.length === options.length || isOptionSeparator(options.slice(at + item.length, at + item.length + 1))))
  const after = at + item.length;
  return after <= options.length && options.slice(at, after) === item && (at === 0 || isOptionSeparator(options.slice(at - 1, at)))
    && (after === options.length || isOptionSeparator(options.slice(after, after + 1)));
}

/** Whether `options`, a mount's super options, holds `item` as one whole option: `aname=drvfs` in `rw,aname=drvfs;path=C:\`, never in `aname=drvfs2`. */
export function hasOption(options: string, item: string): boolean {
  //@ type pos nat
  // An option counts only as a whole one, between separators or the ends of the options
  //@ ensures \result <==> exists(k: nat, k <= options.length && optionAt(options, item, k))
  let found = false;
  let pos = 0;
  while (pos <= options.length) {
    //@ invariant pos <= options.length + 1
    //@ invariant found <==> exists(k: nat, k < pos && optionAt(options, item, k))
    //@ decreases options.length + 1 - pos
    if (optionAt(options, item, pos)) found = true;
    pos = pos + 1;
  }
  return found;
}

/**
 * Whether a mount of type `fsType` with super options `superOptions` is a Windows drive under WSL: WSL 2 mounts each drive
 * as 9P serving `aname=drvfs`, and WSL 1 and older releases as type `drvfs`. Another 9P mount, such as WSL's
 * `aname=drivers`, isn't one, and neither is a folder under `/mnt` by its name.
 */
export function isWindowsDrive(fsType: string, superOptions: string): boolean {
  // A mount is a Windows drive exactly when its type is drvfs, or it is 9P serving drvfs
  //@ ensures \result <==> (fsType === "drvfs" || (fsType === "9p" && exists(k: nat, k <= superOptions.length && optionAt(superOptions, "aname=drvfs", k))))
  return fsType === "drvfs" || (fsType === "9p" && hasOption(superOptions, "aname=drvfs"));
}

/** Whether `path`, an absolute path with no links, is on a Windows drive: the mount {@link mountOf} finds it on is one. */
export function onWindowsDrive(mounts: MountEntry[], path: string): boolean {
  // A path is on a Windows drive exactly when the mount it is on, the one with the longest mount point that holds it and the last listed of those, is one
  //@ ensures \result <==> exists(r: nat, r < mounts.length && holds(mounts[r].mountPoint, path) && forall(k: nat, k < mounts.length && holds(mounts[k].mountPoint, path) ==> mounts[k].mountPoint.length <= mounts[r].mountPoint.length) && forall(k: nat, r < k && k < mounts.length && holds(mounts[k].mountPoint, path) ==> mounts[k].mountPoint.length < mounts[r].mountPoint.length) && (mounts[r].fsType === "drvfs" || (mounts[r].fsType === "9p" && exists(j: nat, j <= mounts[r].superOptions.length && optionAt(mounts[r].superOptions, "aname=drvfs", j)))))
  //@ type pos nat
  const at = mountOf(mounts, path);
  // Note: the mount is read at a counter that reaches `at`, never at `at` itself, so the index is one the check can read.
  let drive = false;
  let pos = 0;
  while (pos < mounts.length) {
    //@ invariant pos <= mounts.length
    //@ invariant drive <==> (at >= 0 && at < pos && (mounts[at].fsType === "drvfs" || (mounts[at].fsType === "9p" && exists(j: nat, j <= mounts[at].superOptions.length && optionAt(mounts[at].superOptions, "aname=drvfs", j)))))
    //@ decreases mounts.length - pos
    if (pos === at && isWindowsDrive(mounts[pos]!.fsType, mounts[pos]!.superOptions)) drive = true;
    pos = pos + 1;
  }
  return drive;
}

// pdd_spot: a path in the home folder is on the Linux disk at /.
//@ ensures \result === 0
export function spotHomeOnRoot(): number {
  return mountOf([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/tmp", fsType: "tmpfs", superOptions: "rw" },
    { mountPoint: "/mnt/c", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
  ], "/home/me/dev/trial");
}

// pdd_spot: a path below /run is on the tmpfs at /run, the longer of the two mount points that hold it.
//@ ensures \result === 1
export function spotRunOnTmpfs(): number {
  return mountOf([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/run", fsType: "tmpfs", superOptions: "rw" },
    { mountPoint: "/mnt/c", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
  ], "/run/user/1000");
}

// pdd_spot: /tmpfoo is not below /tmp, so it is on the Linux disk at /.
//@ ensures \result === 0
export function spotTmpfooOnRoot(): number {
  return mountOf([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/tmp", fsType: "tmpfs", superOptions: "rw" },
  ], "/tmpfoo");
}

// pdd_spot: / itself is on the mount at /.
//@ ensures \result === 0
export function spotRootItself(): number {
  return mountOf([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/tmp", fsType: "tmpfs", superOptions: "rw" },
  ], "/");
}

// pdd_spot: with no mounts, a path is on none.
//@ ensures \result === 0 - 1
export function spotNoMounts(): number {
  return mountOf([], "/home/me");
}

// pdd_spot: a project below /mnt/c is on a Windows drive.
//@ ensures \result === true
export function spotProjectOnDrive(): boolean {
  return onWindowsDrive([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/mnt/c", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
  ], "/mnt/c/Users/me/trial");
}

// pdd_spot: /mnt/c itself is on drive C:.
//@ ensures \result === true
export function spotDriveItself(): boolean {
  return onWindowsDrive([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/mnt/c", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
  ], "/mnt/c");
}

// pdd_spot: a project in the home folder is not on a Windows drive.
//@ ensures \result === false
export function spotHomeNotOnDrive(): boolean {
  return onWindowsDrive([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/mnt/c", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
  ], "/home/me/dev/trial");
}

// pdd_spot: a second mount at /mnt/c, an ext4 disk mounted over drive C:, hides it, so a path there is not on a Windows drive.
//@ ensures \result === false
export function spotOvermountHidesDrive(): boolean {
  return onWindowsDrive([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/mnt/c", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
    { mountPoint: "/mnt/c", fsType: "ext4", superOptions: "rw" },
  ], "/mnt/c/trial");
}

// pdd_spot: a Windows folder bound onto /home/me/proj makes a path below it on a Windows drive, though it isn't under /mnt.
//@ ensures \result === true
export function spotBoundFolderOnDrive(): boolean {
  return onWindowsDrive([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/home/me/proj", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
  ], "/home/me/proj/src");
}

// pdd_spot: /home/me/project, beside that bound folder, stays on the Linux disk.
//@ ensures \result === false
export function spotBesideBoundFolder(): boolean {
  return onWindowsDrive([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/home/me/proj", fsType: "9p", superOptions: "rw,aname=drvfs;path=C:\\" },
  ], "/home/me/project");
}

// pdd_spot: a tmpfs at /mnt/wsl is not a Windows drive, though its path starts with /mnt.
//@ ensures \result === false
export function spotMntTmpfsNotDrive(): boolean {
  return onWindowsDrive([
    { mountPoint: "/", fsType: "ext4", superOptions: "rw" },
    { mountPoint: "/mnt/wsl", fsType: "tmpfs", superOptions: "rw" },
  ], "/mnt/wsl/x");
}

// pdd_spot: WSL's own 9P mount of its drivers is not a Windows drive.
//@ ensures \result === false
export function spotDriversNotDrive(): boolean {
  return isWindowsDrive("9p", "ro,aname=drivers;fmask=222;dmask=222,cache=0x5");
}

// pdd_spot: an older WSL's mount of type drvfs is a Windows drive.
//@ ensures \result === true
export function spotDrvfsType(): boolean {
  return isWindowsDrive("drvfs", "rw,noatime,uid=1000,gid=1000,case=off");
}

// pdd_spot: a drive mounted with metadata is still a Windows drive.
//@ ensures \result === true
export function spotDriveWithMetadata(): boolean {
  return isWindowsDrive("9p", "rw,dirsync,aname=drvfs;path=C:\\;uid=1000;gid=1000;metadata;symlinkroot=/mnt/");
}

// pdd_spot: aname=drvfs2 is another option, not aname=drvfs.
//@ ensures \result === false
export function spotLongerOptionNotDrive(): boolean {
  return isWindowsDrive("9p", "rw,aname=drvfs2;path=C:\\");
}
