/**
 * Whether a mount Linux lists in `/proc/self/mountinfo` is a Windows drive under WSL, decided from its file system type
 * and super options. Which mount a path is on is the kernel's answer, the mount ID it gives an open file, which the
 * caller reads with the mount's line, so this decides nothing from a mount point or a path's name.
 */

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

// pdd_spot: drive C: as WSL 2 mounts it on this machine, 9P serving drvfs without metadata, is a Windows drive.
//@ ensures \result === true
export function spotDrive9p(): boolean {
  return isWindowsDrive("9p", "rw,aname=drvfs;path=C:\\;uid=1000;gid=1000;symlinkroot=/mnt/,cache=0x5,access=client,msize=65536,trans=fd,rfd=6,wfd=6");
}

// pdd_spot: a drive mounted with metadata is still a Windows drive.
//@ ensures \result === true
export function spotDriveWithMetadata(): boolean {
  return isWindowsDrive("9p", "rw,dirsync,aname=drvfs;path=C:\\;uid=1000;gid=1000;metadata;symlinkroot=/mnt/");
}

// pdd_spot: aname=drvfs as the last option, after a ;, still counts.
//@ ensures \result === true
export function spotOptionAtEnd(): boolean {
  return isWindowsDrive("9p", "rw;aname=drvfs");
}

// pdd_spot: an older WSL's mount of type drvfs is a Windows drive.
//@ ensures \result === true
export function spotDrvfsType(): boolean {
  return isWindowsDrive("drvfs", "rw,noatime,uid=1000,gid=1000,case=off");
}

// pdd_spot: WSL's own 9P mount of its drivers is not a Windows drive.
//@ ensures \result === false
export function spotDriversNotDrive(): boolean {
  return isWindowsDrive("9p", "ro,aname=drivers;fmask=222;dmask=222,cache=0x5");
}

// pdd_spot: aname=drvfs2 is another option, not aname=drvfs.
//@ ensures \result === false
export function spotLongerOptionNotDrive(): boolean {
  return isWindowsDrive("9p", "rw,aname=drvfs2;path=C:\\");
}

// pdd_spot: xaname=drvfs is another option, not aname=drvfs.
//@ ensures \result === false
export function spotOptionPrefixNotDrive(): boolean {
  return isWindowsDrive("9p", "rw,xaname=drvfs;path=C:\\");
}

// pdd_spot: a tmpfs, such as WSL's at /mnt/wsl, is not a Windows drive, whatever folder it is mounted on.
//@ ensures \result === false
export function spotTmpfsNotDrive(): boolean {
  return isWindowsDrive("tmpfs", "rw,nosuid,nodev,mode=755");
}

// pdd_spot: the Linux disk is not a Windows drive.
//@ ensures \result === false
export function spotExt4NotDrive(): boolean {
  return isWindowsDrive("ext4", "rw,discard,errors=remount-ro,data=ordered");
}
