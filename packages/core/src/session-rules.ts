/**
 * The folders a session puts first on its shell's PATH, in order: the pinned Verus folder when it is installed where
 * only the person writes (`hasVerus`), then pdd-kit's own bin folder. The session's own folder is never one of them:
 * the rule isn't given it.
 */
export function sessionFolders(hasVerus: boolean, verusFolder: string, binFolder: string): string[] {
  // The session rule puts the pinned Verus folder first when it is installed, then pdd-kit's own bin folder, and adds no other folder to PATH
  //@ ensures hasVerus ==> (\result.length === 2 && \result[0] === verusFolder && \result[1] === binFolder)
  //@ ensures !hasVerus ==> (\result.length === 1 && \result[0] === binFolder)
  if (hasVerus) return [verusFolder, binFolder];
  return [binFolder];
}

/**
 * The value a session gives VERUS_Z3_PATH, or "" to leave it alone: the pinned Verus's own Z3 (`z3`) when Verus is
 * installed, that Z3 exists, and the shell's VERUS_Z3_PATH (`current`, "" when it isn't set) is empty.
 */
export function verusZ3Setting(hasVerus: boolean, z3Exists: boolean, current: string, z3: string): string {
  // The session rule names the pinned Verus's Z3 in VERUS_Z3_PATH only when Verus is installed, that Z3 exists, and VERUS_Z3_PATH isn't set already
  //@ ensures (hasVerus && z3Exists && current === "") ==> \result === z3
  //@ ensures !(hasVerus && z3Exists && current === "") ==> \result === ""
  if (hasVerus && z3Exists && current === "") return z3;
  return "";
}
