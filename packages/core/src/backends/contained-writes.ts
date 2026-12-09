import { dirname, relative, resolve, sep } from "node:path";

import { loadNativeBinding } from "@githubnext/pdd-kit-natives/binding";

import { repositoryTop } from "./contained.ts";

/** Writes for the files pdd-kit makes or edits in one folder the user named. */
export type ContainedWrites = {
  /** Creates `path` with `text`, with any missing folder on the way, unless something is already there, even a link: false then. */
  writeNew(path: string, text: string): Promise<boolean>;
  /**
   * Edits the regular file `path` through one handle: `edit` gets its text and returns the new text, or undefined to
   * leave it. Returns what `edit` returned. A file that can't be written fails only when the edit changes it, with the
   * system's code (`EACCES`, `EPERM` or `EROFS`) on the error.
   */
  edit(path: string, edit: (text: string) => string | undefined): Promise<string | undefined>;
};

/**
 * The writes for files in the folder the user named, `start`, which go through PDD Kit's native module: each file is
 * reached from the repository's top (or, with no repository, from `start`'s parent) one name at a time through
 * directory handles, never through a symbolic link. A repository's committed files are untrusted, so neither a link it
 * commits nor a folder another process swaps for a link while pdd-kit writes can redirect a write. Rejects, before
 * anything is written, when the native module doesn't load, with the message that says how to get it.
 */
export async function containedWrites(start: string): Promise<ContainedWrites> {
  const native = await loadNativeBinding();
  const from = await repositoryTop(start) ?? dirname(resolve(start));
  const parts = (path: string) => relative(from, resolve(path)).split(sep).filter(Boolean);
  return {
    writeNew: async (path, text) => native.writeNewContained(from, parts(path), text),
    edit: async (path, edit) => {
      const done = native.editContained(from, parts(path), text => edit(text) ?? null);
      if (done.refused) throw Object.assign(new Error(done.refused.message), { code: done.refused.code });
      return done.text ?? undefined;
    },
  };
}
