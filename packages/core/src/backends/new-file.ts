import { randomBytes } from "node:crypto";
import { link, mkdir, rm, writeFile } from "node:fs/promises";
import { dirname, join } from "node:path";

/**
 * The errors of a hard link that a volume without them gives: EPERM (Linux's FAT), ENOTSUP and EOPNOTSUPP, ENOSYS,
 * EXDEV, and EISDIR, which Node reports for Windows' ERROR_INVALID_FUNCTION (FAT and exFAT). The image unpacker reads
 * them the same way.
 */
const noHardLink = new Set(["EPERM", "ENOTSUP", "EOPNOTSUPP", "ENOSYS", "EXDEV", "EISDIR"]);

/**
 * Writes `data` as a new file named `path`, never through what already has that name. It writes the file first in a
 * folder of its own, made beside `path`, and then gives it its name with a hard link, which makes a new name or fails,
 * never following or replacing what is there. A file made exclusively in its place ("wx") would instead be made, on
 * Windows, where a dangling link of its name leads. That folder is removed whatever happens. It fails, with a message
 * that says why without naming the file, when the name is taken, and when `path`'s volume can't make hard links, as
 * FAT can't; it never falls back to writing in place.
 */
export async function writeNewFile(path: string, data: string | Uint8Array): Promise<void> {
  const folder = join(dirname(path), `.pdd-kit-new-${randomBytes(8).toString("hex")}`);
  // Made exclusively, so the folder is this call's own: a name already taken is never written into, or removed.
  await mkdir(folder, { mode: 0o700 });
  try {
    const staged = join(folder, "file");
    await writeFile(staged, data, { flag: "wx" });
    try {
      await link(staged, path);
    } catch (error) {
      const code = (error as NodeJS.ErrnoException).code;
      if (code === "EEXIST") throw new Error("something already has its name");
      if (code !== undefined && noHardLink.has(code)) throw new Error(`its volume must support hard links, which pdd-kit makes the file with (${code})`);
      throw error;
    }
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
}
