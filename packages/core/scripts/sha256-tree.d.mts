/**
 * One SHA-256 over a folder's files, refusing a folder with a name that isn't UTF-8 or holds a line break. For a folder of
 * only folders and regular files, with no backslash or carriage return in a name, it is what
 * `find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum` writes on Linux.
 */
export function sha256Tree(folder: string): Promise<string>;
