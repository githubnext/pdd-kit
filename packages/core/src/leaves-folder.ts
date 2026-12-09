import { isAbsolute } from "node:path";

import { insideFolder } from "./mcp/protocol-rules.ts";

/**
 * Whether `relativePath`, what `path.relative(folder, path)` gives, leads out of `folder`: it is absolute, as for a path
 * on another drive, or its first segment, up to the first `/` or `\`, is `..` itself. A name that merely starts with
 * two dots, such as `..cache`, stays inside. It is the roots rule `pdd-kit mcp` proves, `insideFolder`, negated.
 */
export const leavesFolder = (relativePath: string): boolean => !insideFolder(relativePath, isAbsolute(relativePath));
