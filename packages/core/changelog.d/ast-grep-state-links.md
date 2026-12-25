### Fixed

- `ast_grep` refuses PDD Kit's `.pdd-kit` state folder when a path reaches it through a link, from a linked working folder, or in another case on a file system that ignores case. Before, it searched the files there.
