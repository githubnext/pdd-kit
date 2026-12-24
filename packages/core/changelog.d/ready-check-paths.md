### Fixed

- `pdd-kit tool lemmascript ready` and `pdd-kit tool verus ready` find a package whose path has a space or a character outside ASCII. Before, LemmaScript's check could pass without building such a package.
