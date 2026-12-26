### Fixed

- `proved` no longer rests on a file outside the unit's own folder that can change unseen. A passing trust check now records the files that it and its tools read, such as a `#[path]` module, a path dependency, an imported TypeScript or Lean file, a C header, an MSBuild import or a module a TLA+ spec extends. If git ignores one, or it is outside the project, PDD Kit names it and doesn't count the run. An ignored `Cargo.lock`, `lake-manifest.json` or `package-lock.json` that the check read counts too, and so does a file such as `.cargo/config.toml` or `tsconfig.json` that git ignores, once one appears where the check looked and found none. Let git track the file, then run the check again. The check's own result and exit code don't change. A plan you haven't recorded as `proved` yet needs its trust check run once more after you update, since earlier receipts don't list the files.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
- An edit to a file marked with `git update-index --assume-unchanged` or `--skip-worktree` now makes an earlier passing check out of date, as an edit to any other file does.
  ([#801](https://github.com/githubnext/pdd-kit/pull/801) by [@jay23606](https://github.com/jay23606))
- A Verus crate that links to a package outside the project no longer has its passing check left out of the progress record. When an unrelated crate's check can't be counted, `proved` no longer blames that crate's file.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
- When a passing check can't be recorded because TLC's `--config` is outside the project, or because `--crate` is a link or outside the project, PDD Kit says so and names the fix. Before, it printed nothing.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
- `pdd-kit tool tla tlc --config` works with a configuration outside the spec's folder. Before, TLC said `File not found`.
  ([#800](https://github.com/githubnext/pdd-kit/issues/800))
