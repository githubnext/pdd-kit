### Fixed

- `proved` no longer rests on a file that can change unseen. When a trust check passes but git ignores a file of the unit, such as a `.proof.lean` or a generated `.rs` file, PDD Kit no longer counts the run, and names the file. Let git track the file, or take it out of the unit, then run the check again. The check's own result and exit code don't change.
  ([#769](https://github.com/githubnext/pdd-kit/issues/769))
