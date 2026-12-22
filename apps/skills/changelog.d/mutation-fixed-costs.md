### Changed

- The planning, proving and backend skills no longer have your agent run a sample mutation run just before the full run that `spec-quality` needs. `pdd-prove` asks it to finish edits to the source and research before the final proof check, since a later edit makes that check's receipt stale. ([#742](https://github.com/githubnext/pdd-kit/issues/742))
