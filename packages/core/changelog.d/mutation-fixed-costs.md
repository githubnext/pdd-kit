### Changed

- `pdd-kit tool <backend> mutate` prints what it spent before its first mutant, the unmutated check's share of it and how many outcomes its cache holds, before any mutant runs, and again on the summary's `Fixed costs:` line. `--budget` now counts from the first mutant, so a budget shorter than the unmutated check still runs mutants. Each mutant's outcome is the same as before. `--help` and the spec-quality guide say when more `--jobs` pay off on a large machine, and what they cost. ([#742](https://github.com/githubnext/pdd-kit/issues/742))
