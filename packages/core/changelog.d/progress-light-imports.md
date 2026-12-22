### Changed

- An agent's progress hook and status line, and the other `pdd-kit tool progress` commands, no longer load every proof backend: each starts in about a quarter of a second instead of nearly one, with the same output. ([#741](https://github.com/githubnext/pdd-kit/issues/741))
