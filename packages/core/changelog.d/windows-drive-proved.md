### Fixed

- Under WSL, when your project is on a Windows drive that can't keep PDD Kit's receipts, `proved` and `pdd-kit tool progress open` now name that as the cause and tell you how to move the project. Before, they said that your files had changed or that no run was recorded, even right after a passing check.
  ([#760](https://github.com/githubnext/pdd-kit/issues/760))
