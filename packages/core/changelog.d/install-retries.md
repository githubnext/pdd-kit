### Fixed

- Installing elan, Lean, Verus or rustup, and checking out LemmaScript, tries again after a short network failure. Before, one refused or stalled connection stopped the install, and a stalled one took five minutes to fail. To update these steps in your CI, run `pdd-ship` again.
  ([#790](https://github.com/githubnext/pdd-kit/pull/790))
