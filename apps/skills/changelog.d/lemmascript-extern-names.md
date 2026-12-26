### Fixed

- The `lemmascript-typescript` skill tells your agent to import a package's function by its name before it states a contract for it. It used to suggest a dotted contract such as `//@ extern fs.readFileSync`, which the trust gate refuses.
  ([#806](https://github.com/githubnext/pdd-kit/pull/806))
