### Fixed

- The LemmaScript trust gate now needs a `// TRUSTED:` comment at the import of a function with a `//@ requires`, even when a file the gate checks proves it. lsc writes each call to an imported function as a plain Lean term, so nothing makes a proof show the call meets the `requires`. The comment says why each call does. Run `pdd-kit tool lemmascript trust-gate` to update a committed trust gate.
  ([#746](https://github.com/githubnext/pdd-kit/issues/746))
