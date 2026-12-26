### Fixed

- `pdd-kit tool verus trust` reports an impl that Verus doesn't verify when a macro in its body writes another impl that Verus does verify. Before, it took the inner impl's verified method for the outer impl's. Such a crate can now fail: add the `// TRUSTED:` comment that a `MISSING` line asks for, or the name that a `NOT LISTED` line prints. The inner impl needs one too, because nothing places an impl that a macro writes this way.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))
- `pdd-kit tool verus trust` asks for a `// TRUSTED:` comment on an attribute such as `#[no_mangle]` in the matcher of a `macro_rules!` definition that a `macro` item writes.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))
- The committed Verus trust gate ends the `cargo` and `rustc` it started when only its own process is stopped, as when a CI job is cancelled. Run `pdd-kit tool verus trust-gate` to update a committed trust gate.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))
