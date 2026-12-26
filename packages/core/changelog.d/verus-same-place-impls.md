### Fixed

- `pdd-kit tool verus trust` tells apart two impls that a macro puts in one place in your source, such as `Tag<u8>` and a second impl of `Tag<u16>` that an attribute macro adds. Before, an impl that Verus doesn't verify could pass as verified, and the one that Verus verifies was reported instead. Such a crate can now fail: add the `// TRUSTED:` comment that a `MISSING` line asks for, or the name that a `NOT LISTED` line prints. Then run `pdd-kit tool verus trust-gate` to update the gate your CI runs.
  ([#814](https://github.com/githubnext/pdd-kit/issues/814))
- `pdd-kit tool verus trust` counts a binary's verified impls as verified when its library has the same name and both have trait impls. Before, it reported them as impls that Verus doesn't verify. If you gave one a `// TRUSTED:` comment or a line in `trusted.txt` for that, remove it.
  ([#814](https://github.com/githubnext/pdd-kit/issues/814))
- The committed Verus trust gate ends every program that a command started when the command runs out of time. Before, it ended the command alone, and `cargo`'s own `rustc` could keep running. Run `pdd-kit tool verus trust-gate` to update a committed trust gate.
  ([#812](https://github.com/githubnext/pdd-kit/issues/812))
