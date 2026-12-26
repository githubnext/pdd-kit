### Fixed

- `pdd-kit tool verus trust --expect trusted.txt` no longer passes over trust that only your sources show: an attribute that links an item, such as `#[no_mangle]`, a build script, an `external_trait_specification`, and an attribute or module that only the build compiles. Review each `NOT LISTED` line, and add its name to the list, such as `linking_attribute no_mangle on malloc in src/lib.rs`. Where it says that no line can approve an item, change the code as it says. A line names an item, not its content. To keep each reason on the code it is about, move the project in place, with no `trusted.txt`. It refuses a hand-written `#[automatically_derived]` whatever the list says.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` recognizes a trait that a dependency re-exports under another name, such as `pub use core::cmp::Eq as Same;`, with a trust list or without one. A crate that passed before can now need a `// TRUSTED:` comment on `impl dep::Same for T {}`.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` counts a `Drop` impl that Verus verifies, one with `opens_invariants none no_unwind` inside `verus!`, as verified. If you gave one a `// TRUSTED:` comment, the check now reports the comment as `STRAY`. Remove it, or remove the type's `drop` line from `trusted.txt`.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` no longer asks for a `// TRUSTED:` comment on an attribute in a `macro_rules!` matcher, such as `$(#[$m:meta])*`. If you added one there, remove it. An attribute that the macro writes, such as `#[$m]`, still needs one, and so does a matcher's when another macro could rewrite the definition.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` no longer reports a library's `Drop` impl when it checks a binary with the same name as the library, whether Verus verifies the impl or its `// TRUSTED:` comment is in place.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
