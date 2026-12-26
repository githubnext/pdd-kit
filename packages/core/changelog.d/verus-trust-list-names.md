### Breaking Changes

- `pdd-kit tool verus trust --expect trusted.txt` needs a line for every impl that it would ask for a `// TRUSTED:` comment on without a list, even when the list names the impl's methods, and names its trait and type by their full paths: `unsafe_impl core::marker::Send for app::Handle`, not `unsafe_impl Send for app::Handle`. A line now approves one impl. Before, a line could still match after an import or another impl changed what it stood for. If you have a `trusted.txt`, run the check. Remove each line it prints as `LISTED BUT NOT FOUND`, and review and add each name it prints as `NOT LISTED`. Where it says that no line can approve an impl, write the type itself in the impl, not an alias. Then run `pdd-kit tool verus trust-gate` to update the gate your CI runs.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))

### Fixed

- `pdd-kit tool verus trust --expect trusted.txt` no longer passes over trust that only your sources show: an attribute that links an item, such as `#[no_mangle]`, a build script, an `external_trait_specification`, and an attribute or module that only the build compiles. Add each name it prints, such as `linking_attribute no_mangle on malloc in src/lib.rs`. It refuses a hand-written `#[automatically_derived]` whatever the list says.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` recognizes a trait that a dependency re-exports under another name, such as `pub use core::cmp::Eq as Same;`, with a trust list or without one. A crate that passed before can now need a `// TRUSTED:` comment on `impl dep::Same for T {}`.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` counts a `Drop` impl that Verus verifies, one with `opens_invariants none no_unwind` inside `verus!`, as verified. If you gave one a `// TRUSTED:` comment, the check now reports the comment as `STRAY`. Remove it, or remove the type's `drop` line from `trusted.txt`.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` no longer asks for a `// TRUSTED:` comment on an attribute in a `macro_rules!` matcher, such as `$(#[$m:meta])*`. If you added one there, remove it. An attribute that the macro writes, such as `#[$m]`, still needs one.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
- `pdd-kit tool verus trust` no longer reports a library's `Drop` impl as `MISSING` when it checks a binary with the same name as the library.
  ([#799](https://github.com/githubnext/pdd-kit/issues/799))
