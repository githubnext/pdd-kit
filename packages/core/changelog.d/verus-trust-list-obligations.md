### Fixed

- `pdd-kit tool verus trust --expect trusted.txt` no longer passes when a `pdd_spot` test isn't verified, such as one that no test target compiles. It also fails on each trait impl that your build compiles, Verus doesn't verify and the list doesn't name, such as `unsafe impl Send for Handle`. Copy the name from each `NOT LISTED` line into the list, for example `unsafe_impl Send for app::Handle`. Then run `pdd-kit tool verus trust-gate` to update the gate your CI runs.
  ([#785](https://github.com/githubnext/pdd-kit/issues/785))
- `pdd-kit tool verus trust` no longer passes over an impl whose header holds a const argument in braces, such as `unsafe impl Fits<{ N }> for Buf<N>`, or whose trait is renamed to a raw or non-ASCII name. It asks for a `// TRUSTED:` comment on each, so a crate that passed before can now fail.
  ([#797](https://github.com/githubnext/pdd-kit/pull/797))
