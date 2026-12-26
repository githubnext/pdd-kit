### Fixed

- `pdd-kit tool tla tlc` and the TLA+ prove and CI commands report `UNCHECKED` when TLC finds no state, as with an initial predicate that contradicts itself. They passed such a model before, though TLC explored nothing.
