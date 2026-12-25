### Fixed

- `pdd-kit tool tla tlc` reports a property that the initial state violates, such as the `Init` of a specification it should refine, as a `COUNTEREXAMPLE` with that state. Before, it said that TLC couldn't check the spec.
