### Fixed

- `pdd-kit tool lemmascript trust` accepts a `declare function` that carries the `//@ extern` contract of a function the file imports by name, such as `//@ extern roundUp` above `declare function roundUpContract(x: number): number;`. Since 0.0.18, it refused that contract as `UNFAITHFUL`.
