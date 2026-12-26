### Fixed

- `pdd-kit tool lemmascript trust` refuses an `//@ extern` contract that names something undefined, such as a misspelled constant. Lean takes such a name as any value, so the contract could prove anything. The new `CONTRACT` line names what is undefined.
  ([#805](https://github.com/githubnext/pdd-kit/issues/805) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool lemmascript trust` also accepts a contract for one member of an import, such as `//@ extern fs.readFileSync`, which the `lemmascript-typescript` skill documents. Since 0.0.18, it refused that contract as `UNFAITHFUL`.
  ([#802](https://github.com/githubnext/pdd-kit/issues/802))
