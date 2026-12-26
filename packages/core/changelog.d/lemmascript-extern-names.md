### Fixed

- `pdd-kit tool lemmascript trust` refuses an `//@ extern` contract that names something undefined, such as a misspelled constant, or a `const` of the same file. Lean takes such a name as any value, so the contract could prove anything. Write the value itself in the contract.
  ([#805](https://github.com/githubnext/pdd-kit/issues/805) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool lemmascript trust` checks the clauses of `//@ extern` contracts as it checks those of your functions. It refuses an array read with nothing showing that the index is in range, and a length subtraction that can go below zero, because Lean and JavaScript give different answers there. Run `pdd-kit tool lemmascript trust-gate` to update the gate your CI runs.
  ([#806](https://github.com/githubnext/pdd-kit/pull/806))
