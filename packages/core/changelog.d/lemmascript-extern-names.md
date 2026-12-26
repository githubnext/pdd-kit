### Fixed

- `pdd-kit tool lemmascript trust` refuses an `//@ extern` contract that names something undefined, such as a misspelled constant, a `const` of the same file, or a function that your code never calls. Lean takes such a name as any value, or as one of its own, so the contract could prove anything. Write what the name stands for.
  ([#805](https://github.com/githubnext/pdd-kit/issues/805) by [@kanaiyathacker1980](https://github.com/kanaiyathacker1980))
- `pdd-kit tool lemmascript trust` checks the clauses of the `//@ extern` contracts that you write, as it checks those of your functions. It refuses an array read with nothing showing that the index is in range, a subtraction that stops at 0 in Lean, and a contract that promises that two arrays or records differ, because Lean compares their contents. Run `pdd-kit tool lemmascript trust-gate` to update the gate your CI runs.
  ([#806](https://github.com/githubnext/pdd-kit/pull/806))
- `pdd-kit tool lemmascript trust` refuses a contract that types an imported function's result as a natural number with `//@ type nat`. Your code reads the import's own type, which doesn't say so, and a proof could rest on a subtraction that stops at 0 in Lean. Leave the type a number, and promise the bound, such as `//@ ensures \result >= 0`.
  ([#806](https://github.com/githubnext/pdd-kit/pull/806))
