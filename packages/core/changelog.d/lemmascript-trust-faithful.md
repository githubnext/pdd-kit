### Fixed

- `pdd-kit tool lemmascript trust` and the committed trust gate now refuse every node and `//@` clause read that `report` marks `UNFAITHFUL`, the same faithful-subset check CI's clause check runs. Before, the gate could say `justified` for a proof that holds of code lsc's Lean computes otherwise than Node. Run `pdd-kit tool lemmascript trust-gate` to update a committed trust gate.
  ([#746](https://github.com/githubnext/pdd-kit/issues/746))
