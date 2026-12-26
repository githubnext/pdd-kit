### Fixed

- The `tla` skill says to bound a counter in the action's guard, not with a `CONSTRAINT`, when you check liveness, because a false liveness property can hold under a constraint.
  ([#809](https://github.com/githubnext/pdd-kit/issues/809))
