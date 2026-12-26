### Fixed

- `pdd-kit tool tla tlc` and the TLA+ prove and CI commands report `UNCHECKED` when TLC warns that it checked liveness under a `CONSTRAINT` or `ACTION_CONSTRAINT`. They could pass a false liveness property before. To check liveness, bound the model in an action's guard instead. A safety property under a constraint still passes. With TLC's `-nowarning`, `tlc` also reports `UNCHECKED` for any configuration with both a constraint and a property, so run it without that option.
  ([#809](https://github.com/githubnext/pdd-kit/issues/809))
