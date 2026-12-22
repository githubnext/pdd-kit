### Changed

- On Linux x64, LemmaScript's proof check, mutation's refuted-SPOT step and `report --axioms` run Lean's audit and command reader as native programs. They are about twice as fast and print exactly what `lean --run` prints. `pdd-kit tool lemmascript install` builds them once per pinned Lean, in `<tools>/lean-helpers/`, which uses about 450 MB. pdd-kit runs a build only when its SHA-256 matches the one pdd-kit pins. Otherwise, as on other platforms, both programs run through Lean's interpreter. `pdd-kit tool lemmascript trust` and the committed trust gate say on stderr which way each program ran. Run `pdd-kit tool lemmascript install` once to build them.
  ([#743](https://github.com/githubnext/pdd-kit/issues/743))
