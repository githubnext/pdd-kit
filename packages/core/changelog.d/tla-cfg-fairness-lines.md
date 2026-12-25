### Fixed

- `pdd-kit tool tla cfg` comments out every line of a `fairness` that spans several. Before, TLC read the lines after the first as configuration and refused the file.
