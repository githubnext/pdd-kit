### Breaking Changes

- A passing `trust` or `tlc` check saves evidence but no longer marks a plan `proved`. If you script progress, record `prove.attack --try N` for each review round. Run `pdd-kit tool progress record <key> proved` only after both independent reviewers pass the same round. After repairs, start a new round. ([#706](https://github.com/githubnext/pdd-kit/issues/706))

### Fixed

- Plan diagnostics now allow contracts in both the entrypoint and invariant sections. C# setup instructions no longer hide all of `PalSpecs.cs` from Release builds. ([#706](https://github.com/githubnext/pdd-kit/issues/706))
