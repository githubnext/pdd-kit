### Added

- `pdd-kit update` installs the latest stable PDD Kit release with the installer's checks, keeps your agents, settings and projects, and changes nothing when you're up to date. A source checkout gets `git pull` instructions instead.
  ([#699](https://github.com/githubnext/pdd-kit/issues/699))
- Agents show "PDD Kit <new> is available (installed: <old>). Run `pdd-kit update` to update." at most once a day when a newer stable release is out. PDD Kit looks the release up in the background at most once a day. Set `PDD_KIT_NO_UPDATE_CHECK=1` or `PDD_KIT_OFFLINE=1` to turn it off.
  ([#699](https://github.com/githubnext/pdd-kit/issues/699))
