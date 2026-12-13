### Fixed

- `pdd-kit setup` no longer replaces a settings file that is a link to a missing
  file. It names the missing target and leaves the link, for the status line and
  for OpenCode's settings files. ([#645](https://github.com/githubnext/pdd-kit/issues/645))
- On Windows, `pdd-kit setup` adds no Copilot CLI status line when the path of
  `pdd-kit` holds a `%`, which cmd.exe would read as a variable, and says why. ([#645](https://github.com/githubnext/pdd-kit/issues/645))
- Running `pdd-kit setup` from PDD Kit in another place updates the status line
  it added to the new `pdd-kit` command, without asking again, and keeps your
  earlier status line so `pdd-kit uninstall` still puts it back. Before, uninstall
  could put back PDD Kit's old command instead. ([#645](https://github.com/githubnext/pdd-kit/issues/645))
