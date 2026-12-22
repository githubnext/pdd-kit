### Added

- Under WSL, `pdd-kit tool <backend> ready` warns once when the project, a Lake package's `.lake`, pdd-kit's tools folder or `TMPDIR` is on a Windows drive (drvfs, or 9P serving drvfs), and `mutate` warns about a `--work` there when it starts. Proof checks there run about five times slower. The warning names each folder and the fix: clone the project into the Linux filesystem, such as `~/project`, and open it from Windows as `\\wsl$\<distribution>\home\<you>\project`. ([#740](https://github.com/githubnext/pdd-kit/issues/740))

### Changed

- When a gate's receipt can't be written, pdd-kit says that the run's output and exit code stand but the progress record can't count it toward `proved`. For a project on a Windows drive mounted without `metadata`, it names the drive as the cause: no folder there can be made private, which a receipt needs. ([#740](https://github.com/githubnext/pdd-kit/issues/740))
