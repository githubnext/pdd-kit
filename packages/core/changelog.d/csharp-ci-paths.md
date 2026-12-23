### Fixed

- The `pulse-csharp` CI step checks C# files whose path has a space or a character outside ASCII. Before, it could pass without checking an annotated file that no project compiles. To update the step in your CI, run `pdd-ship` again.
