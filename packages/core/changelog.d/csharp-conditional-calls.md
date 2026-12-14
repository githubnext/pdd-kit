### Added

- C# project discovery recognizes the `FStarLang.PalCSharp.Annotations` NuGet package.
  ([#658](https://github.com/githubnext/pdd-kit/issues/658))

### Fixed

- The C# trust gate no longer reports `DRIFT` for calls nested in arguments that Release omits with a `[Conditional]` call. It still checks bindings and calls that can run. Regenerate your CI gate with `pdd-kit tool pulse-csharp trust-gate`.
  ([#658](https://github.com/githubnext/pdd-kit/issues/658))
