import { gobraPin } from "../gobra-kit/pins.ts";
import { fixedSources, type ToolSource } from "../source.ts";

export const gobraToolSource: ToolSource = {
  name: "gobra",
  title: "Gobra (Viper verifier for Go)",
  repository: gobraPin.repository,
  version: gobraPin.version,
  commit: gobraPin.commit,
  places: [
    { path: "src/main/antlr4", holds: "GobraLexer.g4 and GobraParser.g4: the exact Go and annotation syntax Gobra parses" },
    { path: "src/main/scala/viper/gobra/frontend", holds: "CLI options (Config.scala), Go annotation rewriting (Gobrafier.scala), package resolution and type checking" },
    { path: "src/main/scala/viper/gobra/Gobra.scala", holds: "In-file options, verification stages and the conditions for writing stats.json" },
    { path: "src/main/scala/viper/gobra/ast/internal/transform", holds: "Internal AST passes, including OverflowChecksTransform.scala" },
    { path: "src/main/scala/viper/gobra/translator/encodings", holds: "How integers, floats, strings, slices, maps, structs, and channels encode to Viper" },
    { path: "src/main/scala/viper/gobra/reporting", holds: "Error reporting and StatsCollector.scala (the stats.json schema)" },
    { path: "src/main/resources/stubs", holds: "Built-in Go standard library stubs bundled inside gobra.jar" },
    { path: "src/test/resources", holds: "Regression cases, unsupported Go features and stats collector examples" },
  ],
  refusals: "git grep -n -i -E 'not supported|unsupported|violation' -- 'src/main/scala'",
};

export const gobraSources = fixedSources([gobraToolSource]);
