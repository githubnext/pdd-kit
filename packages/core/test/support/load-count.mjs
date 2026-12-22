/**
 * Counts the files a Node process loads, for the load-count guard and the trial's benchmark: run
 * `node --import <this file> <entry> …` with PDD_KIT_LOAD_COUNT naming a file, and when the process exits that file
 * holds `{"files": <n>, "typescript": <n>, "urls": [...]}`. The command's own output is left as it is.
 *
 * It counts every distinct file: URL a module resolves to, the entry and the TypeScript loader included. It counts in
 * the resolve step, which PDD Kit's TypeScript loader leaves alone, so the TypeScript files that loader reads itself,
 * short-circuiting the load step, are counted too, whichever of the two registered its hooks first.
 */
import { writeFileSync } from "node:fs";
import { registerHooks } from "node:module";

const out = process.env.PDD_KIT_LOAD_COUNT;
if (out !== undefined && out !== "") {
  const urls = new Set();
  registerHooks({
    resolve(specifier, context, nextResolve) {
      const resolved = nextResolve(specifier, context);
      if (resolved.url.startsWith("file:")) urls.add(resolved.url);
      return resolved;
    },
  });
  process.on("exit", () => {
    const all = [...urls];
    writeFileSync(out, `${JSON.stringify({ files: all.length, typescript: all.filter(url => url.endsWith(".ts")).length, urls: all })}\n`);
  });
}
