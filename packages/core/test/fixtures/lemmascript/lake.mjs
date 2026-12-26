// A fake `lake`: `--version`, which names the lean-toolchain of its working directory as elan would pick it, `build` (which fails with the text of fake-lake-fail.txt in its working directory when that exists), and the audit program, which answers with fake-audit.jsonl and counts its records, not its `states` lines. Each audit adds a line of its modules to fake-audit-calls.log, and when fake-audit-edits.txt says `append <file>` or `rewrite <file>`, from the working directory, appends a line to that file or writes it again as it is, as an edit made while the audit runs. `query +<module>:transImports` lists the modules of the sources in src that each module's own source imports, however deep, and `env <node> …` runs Node.js with src as Lean's source path.
import { execFileSync } from "node:child_process";
import { appendFileSync, existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const cwd = process.cwd();
const [command, ...rest] = process.argv.slice(2);
if (command === "--version") {
  const toolchain = existsSync(join(cwd, "lean-toolchain")) ? readFileSync(join(cwd, "lean-toolchain"), "utf8").trim() : "elan's default";
  console.log(`Lake version 5.0.0 (the fake, for ${toolchain})`);
} else if (command === "build") {
  if (existsSync(join(cwd, "fake-lake-fail.txt"))) {
    process.stderr.write(readFileSync(join(cwd, "fake-lake-fail.txt"), "utf8"));
    process.exit(1);
  }
  process.stdout.write(rest.length ? `Built ${rest.join(", ")}\n` : "Build completed successfully.\n");
} else if (command === "query" && rest.every(word => /^\+.+:transImports$/.test(word))) {
  const source = module => join(cwd, "src", ...[...module.matchAll(/«([^«»]+)»|[^.«»]+/gu)].map(part => part[1] ?? part[0])) + ".lean";
  const imports = module => readFileSync(source(module), "utf8").split("\n").flatMap(line => /^import (\S+)$/.exec(line)?.[1] ?? []).filter(name => existsSync(source(name)));
  const listed = new Set();
  const follow = module => { for (const name of imports(module)) if (!listed.has(name)) { listed.add(name); follow(name); } };
  for (const word of rest) follow(word.slice(1, -":transImports".length));
  process.stdout.write([...listed].map(name => `${name}\n`).join(""));
} else if (command === "env" && rest[0] === process.execPath) {
  process.stdout.write(execFileSync(process.execPath, rest.slice(1), { env: { ...process.env, LEAN_SRC_PATH: join(cwd, "src"), LEAN_SYSROOT: join(cwd, "lean") } }));
} else if (command === "env" && /(^|[\\/])lean(\.exe)?$/.test(rest[0] ?? "") && rest[1] === "--run" && rest[2]?.endsWith("PddKitAudit.lean")) {
  const modules = rest.slice(3).filter(argument => !argument.startsWith("--"));
  const constants = readFileSync(join(cwd, "fake-audit.jsonl"), "utf8").split("\n").filter(Boolean);
  const counted = constants.filter(line => !Object.hasOwn(JSON.parse(line), "states")).length;
  appendFileSync(join(cwd, "fake-audit-calls.log"), `${rest.slice(3).join(" ")}\n`);
  if (existsSync(join(cwd, "fake-audit-edits.txt"))) {
    const [how, path] = readFileSync(join(cwd, "fake-audit-edits.txt"), "utf8").trim().split(" ");
    if (how === "rewrite") writeFileSync(join(cwd, path), readFileSync(join(cwd, path)));
    else appendFileSync(join(cwd, path), "// edited while the audit ran\n");
  }
  process.stdout.write([...modules.map(module => JSON.stringify({ module })), ...constants, JSON.stringify({ constants: counted })].map(line => `${line}\n`).join(""));
} else {
  process.stderr.write(`the fake lake doesn't run: lake ${[command, ...rest].join(" ")}\n`);
  process.exit(2);
}
