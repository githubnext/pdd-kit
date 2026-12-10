import { existsSync } from "node:fs";
import { win32 } from "node:path";

import { absolutePathFolders, programOnPath, qualified } from "./backends/path-program.ts";

/**
 * The file a launch starts for `program`, its argv[0]: as given when it names a folder, or anywhere but Windows. On
 * Windows a bare name becomes its `.exe` in `env`'s PATH (`programOnPath`), since Windows' own search, which Node runs
 * in the process that starts the program, looks in the folder the program runs in first. Undefined when PATH's drive or
 * share folders hold none.
 */
export function launchFile(program: string, env: NodeJS.ProcessEnv = process.env, platform: NodeJS.Platform = process.platform): string | undefined {
  if (platform !== "win32" || /[\\/:]/.test(program)) return program;
  return programOnPath(program.replace(/\.exe$/i, ""), env, platform);
}

/** The environment variable that carries an `sh -c` script to sh on Windows (`launchArgs`). */
const scriptVariable = "PDD_KIT_SH_SCRIPT";

/**
 * What sh runs in place of a script `launchArgs` passes in `PDD_KIT_SH_SCRIPT`: the script as a new sh's own `-c`
 * script, with this sh's `$0` and arguments, once the variable is unset, so it is never in the new sh's environment.
 * One MSYS2 program passes another its arguments whole, with no Windows command line between them.
 */
const scriptFromVariable = 'set -- "$PDD_KIT_SH_SCRIPT" "$0" "$@"; unset PDD_KIT_SH_SCRIPT; exec /bin/sh -c "$@"';

/**
 * Whether `file`, by its absolute Windows path, is an MSYS2 program: msys2's runtime, msys-2.0.dll, is in its folder,
 * as in Git for Windows' usr\bin, or in the usr\bin beside it, as for Git for Windows' bin\sh.exe, which starts
 * usr\bin's sh with its own command line.
 */
const msysProgram = (file: string, exists: (path: string) => boolean) =>
  qualified(file) && [win32.join(win32.dirname(file), "msys-2.0.dll"), win32.join(win32.dirname(file), "..", "usr", "bin", "msys-2.0.dll")].some(exists);

/**
 * The arguments and environment a launch gives `file`, the program `launchFile` found. They are `args` and `env` as
 * given, except for an `sh -c` script on Windows when `file` is an MSYS2 sh, such as Git for Windows'. An MSYS2
 * program that a Windows program starts rebuilds its arguments from the single command line Windows passes it. It reads
 * a quoted word as a glob pattern (msys2-runtime's `build_argv` and `globify`, winsup/cygwin/dcrt0.cc), which keeps at
 * most 8,191 characters (MAXPATHLEN in winsup/cygwin/glob.cc) and turns each `\\` not before a `"` into one backslash.
 * pulse-c's check, longer than that, reached sh cut short. So the script goes to sh in an environment variable instead,
 * which Windows passes whole, as the only variable of that name in any case, and sh runs `scriptFromVariable`. The
 * script, and every program it runs, sees the same environment, `$0` and arguments as anywhere else.
 */
export function launchArgs(file: string, args: readonly string[], env: NodeJS.ProcessEnv, platform: NodeJS.Platform = process.platform, exists: (path: string) => boolean = existsSync): { args: string[]; env: NodeJS.ProcessEnv } {
  const script = args[1];
  if (platform !== "win32" || args[0] !== "-c" || script === undefined || !/^sh(?:\.exe)?$/i.test(win32.basename(file)) || !msysProgram(file, exists)) return { args: [...args], env };
  const others = Object.entries(env).filter(([name]) => name.toUpperCase() !== scriptVariable);
  return { args: ["-c", scriptFromVariable, ...args.slice(2)], env: { ...Object.fromEntries(others), [scriptVariable]: script } };
}

/** Why a launch started nothing, when `launchFile` found no file for `program`. */
export const notOnPath = (program: string) => `${program} isn't in any folder PATH names by its drive or share, so it wasn't started`;

/**
 * `env` for a program pdd-kit starts. On Windows it sets NoDefaultCurrentDirectoryInExePath, which Microsoft documents
 * for this: a program that looks up another by its bare name, as cmd.exe does for each command of a .cmd or .bat file
 * (`node` in npm's shims), then searches PATH only, never first the folder it runs in, which can hold a program of the
 * same name. pdd-kit's plugin launchers and installer set it for the same reason. Its PATH keeps only the folders that
 * name their drive or share (`absolutePathFolders`), as `launchFile` reads it: the variable keeps the search out of the
 * folder only where PATH doesn't name it, and a relative entry names a folder wherever the program runs. Each of the two
 * is kept once: of PATH's spellings, the one Node hands a child on Windows, the first in sort order. A PATH with no such
 * folder, or none at all, becomes Windows' own folder (`windowsFolder`): an empty or missing PATH names the folder a
 * shell such as Git for Windows' sh runs in.
 */
export function childEnv(env: NodeJS.ProcessEnv = process.env, platform: NodeJS.Platform = process.platform): NodeJS.ProcessEnv {
  if (platform !== "win32") return env;
  const path = Object.keys(env).filter(name => name.toUpperCase() === "PATH").sort()[0] ?? "Path";
  const others = Object.entries(env).filter(([name]) => !["PATH", "NODEFAULTCURRENTDIRECTORYINEXEPATH"].includes(name.toUpperCase()));
  const folders = absolutePathFolders({ [path]: env[path] }, platform).map(folder => folder.includes(";") ? `"${folder}"` : folder);
  return { ...Object.fromEntries(others), [path]: folders.length ? folders.join(";") : windowsFolder(env), NoDefaultCurrentDirectoryInExePath: "1" };
}

/**
 * Windows' own programs' folder: `System32` in SystemRoot when that names its drive or share and holds no `;` or `"`,
 * which PATH would read as more than one folder, else in `C:\Windows`.
 */
function windowsFolder(env: NodeJS.ProcessEnv): string {
  const name = Object.keys(env).filter(key => key.toUpperCase() === "SYSTEMROOT").sort()[0];
  const root = name === undefined ? undefined : env[name];
  return win32.join(root !== undefined && qualified(root) && !/[;"]/.test(root) ? root : "C:\\Windows", "System32");
}

/**
 * Sets {@link childEnv}'s variable in `env`, pdd-kit's own environment unless another is given. Node's own search for a
 * program pdd-kit starts by a bare name reads it from there, so on Windows that search then skips the folder pdd-kit
 * runs in too, and so does every program that inherits the environment. The `pdd-kit` command sets it first.
 */
export function searchPathOnly(env: NodeJS.ProcessEnv = process.env, platform: NodeJS.Platform = process.platform): void {
  if (platform !== "win32") return;
  for (const name of Object.keys(env)) if (name.toUpperCase() === "NODEFAULTCURRENTDIRECTORYINEXEPATH") delete env[name];
  env.NoDefaultCurrentDirectoryInExePath = "1";
}
