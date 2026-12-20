import { mkdtemp, mkdir, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { printedPath, printedTail } from "../../workflows/lib/printed-path.ts";
import { pathFrom, realPathAsStored, repositoryPath } from "../../workflows/lib/repository-paths.ts";
import { gobraRunner } from "./runner.ts";
import { cleanGobraEnv, goInputs } from "./unit.ts";

export interface GoSnapshot {
  root: string;
  packages: string[][];
  dependencies: Set<string>;
}

const snapshotProgram = "package main\n\n" + String.raw`import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

func must[T any](value T, err error) T {
	if err != nil {
		fail("%v", err)
	}
	return value
}

func fail(format string, args ...any) {
	fmt.Fprintf(os.Stderr, format+"\n", args...)
	os.Exit(1)
}

func read(root *os.Root, name string) []byte {
	if !filepath.IsLocal(name) || name != filepath.Clean(name) {
		fail("invalid Go input %q", name)
	}
	parts := strings.Split(name, string(filepath.Separator))
	for _, part := range parts[:len(parts)-1] {
		before := must(root.Lstat(part))
		if !before.IsDir() {
			fail("not a regular directory on the way to %q", name)
		}
		child := must(root.OpenRoot(part))
		defer child.Close()
		if !os.SameFile(before, must(child.Stat("."))) {
			fail("folder changed on the way to %q", name)
		}
		root = child
	}
	leaf := parts[len(parts)-1]
	before := must(root.Lstat(leaf))
	if !before.Mode().IsRegular() {
		fail("not a regular file: %q", name)
	}
	file := must(root.Open(leaf))
	defer file.Close()
	info := must(file.Stat())
	const limit = 64 << 20
	if !os.SameFile(before, info) || !info.Mode().IsRegular() || info.Size() > limit {
		fail("changed or oversized Go input: %q", name)
	}
	data := must(io.ReadAll(io.LimitReader(file, limit+1)))
	if int64(len(data)) != info.Size() {
		fail("size changed while reading %q", name)
	}
	return data
}

func main() {
	source := must(os.OpenRoot(os.Args[1]))
	defer source.Close()
	original := must(source.Stat("."))
	var names []string
	if err := json.Unmarshal(must(os.ReadFile("inputs.json")), &names); err != nil {
		fail("%v", err)
	}
	digests := make(map[string][32]byte)
	for _, entry := range names {
		name := filepath.FromSlash(entry)
		data := read(source, name)
		digests[name] = sha256.Sum256(data)
		dest := filepath.Join("copy", name)
		if err := os.MkdirAll(filepath.Dir(dest), 0700); err != nil {
			fail("%v", err)
		}
		file := must(os.OpenFile(dest, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600))
		must(file.Write(data))
		if err := file.Close(); err != nil {
			fail("%v", err)
		}
	}
	staged := must(os.OpenRoot("copy"))
	defer staged.Close()
	must(os.Stdout.Write([]byte{1}))
	var ack [1]byte
	must(io.ReadFull(os.Stdin, ack[:]))
	if ack[0] != 1 {
		fail("incomplete verification")
	}
	for name, digest := range digests {
		if sha256.Sum256(read(source, name)) != digest || sha256.Sum256(read(staged, name)) != digest {
			fail("%s changed during verification. Run the check again.", name)
		}
	}
	if !os.SameFile(original, must(os.Stat(os.Args[1]))) {
		fail("repository changed during verification")
	}
}
`;

export async function withGoSnapshot(root: string, files: readonly string[], signal: AbortSignal | undefined, check: (snapshot: GoSnapshot, operation: AbortSignal) => Promise<void>): Promise<void> {
  signal?.throwIfAborted();
  const original = await goInputs(files, root);
  const scratch = await mkdtemp(join(tmpdir(), "pdd-kit-gobra-source-"));
  try {
    const copy = join(realPathAsStored(scratch), "copy");
    const names = new Map<string, string>();
    for (const file of original.dependencies) {
      const name: string = pathFrom(root, file);
      if (repositoryPath(root, file) !== name) throw new Error(`Go input is outside the project or reached through a link: ${printedPath(name)}`);
      names.set(file, name);
    }
    const target = (file: string) => join(copy, names.get(file)!);
    await mkdir(join(scratch, "copy"));
    await writeFile(join(scratch, "snapshot.go"), snapshotProgram, { flag: "wx", signal });
    await writeFile(join(scratch, "inputs.json"), JSON.stringify([...names.values()]), { flag: "wx", signal });
    const env: NodeJS.ProcessEnv = { ...cleanGobraEnv(), GOENV: "off", GOFLAGS: "", GO111MODULE: "off", GOWORK: "off", GOTOOLCHAIN: "local", GOPROXY: "off", CGO_ENABLED: "0" };
    delete env.GOOS;
    delete env.GOARCH;
    const run = gobraRunner(signal, {
      async onReady(operation) {
        await check({ root: copy, packages: original.packages.map(group => group.map(target)), dependencies: new Set([...names.keys()].map(target)) }, operation);
      },
    });
    const result = await run(["go", "run", "snapshot.go", root], scratch, env);
    if (result.code !== 0) throw new Error(result.incomplete ?? printedTail(result.stderr.trim()));
    signal?.throwIfAborted();
    const current = await goInputs(files, root);
    if (current.dependencies.size !== names.size || [...current.dependencies].some(file => !names.has(file))) {
      throw new Error("The Go package file list changed during verification. Run the check again.");
    }
  } finally {
    await rm(scratch, { recursive: true, force: true, maxRetries: 5 });
  }
}
