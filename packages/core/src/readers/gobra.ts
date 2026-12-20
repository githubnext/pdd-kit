type GobraDiagnostic = { file: string; line: number; kind: "assert" | "ensures" };

export function readGobraOutput(stdout: string, stderr: string, commit: string): { errors: number | undefined; diagnostics: GobraDiagnostic[]; unread: string[] } {
  const diagnostics: GobraDiagnostic[] = [];
  const unread: string[] = [];
  let errors: number | undefined;
  let pinned = false;
  for (const stream of [stdout, stderr]) {
    const lines = stream.split(/\r?\n/);
    for (let i = 0; i < lines.length; i++) {
      const line = lines[i]!.trim();
      if (!line) continue;
      const build = /^Gobra \S+ \(([a-f0-9]{40})@[^()]+\)$/.exec(line);
      if (build && build[1] === commit && !pinned) {
        pinned = true;
        continue;
      }
      if (/^\(c\) Copyright ETH Zurich \d+ - \d+$/.test(line)) continue;
      const log = /^(?:.*\s)?(INFO|ERROR) viper\.gobra\.\S+ - (.*)$/.exec(line);
      const message = log?.[2] ?? line;
      if (log?.[1] === "INFO" && /^(?:Verifying package|Writing report to) .+/.test(message)) continue;
      const summary = /^Gobra found (\d+) errors?\.$/.exec(message);
      if (summary && errors === undefined && (summary[1] !== "0" || log?.[1] !== "ERROR")) {
        errors = Number(summary[1]);
        continue;
      }
      const error = /^Error at: <(.+):(\d+):\d+> (Postcondition might not hold|Assert might fail)\.$/.exec(message);
      if (error && /^Assertion .+ might not hold\.\s*$/.test(lines[i + 1] ?? "")) {
        diagnostics.push({ file: error[1]!, line: Number(error[2]), kind: error[3] === "Assert might fail" ? "assert" : "ensures" });
        i++;
        continue;
      }
      unread.push(line);
    }
  }
  if (!pinned) unread.push("missing pinned Gobra revision");
  if (errors === undefined) unread.push("missing Gobra completion summary");
  return { errors, diagnostics, unread };
}
