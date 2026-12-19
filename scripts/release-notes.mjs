#!/usr/bin/env node
import { join } from "node:path";

import { isPrerelease, isReleaseTag } from "../packages/core/src/release-rules.ts";
import { compareVersions } from "../packages/core/src/update-check.ts";
import { buildReleaseNotes, changelogDirectories, readChangelogFile } from "./build-release-notes.ts";

const [tag = "", flag] = process.argv.slice(2);
const prerelease = isPrerelease(tag);
if (!isReleaseTag(tag) || flag !== String(prerelease)) {
  console.error("Usage: node scripts/release-notes.mjs <tag> <prerelease>, such as 0.0.1 false or 0.2.0-rc.1 true.");
  process.exit(2);
}

const root = join(import.meta.dirname, "..");
const changelogs = changelogDirectories(root).map(directory => readChangelogFile(join(root, directory, "CHANGELOG.md")) ?? "");
const repo = "https://github.com/githubnext/pdd-kit";
const headings = changelogs[0].matchAll(/^## \[([^\]\r\n]+)\](?: - \d{4}-\d{2}-\d{2})?[ \t]*$/gm);
const previous = headings.map(([, version]) => version)
  .find(version => isReleaseTag(version) && (prerelease || !isPrerelease(version)) && compareVersions(version, tag) === -1);
const history = previous
  ? `**Full Changelog**: ${repo}/compare/${previous}...${tag}`
  : `[View commits through ${tag}](${repo}/commits/${tag}/)`;
const changes = buildReleaseNotes(tag, changelogs);
const warning = prerelease
  ? `PDD Kit ${tag} is a prerelease. These commands install it instead of the latest stable release.\n\n`
  : "";

process.stdout.write(`## What's Changed

${[changes, history].filter(Boolean).join("\n\n")}

## Install

${warning}**macOS and Linux**

\`\`\`bash
curl -fsSL https://raw.githubusercontent.com/githubnext/pdd-kit/${tag}/scripts/install.sh | bash -s -- --version ${tag}
\`\`\`

**Windows (PowerShell)**

\`\`\`powershell
& ([scriptblock]::Create((irm https://raw.githubusercontent.com/githubnext/pdd-kit/${tag}/scripts/install.ps1))) -Version ${tag}
\`\`\`

The installer checks the archive against \`SHA256SUMS\`. [Verify a download](${repo}/blob/main/docs/reference/verifying-your-install.md#check-a-release-download) · [Installation options](${repo}#install)
`);
