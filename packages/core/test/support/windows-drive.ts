import { mkdtempSync, readdirSync } from "node:fs";
import { join } from "node:path";

import { isWindowsDrive } from "../../src/mount-rules.ts";
import { mountLines, readMountinfo } from "../../src/windows-drive.ts";

/**
 * A new folder on a Windows drive under WSL for a test to write in, which the test removes, or undefined when there is
 * none: off WSL, or when no drive takes a new folder. PDD_KIT_TEST_WINDOWS_TEMP names a folder on a drive to make it
 * in; otherwise it is made in the first `Users/<name>/AppData/Local/Temp` of a mounted drive that takes one.
 */
export function windowsDriveFolder(): string | undefined {
  const mountinfo = readMountinfo();
  if (mountinfo === undefined) return undefined;
  const drives = mountLines(mountinfo).filter(line => isWindowsDrive(line.fsType, line.superOptions)).map(line => line.mountPoint);
  const named = process.env.PDD_KIT_TEST_WINDOWS_TEMP;
  const candidates = named ? [named] : drives.flatMap(drive => {
    try {
      return readdirSync(join(drive, "Users")).map(user => join(drive, "Users", user, "AppData", "Local", "Temp"));
    } catch {
      return [];
    }
  });
  for (const folder of candidates) {
    try {
      return mkdtempSync(join(folder, "pdd-kit-740-"));
    } catch {
      continue;
    }
  }
  return undefined;
}
