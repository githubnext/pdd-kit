import { isAbsolute } from "node:path";

export interface GoListPackage {
  Name: string;
  Dir: string;
  GoFiles?: string[];
  TestGoFiles?: string[];
  IgnoredGoFiles?: string[];
  InvalidGoFiles?: string[];
  CgoFiles?: string[];
  Imports?: string[];
  TestImports?: string[];
  Incomplete?: boolean;
  Error?: { Err: string };
}

const names = (value: unknown): value is string[] | undefined =>
  value === undefined || (Array.isArray(value) && value.every(item => typeof item === "string" && item.length > 0));

function isGoListPackage(value: unknown): value is GoListPackage {
  const pkg = value as Partial<GoListPackage> | null;
  return typeof pkg?.Name === "string" && pkg.Name.length > 0 && typeof pkg.Dir === "string" && isAbsolute(pkg.Dir)
    && names(pkg.GoFiles) && names(pkg.TestGoFiles) && names(pkg.IgnoredGoFiles) && names(pkg.InvalidGoFiles)
    && names(pkg.CgoFiles) && names(pkg.Imports) && names(pkg.TestImports)
    && (pkg.Incomplete === undefined || typeof pkg.Incomplete === "boolean")
    && (pkg.Error === undefined || typeof pkg.Error?.Err === "string");
}

export function readGoArchitecture(text: string): { records: string[]; unread: string[] } {
  if (!/^[a-z0-9]+(?:\r?\n)?$/.test(text)) return { records: [], unread: [text || "empty GOARCH"] };
  return { records: [text.trim()], unread: [] };
}

export function readGoList(text: string): { records: GoListPackage[]; unread: string[] } {
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    return { records: [], unread: [`go list -json output isn't JSON: ${error instanceof Error ? error.message : String(error)}`] };
  }
  if (!isGoListPackage(value)) return { records: [], unread: ["go list -json did not return one valid package object"] };
  return { records: [value], unread: [] };
}
