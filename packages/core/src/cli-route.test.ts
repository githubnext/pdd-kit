import assert from "node:assert/strict";
import { test } from "node:test";

import { isCommandWord, type LeadingRoute, routeLeadingWords, routeParsed, type RoutedRequest } from "./cli-route.ts";

// pdd_spot: uninstall names a pdd-kit command, and Uninstall, in another case, names none.
//@ ensures \result === true
export function spotCommandWords(): boolean {
  return isCommandWord("uninstall") && !isCommandWord("Uninstall");
}
test("spotCommandWords", () => assert.equal(spotCommandWords(), true));

// pdd_spot: pdd-kit tool hands the tool its options as they are, --help included.
//@ ensures \result === { command: "tool", args: ["verus", "--help", "-x", "--"] }
export function spotToolKeepsOptions(): LeadingRoute {
  return routeLeadingWords(["tool", "verus", "--help", "-x", "--"]);
}
test("spotToolKeepsOptions", () => assert.deepEqual(spotToolKeepsOptions(), { command: "tool", args: ["verus", "--help", "-x", "--"] }));

// pdd_spot: pdd-kit setup hands setup every word after it, options it doesn't know included.
//@ ensures \result === { command: "setup", args: ["--dry-run", "--agents", "claude", "--no-such-option"] }
export function spotSetupKeepsWords(): LeadingRoute {
  return routeLeadingWords(["setup", "--dry-run", "--agents", "claude", "--no-such-option"]);
}
test("spotSetupKeepsWords", () => assert.deepEqual(spotSetupKeepsWords(), { command: "setup", args: ["--dry-run", "--agents", "claude", "--no-such-option"] }));

// pdd_spot: pdd-kit uninstall hands setup every word after it.
//@ ensures \result === { command: "uninstall", args: ["--yes", "--purge"] }
export function spotUninstallKeepsWords(): LeadingRoute {
  return routeLeadingWords(["uninstall", "--yes", "--purge"]);
}
test("spotUninstallKeepsWords", () => assert.deepEqual(spotUninstallKeepsWords(), { command: "uninstall", args: ["--yes", "--purge"] }));

// pdd_spot: pdd-kit help uninstall asks uninstall for its own help.
//@ ensures \result === { command: "uninstall", args: ["--help"] }
export function spotHelpUninstall(): LeadingRoute {
  return routeLeadingWords(["help", "uninstall"]);
}
test("spotHelpUninstall", () => assert.deepEqual(spotHelpUninstall(), { command: "uninstall", args: ["--help"] }));

// pdd_spot: an option before tool leaves the words to parseArgs.
//@ ensures \result === { command: "parse" }
export function spotOptionFirstParses(): LeadingRoute {
  return routeLeadingWords(["--help", "tool"]);
}
test("spotOptionFirstParses", () => assert.deepEqual(spotOptionFirstParses(), { command: "parse" }));

// pdd_spot: a command pdd-kit doesn't have is a usage error that names it.
//@ ensures \result === { command: "usage-error", problem: "pdd-kit has no command \"provision\"." }
export function spotUnknownCommand(): RoutedRequest {
  return routeParsed(["provision"], false, false);
}
test("spotUnknownCommand", () => assert.deepEqual(spotUnknownCommand(), { command: "usage-error", problem: 'pdd-kit has no command "provision".' }));

// pdd_spot: an unknown command is a usage error even with --help and --version.
//@ ensures \result === { command: "usage-error", problem: "pdd-kit has no command \"provision\"." }
export function spotUnknownCommandBeatsOptions(): RoutedRequest {
  return routeParsed(["provision", "tool"], true, true);
}
test("spotUnknownCommandBeatsOptions", () => assert.deepEqual(spotUnknownCommandBeatsOptions(), { command: "usage-error", problem: 'pdd-kit has no command "provision".' }));

// pdd_spot: pdd-kit help with a topic that names no command is a usage error.
//@ ensures \result === { command: "usage-error", problem: "pdd-kit help takes one command, not \"provision\"." }
export function spotUnknownHelpTopic(): RoutedRequest {
  return routeParsed(["help", "provision"], false, false);
}
test("spotUnknownHelpTopic", () => assert.deepEqual(spotUnknownHelpTopic(), { command: "usage-error", problem: 'pdd-kit help takes one command, not "provision".' }));

// pdd_spot: pdd-kit --help tool is the tool's own help.
//@ ensures \result === { command: "tool", args: ["--help"] }
export function spotHelpTool(): RoutedRequest {
  return routeParsed(["tool"], true, false);
}
test("spotHelpTool", () => assert.deepEqual(spotHelpTool(), { command: "tool", args: ["--help"] }));

// pdd_spot: pdd-kit help mcp is the mcp help.
//@ ensures \result === { command: "help", topic: "mcp" }
export function spotHelpMcp(): RoutedRequest {
  return routeParsed(["help", "mcp"], false, false);
}
test("spotHelpMcp", () => assert.deepEqual(spotHelpMcp(), { command: "help", topic: "mcp" }));

// pdd_spot: pdd-kit mcp --help prints the mcp help, whatever words follow mcp.
//@ ensures \result === { command: "help", topic: "mcp" }
export function spotMcpHelpWithWords(): RoutedRequest {
  return routeParsed(["mcp", "provision"], true, false);
}
test("spotMcpHelpWithWords", () => assert.deepEqual(spotMcpHelpWithWords(), { command: "help", topic: "mcp" }));

// pdd_spot: pdd-kit mcp with words after it is a usage error that quotes them.
//@ ensures \result === { command: "usage-error", problem: "pdd-kit mcp takes no arguments, not \"a b\"." }
export function spotMcpWords(): RoutedRequest {
  return routeParsed(["mcp", "a", "b"], false, false);
}
test("spotMcpWords", () => assert.deepEqual(spotMcpWords(), { command: "usage-error", problem: 'pdd-kit mcp takes no arguments, not "a b".' }));

// pdd_refute: tool_drops_its_options
//@ skip
//@ ensures \result === { command: "tool", args: ["verus"] }
export function refuteToolDropsOptions(): LeadingRoute {
  return routeLeadingWords(["tool", "verus", "--help"]);
}

// pdd_refute: setup_reads_its_options_first
//@ skip
//@ ensures \result === { command: "parse" }
export function refuteSetupParsed(): LeadingRoute {
  return routeLeadingWords(["setup", "--help"]);
}

// pdd_refute: unknown_command_with_help_is_help
//@ skip
//@ ensures \result === { command: "help", topic: undefined }
export function refuteUnknownCommandIsHelp(): RoutedRequest {
  return routeParsed(["provision"], true, false);
}

// pdd_refute: unknown_help_topic_is_help
//@ skip
//@ ensures \result === { command: "help", topic: undefined }
export function refuteUnknownHelpTopicIsHelp(): RoutedRequest {
  return routeParsed(["help", "provision"], false, false);
}
