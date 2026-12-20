import { printedTail } from "../../workflows/lib/printed-path.ts";
import { gobraBodyEvidence } from "./evidence-rules.ts";

export interface GobraViperMemberStat {
  name: string;
  taskName: string;
  time: number;
  nodeType: string;
  success: boolean;
  cached: boolean;
  fromImport: boolean;
  hasBody: boolean;
  verified: boolean;
}

export interface GobraMemberStat {
  id: string;
  pkgId: string;
  pkg: string;
  name: string;
  args: string;
  nodeType: string;
  trusted: boolean;
  abstract: boolean;
  viperMembers: GobraViperMemberStat[];
  dependencies: string[];
}

export function gobraErrorLines(output: string): string[] {
  const lines = output.replace(/\r\n?/g, "\n").split("\n");
  const errors: string[] = [];
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i]!;
    if (line.includes("Error at:") || line.includes("ERROR viper.gobra.") || line.includes("Exception:") || line.includes("LogicException")) {
      errors.push(printedTail(line.trim()));
      const next = lines[i + 1]?.trim();
      if (line.includes("Error at:") && next && !next.startsWith("0") && !next.startsWith("1") && !next.startsWith("2")) {
        errors.push(printedTail(next));
      }
    }
  }
  return errors;
}

export function hasGobraEvidence(member: GobraMemberStat, vm: GobraViperMemberStat, refutation: boolean): boolean {
  if ((member.nodeType === "FunctionDeclaration" || member.nodeType === "MethodDeclaration") && vm.nodeType !== "Method" && vm.nodeType !== "Function") return false;
  return gobraBodyEvidence(member.trusted, member.abstract, vm.fromImport, vm.taskName === member.pkgId, vm.hasBody, vm.verified, vm.success, refutation);
}

export function gobraMemberStatus(member: GobraMemberStat) {
  const vms = member.viperMembers;
  if (vms.some(vm => !vm.success)) return "FAILED";
  if (vms.some(vm => vm.fromImport)) return "IMPORTED";
  if (!vms.length || vms.some(vm => vm.taskName !== member.pkgId || (vm.hasBody && !vm.verified))) return "UNVERIFIED";
  if (member.trusted) return "TRUSTED";
  if (member.abstract) return "ABSTRACT";
  if (vms.some(vm => hasGobraEvidence(member, vm, false))) return "VERIFIED";
  if (member.nodeType === "MethodSignature" || member.nodeType === "MethodPredicateSignature") return "SIGNATURE";
  return "UNVERIFIED";
}

const gobraNodes = new Set([
  "MethodDeclaration", "FunctionDeclaration", "MethodSignature", "FunctionPredicateDeclaration", "MethodPredicateDeclaration",
  "MethodImplementationProof", "MethodPredicateSignature", "PredicateConstructor", "Package", "Program",
]);
const viperNodes = new Set(["Function", "Predicate", "Method", "Domain"]);

function isViperMember(value: unknown): value is GobraViperMemberStat {
  const vm = value as Partial<GobraViperMemberStat> | null;
  return typeof vm?.name === "string" && vm.name.length > 0
    && typeof vm.taskName === "string" && vm.taskName.length > 0
    && typeof vm.nodeType === "string" && viperNodes.has(vm.nodeType)
    && typeof vm.time === "number" && Number.isFinite(vm.time)
    && typeof vm.success === "boolean" && typeof vm.verified === "boolean"
    && typeof vm.fromImport === "boolean" && typeof vm.hasBody === "boolean" && typeof vm.cached === "boolean";
}

function isGobraMember(value: unknown): value is GobraMemberStat {
  const member = value as Partial<GobraMemberStat> | null;
  return typeof member?.pkg === "string" && member.pkg.length > 0
    && typeof member.pkgId === "string" && member.pkgId.endsWith(` - ${member.pkg}`)
    && typeof member.name === "string" && member.name.startsWith(`${member.pkg}.`)
    && typeof member.args === "string" && member.id === member.pkgId + member.name.slice(member.pkg.length) + member.args
    && typeof member.nodeType === "string" && gobraNodes.has(member.nodeType)
    && typeof member.trusted === "boolean" && typeof member.abstract === "boolean"
    && Array.isArray(member.viperMembers) && member.viperMembers.every(isViperMember)
    && Array.isArray(member.dependencies) && member.dependencies.every(id => typeof id === "string");
}

export function parseGobraStats(text: string): GobraMemberStat[] {
  const parsed: unknown = JSON.parse(text);
  if (!Array.isArray(parsed)) throw new Error("Gobra stats.json is not a JSON array");
  const ids = new Set<string>();
  const viperIds = new Set<string>();
  const members: GobraMemberStat[] = [];
  for (const member of parsed) {
    if (!isGobraMember(member) || ids.has(member.id)) throw new Error(`Gobra stats.json: invalid or duplicate member at index ${members.length}`);
    ids.add(member.id);
    for (const vm of member.viperMembers) {
      const id = `${vm.taskName}-${vm.name}`;
      if (viperIds.has(id)) throw new Error(`Gobra stats.json: duplicate Viper member at index ${members.length}`);
      viperIds.add(id);
    }
    members.push(member);
  }
  for (const member of members) {
    if (member.dependencies.some(id => !ids.has(id))) throw new Error("Gobra stats.json: dependency with no matching member");
  }
  return members;
}
