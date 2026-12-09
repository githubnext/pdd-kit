/**
 * The ledger a trust account fills as it reads, and the verdict it ends with. An account records each input it was
 * given (a source), each obligation it has to check, which names the source it was enumerated from, and each piece of
 * evidence the tools' own output shows; each problem it finds, each tool record it can't read and each source it can't
 * read whole, printing their lines as it goes. The verdict adds a line for a missing set of sources, each source not
 * accounted for, each obligation with no evidence and each piece of evidence with no obligation, then the last line,
 * which ledger-rules.ts decides: `trust account: justified` only on positive evidence for every obligation, with every
 * source accounted for. It imports only ledger-rules.ts, so the committed trust gate can carry it.
 */
import { accountedFor, hasMatch, justified, problemCount, type Ledger, type TrustFact } from "./ledger-rules.ts";

/** An empty ledger: no source yet, so nothing it could be justified on. */
export function newLedger(): Ledger {
  return { sources: [], empty: [], obligations: [], evidence: [], refusals: [], unread: [], incomplete: [] };
}

/**
 * Records `name`, an input the account was given, which it must account for: by an obligation enumerated from it, or
 * by its obligation source's word that it holds nothing to check.
 */
export function source(ledger: Ledger, name: string): void {
  ledger.sources.push(name);
}

/**
 * Records something the account has to check, enumerated from the source `from`: `kind` names what checks it, `key`
 * which one, so that evidence of the same kind and key, and only that, covers it; `where` is only shown.
 */
export function obligation(ledger: Ledger, from: string, kind: string, key: string, where: string): void {
  ledger.obligations.push({ kind, key, source: from, where });
}

/** Records what the tools' own output shows was checked, for the obligation of the same kind and key. */
export function evidence(ledger: Ledger, kind: string, key: string, where: string): void {
  ledger.evidence.push({ kind, key, source: "", where });
}

/** Records a problem the account found, and gives back `line`, its line, for the account to print. */
export function refusal(ledger: Ledger, line: string): string {
  ledger.refusals.push(line);
  return line;
}

/** Records a tool record the account can't read, and gives back `line`, its line, for the account to print. */
export function unread(ledger: Ledger, line: string): string {
  ledger.unread.push(line);
  return line;
}

/** Records a source the account couldn't read whole, and gives back `line`, its line, for the account to print. */
export function incomplete(ledger: Ledger, line: string): string {
  ledger.incomplete.push(line);
  return line;
}

/**
 * Says that the obligation source read all of the source `name` and found nothing in it to check. Only that source
 * calls it, after reading everything: a read that fails records the source as incomplete instead.
 */
export function nothingToCheck(ledger: Ledger, name: string): void {
  ledger.empty.push(name);
}

/** The last line of an account that holds, which the prove command and CI read. */
export const justifiedLine = "trust account: justified";

/** The line for an obligation no evidence covers. */
const uncoveredLine = (fact: TrustFact) => `UNPROVED   ${fact.where}  ${fact.kind} ${fact.key}: the tools' output holds no evidence for it`;

/** The line for evidence that covers no obligation. */
const strayLine = (fact: TrustFact) => `STRAY      ${fact.where}  ${fact.kind} ${fact.key}: evidence for nothing the account had to check`;

/**
 * The lines the verdict adds after the account's own, ending with its last line, and whether the account holds: a line
 * for a missing set of sources, each source not accounted for, each obligation no evidence of its kind and key covers,
 * and each piece of evidence that covers no obligation, then `trust account: justified` only when the ledger has no
 * problem at all, else how many.
 */
export function verdict(ledger: Ledger): { lines: string[]; justified: boolean } {
  const lines: string[] = [];
  if (ledger.sources.length === 0) lines.push("EMPTY      the account was given nothing to check: an account with no source proves nothing");
  for (const name of ledger.sources) if (!accountedFor(name, ledger.obligations, ledger.empty)) lines.push(`SKIPPED    ${name}: no obligation was enumerated from it, and nothing says it holds none`);
  for (const fact of ledger.obligations) if (!hasMatch(fact, ledger.evidence)) lines.push(uncoveredLine(fact));
  for (const fact of ledger.evidence) if (!hasMatch(fact, ledger.obligations)) lines.push(strayLine(fact));
  const holds = justified(ledger);
  lines.push(holds ? justifiedLine : `trust account: ${problemCount(ledger)} problem(s): read the lines above`);
  return { lines, justified: holds };
}
