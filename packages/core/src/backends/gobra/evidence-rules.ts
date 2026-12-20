export function gobraBodyEvidence(
  trusted: boolean, isAbstract: boolean, fromImport: boolean, sameTask: boolean,
  hasBody: boolean, verified: boolean, success: boolean, refutation: boolean,
): boolean {
  // Only a checked local body from this task can count, and a failure counts only for a refutation
  //@ ensures \result <==> (!trusted && !isAbstract && !fromImport && sameTask && hasBody && verified && (refutation ? !success : success))
  if (trusted || isAbstract || fromImport || !sameTask) return false;
  return hasBody && verified && success !== refutation;
}
