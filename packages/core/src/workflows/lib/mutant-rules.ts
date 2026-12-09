// The decisions behind a mutation run that read no file and draw no random number: applying one mutant to a file's
// text, the order a seed's keys put a file's mutants in, and the sample a --max takes from that order. mutants.ts finds
// the mutants and draws the keys; this file only decides, so LemmaScript proves it (mutant-rules.proof.lean).

/** `text` with the span from `start` to `end` replaced by `replacement`. */
export function applied(text: string, start: number, end: number, replacement: string): string {
  //@ requires 0 <= start && start <= end && end <= text.length
  // Applying a mutant replaces exactly its span with its text and leaves every other character of the file as it was
  //@ ensures \result.length === text.length - (end - start) + replacement.length
  //@ ensures \result.slice(0, start) === text.slice(0, start)
  //@ ensures \result.slice(start, start + replacement.length) === replacement
  //@ ensures \result.slice(start + replacement.length, \result.length) === text.slice(end, text.length)
  return text.slice(0, start) + replacement + text.slice(end, text.length);
}

/**
 * For each operator, in the order the operators first appear, the index of its mutant with the smallest key, the first
 * such mutant when several share that key.
 */
export function operatorFirsts(operators: string[], keys: number[]): number[] {
  //@ requires operators.length === keys.length
  //@ ensures forall(k: nat, k < \result.length ==> 0 <= \result[k] && \result[k] < operators.length)
  //@ ensures forall(i: nat, i < operators.length ==> exists(k: nat, k < \result.length && operators[\result[k]] === operators[i]))
  //@ ensures forall(k: nat, forall(m: nat, k < \result.length && m < \result.length && operators[\result[k]] === operators[\result[m]] ==> k === m))
  //@ ensures forall(k: nat, forall(j: nat, k < \result.length && j < operators.length && operators[j] === operators[\result[k]] ==> keys[\result[k]] < keys[j] || (keys[\result[k]] === keys[j] && \result[k] <= j)))
  //@ ensures forall(k: nat, forall(m: nat, k < m && m < \result.length ==> exists(i: nat, i < operators.length && operators[i] === operators[\result[k]] && forall(j: nat, j <= i ==> operators[j] !== operators[\result[m]]))))
  //@ type i nat
  //@ type best nat
  //@ type j nat
  const firsts: number[] = [];
  for (let i = 0; i < operators.length; i++) {
    //@ invariant i <= operators.length
    //@ invariant forall(k: nat, k < firsts.length ==> 0 <= firsts[k] && firsts[k] < operators.length)
    //@ invariant forall(k: nat, k < firsts.length ==> exists(p: nat, p < i && operators[p] === operators[firsts[k]]))
    //@ invariant forall(p: nat, p < i ==> exists(k: nat, k < firsts.length && operators[firsts[k]] === operators[p]))
    //@ invariant forall(k: nat, forall(m: nat, k < firsts.length && m < firsts.length && operators[firsts[k]] === operators[firsts[m]] ==> k === m))
    //@ invariant forall(k: nat, forall(j: nat, k < firsts.length && j < operators.length && operators[j] === operators[firsts[k]] ==> keys[firsts[k]] < keys[j] || (keys[firsts[k]] === keys[j] && firsts[k] <= j)))
    //@ invariant forall(k: nat, forall(m: nat, k < m && m < firsts.length ==> exists(p: nat, p < operators.length && operators[p] === operators[firsts[k]] && forall(j: nat, j <= p ==> operators[j] !== operators[firsts[m]]))))
    //@ decreases operators.length - i
    if (!operators.slice(0, i).includes(operators[i]!)) {
      let best = i;
      for (let j = i + 1; j < operators.length; j++) {
        //@ invariant i < j && j <= operators.length
        //@ invariant i <= best && best < j
        //@ invariant operators[best] === operators[i]
        //@ invariant forall(q: nat, i <= q && q < j && operators[q] === operators[i] ==> keys[best] < keys[q] || (keys[best] === keys[q] && best <= q))
        //@ decreases operators.length - j
        if (operators[j] === operators[i] && keys[j]! < keys[best]!) best = j;
      }
      firsts.push(best);
    }
  }
  return firsts;
}

/**
 * The indices below `keys.length` that aren't in `firsts`, by key and, among equal keys, by index: the rest of the
 * mutant order after each operator's first.
 */
export function restByKey(firsts: number[], keys: number[]): number[] {
  //@ ensures forall(k: nat, k < \result.length ==> 0 <= \result[k] && \result[k] < keys.length && !(\result[k] in firsts))
  //@ ensures forall(i: nat, i < keys.length && !(i in firsts) ==> i in \result)
  //@ ensures forall(a: nat, forall(b: nat, a < b && b < \result.length ==> keys[\result[a]] < keys[\result[b]] || (keys[\result[a]] === keys[\result[b]] && \result[a] < \result[b])))
  // Note: an importing module's axiom for this contract needs a clause that names the result outside every forall.
  //@ ensures \result.length <= keys.length
  //@ type i nat
  //@ type at nat
  let rest: number[] = [];
  // Note: lsc makes i a Lean Nat, which an array of numbers can't hold, so index carries the same value as an integer.
  let index = 0;
  for (let i = 0; i < keys.length; i++) {
    //@ invariant i <= keys.length
    //@ invariant index === i
    //@ invariant rest.length <= i
    //@ invariant forall(k: nat, k < rest.length ==> 0 <= rest[k] && rest[k] < i && !(rest[k] in firsts))
    //@ invariant forall(p: nat, p < i && !(p in firsts) ==> p in rest)
    //@ invariant forall(a: nat, forall(b: nat, a < b && b < rest.length ==> keys[rest[a]] < keys[rest[b]] || (keys[rest[a]] === keys[rest[b]] && rest[a] < rest[b])))
    //@ decreases keys.length - i
    if (!firsts.includes(i)) {
      let at = 0;
      while (at < rest.length && keys[rest[at]!]! <= keys[i]!) {
        //@ invariant at <= rest.length
        //@ invariant forall(p: nat, p < at ==> keys[rest[p]] <= keys[i])
        //@ decreases rest.length - at
        at = at + 1;
      }
      rest = [...rest.slice(0, at), index, ...rest.slice(at)];
    }
    index = index + 1;
  }
  return rest;
}

/**
 * The mutant order of a file's mutants, given each one's operator and key: one mutant of each operator, by
 * {@link operatorFirsts}, then the rest by key, by {@link restByKey}.
 */
export function keyOrder(operators: string[], keys: number[]): number[] {
  //@ requires operators.length === keys.length
  // The mutant order lists every mutant exactly once, and lists a mutant of every operator before any operator's second
  //@ ensures forall(k: nat, k < \result.length ==> 0 <= \result[k] && \result[k] < operators.length)
  //@ ensures forall(i: nat, i < operators.length ==> i in \result)
  //@ ensures forall(a: nat, forall(b: nat, a < b && b < \result.length ==> \result[a] !== \result[b]))
  //@ ensures forall(a: nat, forall(b: nat, a < b && b < \result.length && operators[\result[a]] === operators[\result[b]] ==> forall(i: nat, i < operators.length ==> exists(k: nat, k < b && operators[\result[k]] === operators[i]))))
  const firsts = operatorFirsts(operators, keys);
  return [...firsts, ...restByKey(firsts, keys)];
}

/**
 * The indices, in file order, of the mutants a run of at most `max` tries, given `order`, the run's order of all of them:
 * every index when `max` allows, and otherwise those the first `max` of `order` list. A `max` with a fraction takes
 * the whole number below it, as `order.slice(0, max)` would.
 */
export function sampledIndices(order: number[], max: number): number[] {
  // A sample of at most max mutants is every mutant when there are no more than max, and otherwise the first max the order lists, in file order
  //@ ensures forall(a: nat, forall(b: nat, a < b && b < \result.length ==> \result[a] < \result[b]))
  //@ ensures forall(k: nat, k < \result.length ==> 0 <= \result[k] && \result[k] < order.length)
  //@ ensures order.length <= max ==> forall(i: nat, i < order.length ==> i in \result)
  //@ ensures order.length > max ==> forall(k: nat, k < \result.length ==> exists(j: nat, j < order.length && j < max && order[j] === \result[k]))
  //@ ensures order.length > max ==> forall(j: nat, j < order.length && j < max && 0 <= order[j] && order[j] < order.length ==> order[j] in \result)
  //@ type j nat
  //@ type i nat
  const head: number[] = [];
  for (let j = 0; j < order.length && j + 1 <= max; j++) {
    //@ invariant j <= order.length
    //@ invariant j === 0 || j <= max
    //@ invariant head.length === j
    //@ invariant forall(k: nat, k < j ==> head[k] === order[k])
    //@ decreases order.length - j
    head.push(order[j]!);
  }
  const picked: number[] = [];
  for (let i = 0; i < order.length; i++) {
    //@ invariant i <= order.length
    //@ invariant forall(k: nat, k < picked.length ==> 0 <= picked[k] && picked[k] < i)
    //@ invariant forall(a: nat, forall(b: nat, a < b && b < picked.length ==> picked[a] < picked[b]))
    //@ invariant order.length <= max ==> forall(p: nat, p < i ==> p in picked)
    //@ invariant order.length > max ==> forall(k: nat, k < picked.length ==> exists(j: nat, j < order.length && j < max && order[j] === picked[k]))
    //@ invariant order.length > max ==> forall(j: nat, j < order.length && j < max && 0 <= order[j] && order[j] < i ==> order[j] in picked)
    //@ decreases order.length - i
    if (order.length <= max || head.includes(i)) picked.push(i);
  }
  return picked;
}
