// Generated from secret-rules.ts by scripts/secret-rules.ts, which --check holds it to: never edit it, run that.
/**
 * The rules secret.mjs masks credentials and sends them by, proved with LemmaScript. Text is its UTF-16 code units, as a
 * JavaScript string holds it, so the rules hold for every text a credential or a log can be, lone surrogates and
 * characters outside the BMP among them. secret.mjs runs them from secret-rules.mjs, which `scripts/secret-rules.ts`
 * generates from this file with TypeScript's own compiler; its `--check` fails when the two differ.
 *
 * What stays trusted, in secret.mjs: turning text into code units and back, URL-encoding a credential, the credential
 * shapes' patterns and the spans their matches give, URL parsing and the loopback and origin-alone patterns, the Secret
 * class whose methods are the only ways out (envFor, stdin and headerFor), and sameAs's constant-time comparison.
 */
/**
 * How far the occurrence of `form` that starts at each unit of `text` reaches: `form.length` where all of `form`'s units
 * follow in order from that unit, and 0 elsewhere.
 */
export function occurrenceReach(text, form) {
    //@ type k nat
    //@ type j nat
    //@ type u nat
    // An occurrence of a credential is found at every unit where all its units follow in order, overlapping and repeated ones included, and nowhere else
    //@ ensures \result.length === text.length
    //@ ensures forall(k: nat, k < text.length && k + form.length <= text.length && forall(j: nat, j < form.length ==> text[k + j] === form[j]) ==> \result[k] === form.length)
    //@ ensures forall(k: nat, k < text.length && !(k + form.length <= text.length && forall(j: nat, j < form.length ==> text[k + j] === form[j])) ==> \result[k] === 0)
    const reach = [];
    let k = 0;
    while (k < text.length) {
        //@ invariant k <= text.length
        //@ invariant reach.length === k
        //@ invariant forall(p: nat, p < k && p + form.length <= text.length && forall(j: nat, j < form.length ==> text[p + j] === form[j]) ==> reach[p] === form.length)
        //@ invariant forall(p: nat, p < k && !(p + form.length <= text.length && forall(j: nat, j < form.length ==> text[p + j] === form[j])) ==> reach[p] === 0)
        //@ decreases text.length - k
        let same = k + form.length <= text.length;
        let u = k;
        let j = 0;
        while (j < form.length) {
            //@ invariant j <= form.length
            //@ invariant u === k + j
            //@ invariant same <==> (k + form.length <= text.length && forall(q: nat, q < j ==> text[k + q] === form[q]))
            //@ decreases form.length - j
            if (u < text.length && text[u] !== form[j])
                same = false;
            u = u + 1;
            j = j + 1;
        }
        reach.push(same ? form.length : 0);
        k = k + 1;
    }
    return reach;
}
/**
 * `covered` with every unit an occurrence reaches covered too: the occurrence that starts at unit `k` covers the
 * `reach[k]` units from `k` on.
 */
export function coveredBy(reach, covered) {
    //@ type i nat
    //@ requires reach.length === covered.length
    // A unit is masked when it was already, or when an occurrence that starts at or before it reaches past it, and no other unit is
    //@ ensures \result.length === covered.length
    //@ ensures forall(i: nat, i < covered.length ==> (\result[i] <==> (covered[i] || exists(k: nat, k <= i && i < k + reach[k]))))
    const out = [];
    let coverEnd = 0;
    let i = 0;
    while (i < covered.length) {
        //@ invariant i <= covered.length
        //@ invariant out.length === i
        //@ invariant forall(p: nat, p < i ==> (out[p] <==> (covered[p] || exists(k: nat, k <= p && p < k + reach[k]))))
        //@ invariant forall(p: nat, i <= p ==> (p < coverEnd <==> exists(k: nat, k < i && p < k + reach[k])))
        //@ decreases covered.length - i
        const ends = i + reach[i];
        if (ends > coverEnd)
            coverEnd = ends;
        out.push(covered[i] || i < coverEnd);
        i = i + 1;
    }
    return out;
}
/** `text` with each run of covered units, one unit long or more, written as one `mask`, and every other unit as it is. */
export function maskedUnits(text, covered, mask) {
    //@ type i nat
    //@ requires covered.length === text.length
    // Masking writes each unit that isn't covered as it is, in order, and each run of covered units as one mask, so it writes no covered unit
    //@ ensures \result.at.length === text.length + 1
    //@ ensures \result.at[0] === 0 && \result.at[text.length] === \result.units.length
    //@ ensures forall(i: nat, i < text.length && !covered[i] ==> \result.at[i + 1] === \result.at[i] + 1 && \result.units[\result.at[i]] === text[i])
    //@ ensures text.length > 0 && covered[0] ==> \result.at[1] === mask.length && forall(j: nat, j < mask.length ==> \result.units[j] === mask[j])
    //@ ensures forall(i: nat, i + 1 < text.length && !covered[i] && covered[i + 1] ==> \result.at[i + 2] === \result.at[i + 1] + mask.length && forall(j: nat, j < mask.length ==> \result.units[\result.at[i + 1] + j] === mask[j]))
    //@ ensures forall(i: nat, i + 1 < text.length && covered[i] && covered[i + 1] ==> \result.at[i + 2] === \result.at[i + 1])
    let units = [];
    const at = [0];
    let previous = false;
    let i = 0;
    while (i < text.length) {
        //@ invariant i <= text.length
        //@ invariant at.length === i + 1
        //@ invariant at[0] === 0 && at[i] === units.length
        //@ invariant forall(p: nat, p <= i ==> 0 <= at[p] && at[p] <= units.length)
        //@ invariant i === 0 ==> !previous
        //@ invariant forall(p: nat, p + 1 === i ==> (previous <==> covered[p]))
        //@ invariant forall(p: nat, p < i && !covered[p] ==> at[p + 1] === at[p] + 1 && units[at[p]] === text[p])
        //@ invariant i > 0 && covered[0] ==> at[1] === mask.length && forall(j: nat, j < mask.length ==> units[j] === mask[j])
        //@ invariant forall(p: nat, p + 1 < i && !covered[p] && covered[p + 1] ==> at[p + 2] === at[p + 1] + mask.length && forall(j: nat, j < mask.length ==> units[at[p + 1] + j] === mask[j]))
        //@ invariant forall(p: nat, p + 1 < i && covered[p] && covered[p + 1] ==> at[p + 2] === at[p + 1])
        //@ decreases text.length - i
        const here = covered[i];
        if (!here)
            units = units.concat([text[i]]);
        else if (!previous)
            units = units.concat(mask);
        at.push(units.length);
        previous = here;
        i = i + 1;
    }
    return { units: units, at: at };
}
/** Whether `units` hold a control character: a unit below 32, or 127. */
export function hasControlUnit(units) {
    //@ type i nat
    // A credential holds a control character when one of its units is below 32 or is 127
    //@ ensures \result <==> exists(i: nat, i < units.length && (units[i] < 32 || units[i] === 127))
    let found = false;
    let i = 0;
    while (i < units.length) {
        //@ invariant i <= units.length
        //@ invariant found <==> exists(p: nat, p < i && (units[p] < 32 || units[p] === 127))
        //@ decreases units.length - i
        const unit = units[i];
        if (unit < 32 || unit === 127)
            found = true;
        i = i + 1;
    }
    return found;
}
/**
 * Why headerFor refuses to send a credential bound to `bound` (when `hasOrigin`) to a destination, or "" when it sends
 * it. The destination is a URL when `isUrl`, with `origin` its origin and `protocol` its scheme, ws(s) taken as http(s);
 * `loopback` says its host is this machine's loopback, `proxied` that HTTP_PROXY or http_proxy is set, and `control` that
 * the credential holds a control character.
 */
export function headerRefusal(hasOrigin, bound, isUrl, origin, protocol, loopback, proxied, control) {
    // A credential goes in a header only to the origin it is bound to, over https or plain http straight to this machine's loopback with no HTTP proxy set, and never when it holds a control character
    //@ ensures \result === "" <==> (hasOrigin && isUrl && origin === bound && (protocol === "https:" || (protocol === "http:" && loopback)) && !(protocol === "http:" && proxied) && !control)
    // Note: the refusal names the first condition that fails, in this order.
    //@ ensures !hasOrigin ==> \result === "no origin"
    //@ ensures hasOrigin && !isUrl ==> \result === "not a URL"
    //@ ensures hasOrigin && isUrl && origin !== bound ==> \result === "another origin"
    //@ ensures hasOrigin && isUrl && origin === bound && protocol !== "https:" && !(protocol === "http:" && loopback) ==> \result === "unencrypted"
    //@ ensures hasOrigin && isUrl && origin === bound && protocol === "http:" && loopback && proxied ==> \result === "proxy"
    //@ ensures hasOrigin && isUrl && origin === bound && (protocol === "https:" || (protocol === "http:" && loopback && !proxied)) && control ==> \result === "control character"
    if (!hasOrigin)
        return "no origin";
    if (!isUrl)
        return "not a URL";
    if (origin !== bound)
        return "another origin";
    if (protocol !== "https:" && !(protocol === "http:" && loopback))
        return "unencrypted";
    if (protocol === "http:" && proxied)
        return "proxy";
    if (control)
        return "control character";
    return "";
}
/**
 * Why a credential can't be bound to an origin, or "" when it can: `hasOrigin` says it is bound already, `alone` that the
 * text names an origin and nothing more, `isUrl` that it parses as a URL, `bare` that the URL has no user, password,
 * path, query or fragment, `protocol` its scheme, and `loopback` that its host is this machine's loopback.
 */
export function bindRefusal(hasOrigin, alone, isUrl, bare, protocol, loopback) {
    // A credential is bound only once, and only to an origin alone that it would reach over https or plain http to this machine's loopback
    //@ ensures \result === "" <==> (!hasOrigin && alone && isUrl && bare && (protocol === "https:" || (protocol === "http:" && loopback)))
    // Note: the refusal names the first condition that fails, in this order.
    //@ ensures hasOrigin ==> \result === "bound already"
    //@ ensures !hasOrigin && !alone ==> \result === "not an origin alone"
    //@ ensures !hasOrigin && alone && !isUrl ==> \result === "not a URL"
    //@ ensures !hasOrigin && alone && isUrl && !bare ==> \result === "more than an origin"
    //@ ensures !hasOrigin && alone && isUrl && bare && protocol !== "https:" && !(protocol === "http:" && loopback) ==> \result === "unencrypted"
    if (hasOrigin)
        return "bound already";
    if (!alone)
        return "not an origin alone";
    if (!isUrl)
        return "not a URL";
    if (!bare)
        return "more than an origin";
    if (protocol !== "https:" && !(protocol === "http:" && loopback))
        return "unencrypted";
    return "";
}
// The spot functions: exact answers, each proved from the contracts above alone, and each run by secret-rules.test.ts.
// pdd_spot: a credential found twice, overlapping, is found at both places: "aa" in "aaa".
//@ ensures \result === 4
export function spotOverlappingFound() {
    const reach = occurrenceReach([97, 97, 97], [97, 97]);
    return reach.length === 3 ? reach[0] + reach[1] + reach[2] : -1;
}
// pdd_spot: a credential's unit that only part of it follows is no occurrence: "ab" isn't at the last "a" of "aba".
//@ ensures \result === 0
export function spotPartialNotFound() {
    const reach = occurrenceReach([97, 98, 97], [97, 98]);
    return reach.length === 3 ? reach[2] : -1;
}
// pdd_spot: an occurrence covers the units it reaches and no more: reach 2 at unit 1 of four units covers units 1 and 2.
//@ ensures \result === "0110"
export function spotCoveredReach() {
    const covered = coveredBy([0, 2, 0, 0], [false, false, false, false]);
    if (covered.length !== 4)
        return "";
    return (covered[0] ? "1" : "0") + (covered[1] ? "1" : "0") + (covered[2] ? "1" : "0") + (covered[3] ? "1" : "0");
}
// pdd_spot: two occurrences that touch make one run, written as one mask: "xaby" with "ab" covered and mask "*" is "x*y".
//@ ensures \result === 3
export function spotRunOneMask() {
    const masked = maskedUnits([120, 97, 98, 121], [false, true, true, false], [42]);
    return masked.units.length;
}
// pdd_spot: a unit that isn't covered is kept at its place: the "y" after the mask.
//@ ensures \result === 121
export function spotKeptAfterMask() {
    const masked = maskedUnits([120, 97, 98, 121], [false, true, true, false], [42]);
    return masked.units.length === 3 ? masked.units[2] : -1;
}
// pdd_spot: a carriage return is a control character.
//@ ensures \result === true
export function spotCarriageReturnControl() {
    return hasControlUnit([116, 13, 10]);
}
// pdd_spot: a credential goes to the origin it is bound to over https.
//@ ensures \result === ""
export function spotSentToOwnOrigin() {
    return headerRefusal(true, "https://api.github.com", true, "https://api.github.com", "https:", false, false, false);
}
// pdd_spot: a credential with no origin of its own is never sent.
//@ ensures \result === "no origin"
export function spotNoOriginRefused() {
    return headerRefusal(false, "", true, "https://api.github.com", "https:", false, false, false);
}
// pdd_spot: an origin that only starts like the bound one is another origin.
//@ ensures \result === "another origin"
export function spotLookAlikeRefused() {
    return headerRefusal(true, "https://api.github.com", true, "https://api.github.com.evil.example", "https:", false, false, false);
}
// pdd_spot: plain http to this machine's loopback goes, but not through an HTTP proxy.
//@ ensures \result === "proxy"
export function spotLoopbackProxyRefused() {
    return headerRefusal(true, "http://127.0.0.1:4100", true, "http://127.0.0.1:4100", "http:", true, true, false);
}
// pdd_spot: a credential bound once is never bound again.
//@ ensures \result === "bound already"
export function spotRebindRefused() {
    return bindRefusal(true, true, true, true, "https:", false);
}
// pdd_spot: plain http to another host is never bound.
//@ ensures \result === "unencrypted"
export function spotPlainHttpNotBound() {
    return bindRefusal(false, true, true, true, "http:", false);
}
