import { test } from "node:test";
import assert from "node:assert/strict";

import { isSpace, passes, tableEnd, tableStart, trimmed } from "../src/backends/verus/scaffold-rules.ts";

// The scaffold rules' proof reads a string as Lean's, a list of Unicode characters, which holds every well-formed string
// and no lone surrogate, and it counts characters where Node counts UTF-16 code units. These check the rules in Node
// against what scaffold read a manifest's lines with before, the regular expressions below and String.prototype.trim, on
// lines the proof can't hold (lone and reversed surrogates) as well as astral characters, every white space character,
// and a CR, LS or PS at a line's end, as a CRLF file has. The rules split a manifest only at \n: a CR, LS or PS inside a
// line, which TOML doesn't allow, is a character of the line to them, where the multiline regular expressions began a
// new line there.
const before = {
    vstd: /^\s*vstd\s*[=.]/m,
    verifyTrue: /^\s*verify\s*=\s*true\s*$/m,
    verifySet: /^\s*verify\s*=/m,
    workspaceTrue: /^\s*workspace\s*=\s*true/m,
    unexpectedCfgs: /^\s*unexpected_cfgs\s*=/m,
    package: /^\s*\[package\]\s*$/m,
    opensTable: /^\s*\[/,
};

const spaces = [..." \t\u000b\u000c\r\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeff"];
const pieces = ["vstd", "vstdx", "verify", "workspace", "unexpected_cfgs", "pdd_refute", "true", "false", "=", ".", "[", "]", "[package]", "#", "x", "\"0.1\"", "😀", "\uD83D", "\uDE00", "é", "e\u0301", ...spaces, ...spaces];
const ends = ["", "", "", "\r", "\u2028", "\u2029", " \r"];

/** A seeded generator, so a failure names a line that can be run again. */
function random(seed: number) {
    let state = seed >>> 0;
    return (n: number) => {
        state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
        return state % n;
    };
}

function lines(): string[] {
    const next = random(30062);
    const made = [
        "", " ", "vstd = \"0.1\"", "  vstd.workspace = true", "vstd", "verify = true", "verify=true\t", "verify = true # on", "verify = false",
        "workspace = true", "workspace=truex", "unexpected_cfgs = { level = \"warn\" }", "[package]", " [package] \u00a0", "[packages]", "\ufeff[package]",
        "  [lints]", "\uD800vstd = 1", "vstd\uDC00= 1", "verify = true\r", "verify = true\u2028", "😀vstd = 1",
    ];
    for (let i = 0; i < 6000; i++) {
        let line = "";
        for (let n = next(9); n > 0; n--) line += pieces[next(pieces.length)];
        // A CR, LS or PS only at the end, where TOML's CRLF puts one.
        made.push(line.replace(/[\r\u2028\u2029]/g, " ") + ends[next(ends.length)]);
    }
    return made;
}

test("isSpace is JavaScript's \\s on every UTF-16 code unit", () => {
    for (let unit = 0; unit < 0x10000; unit++) {
        const c = String.fromCharCode(unit);
        assert.equal(isSpace(c), /\s/.test(c), `U+${unit.toString(16)}`);
    }
});

test("trimmed is String.prototype.trim, and each line test is the regular expression scaffold read the line with before", () => {
    for (const line of lines()) {
        const shown = JSON.stringify(line);
        assert.equal(trimmed(line), line.trim(), shown);
        assert.equal(passes(line, "sets", "vstd", "=."), before.vstd.test(line), `vstd ${shown}`);
        assert.equal(passes(line, "trueLine", "verify", ""), before.verifyTrue.test(line), `verify = true ${shown}`);
        assert.equal(passes(line, "sets", "verify", "="), before.verifySet.test(line), `verify = ${shown}`);
        assert.equal(passes(line, "true", "workspace", ""), before.workspaceTrue.test(line), `workspace ${shown}`);
        assert.equal(passes(line, "sets", "unexpected_cfgs", "="), before.unexpectedCfgs.test(line), `unexpected_cfgs ${shown}`);
        assert.equal(passes(line, "holds", "pdd_refute", ""), line.includes("pdd_refute"), `pdd_refute ${shown}`);
        assert.equal(tableStart([line], "package") === 0, before.package.test(line), `[package] ${shown}`);
        assert.equal(tableEnd(["[t]", line], 0) === 1, before.opensTable.test(line), `opens a table ${shown}`);
    }
});
