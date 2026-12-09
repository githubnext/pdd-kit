#!/usr/bin/env node
// Prints the source files of PAL's Pulse library, one per line, in an order that checks each after the library's own
// modules it depends on. It reads the dependency rules that F*'s `--dep full` writes, the .depend that pulse/Makefile
// includes, so the order is the one make would follow.
//
//   node check-order.mjs <.depend>
import { readFileSync } from "node:fs";

const rules = readFileSync(process.argv[2], "utf8").replace(/\\\r?\n/g, " ").split(/\r?\n/);
const checked = /^_cache[\\/](\S+)\.checked:(.*)$/;
const dependsOn = new Map();
for (const rule of rules) {
  const match = checked.exec(rule);
  if (match) dependsOn.set(match[1], [...match[2].matchAll(/(?:^|\s)_cache[\\/](\S+)\.checked(?=\s|$)/g)].map(found => found[1]));
}
const order = [];
const state = new Map();
const visit = name => {
  if (state.get(name) === "done") return;
  if (state.get(name) === "visiting") throw new Error(`the library's modules depend on each other in a cycle through ${name}`);
  state.set(name, "visiting");
  for (const dependency of dependsOn.get(name) ?? []) visit(dependency);
  state.set(name, "done");
  order.push(name);
};
for (const name of [...dependsOn.keys()].sort()) visit(name);
if (order.length === 0) throw new Error(`${process.argv[2]} names none of the library's modules`);
process.stdout.write(`${order.join("\n")}\n`);
