#!/usr/bin/env node
// Prints the source files of PAL's Pulse library, one per line, in an order that checks each after the library's own
// modules it depends on. It reads the dependency rules that F*'s `--dep full` writes, the .depend that pulse/Makefile
// includes, so the order is the one make would follow. It stops unless the order holds every .fst and .fsti file in
// the .depend's folder and no other, so no module ships without its .checked file.
//
//   node check-order.mjs <.depend>
import { readdirSync, readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";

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
const sources = readdirSync(dirname(resolve(process.argv[2]))).filter(name => /\.fsti?$/.test(name));
const missing = sources.filter(name => !order.includes(name));
const unknown = order.filter(name => !sources.includes(name));
if (order.length === 0 || missing.length > 0 || unknown.length > 0) {
  throw new Error(`F*'s rules in ${process.argv[2]} don't order exactly the library's ${sources.length} source files: missing ${missing.join(", ") || "none"}; not in the folder ${unknown.join(", ") || "none"}`);
}
process.stdout.write(`${order.join("\n")}\n`);
