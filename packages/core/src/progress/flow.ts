import type { GraphContent, GraphRows } from "./graph-view.ts";
import { flowChart, type FlowBox, type FlowJump, type Part } from "./flow-chart.ts";
import { clockOf, type ProgressGroup, type RenderStyle, type Span, type Tone } from "./render.ts";

/**
 * The flow chart of /pdd-graph: the plan's milestones as boxes on one vertical spine, read top to bottom. A step is a
 * box, `[ ✓ intent ]`, and a step that decides something is a question, `< ● reviewers? >`, whose answers are labelled
 * exits. Every jump back into the same box shares one return line on the left. Security has its repair loop on the
 * right and its two stops as dead ends. Below 57 columns there is no room for the return lines, and each jump is a
 * branch under its box that names where it went.
 *
 * flow-chart.ts draws it, proven with LemmaScript. This file only converts: it reads the groups into that file's plain
 * values, and turns its rows of parts into spans, a run of spaces before each part that stands past the end of the one
 * before, with neighbouring spans of one tone joined.
 */

/** The selectable items' keys, in the order the groups list them. */
function keysOf(groups: readonly ProgressGroup[]): string[] {
  return groups.flatMap(group => group.items.flatMap(item => item.key === undefined ? [] : [item.key]));
}

/** The groups' boxes in milestone order, and their jumps back in the order the groups list them. */
function valuesOf(groups: readonly ProgressGroup[], keys: readonly string[]): { boxes: FlowBox[]; jumps: FlowJump[] } {
  const boxes: FlowBox[] = [];
  const jumps: FlowJump[] = [];
  const itemOf = (key: string | undefined) => key === undefined ? -1 : keys.indexOf(key);
  for (const group of groups) {
    let first = true;
    for (const item of group.items) {
      if (item.milestone !== undefined) {
        boxes.push({
          milestone: item.milestone, status: item.status, item: itemOf(item.key), tries: item.tries ?? "", redone: item.redone ?? 0,
          repairs: item.repairs ?? 0, stop: item.stop ?? "", stage: first ? group.label : "", stageStatus: group.status, folded: 0, foldItem: -1,
        });
        first = false;
      } else if (item.folded !== undefined && boxes.length > 0) {
        boxes[boxes.length - 1] = { ...boxes[boxes.length - 1]!, folded: item.folded, foldItem: itemOf(item.key) };
      } else if (item.jump !== undefined && boxes.length > 0) {
        jumps.push({ box: boxes.length - 1, from: item.jump.from, to: item.jump.to, clock: clockOf(item.jump.at), item: itemOf(item.key) });
      }
    }
  }
  return { boxes, jumps };
}

/** A row of parts as spans: a run of spaces before each part past the end of the one before, neighbours of one tone joined, none empty. */
function spansOf(row: readonly Part[]): Span[] {
  const spans: Span[] = [];
  let at = 0;
  for (const part of row) {
    if (part.col > at) spans.push({ text: " ".repeat(part.col - at) });
    spans.push(part.tone === "" ? { text: part.text } : { text: part.text, tone: part.tone as Tone });
    at = part.col + part.text.length;
  }
  const out: Span[] = [];
  for (const span of spans) {
    if (span.text === "") continue;
    const last = out.at(-1);
    if (last !== undefined && last.tone === span.tone) out[out.length - 1] = { ...last, text: last.text + span.text };
    else out.push({ ...span });
  }
  return out;
}

/**
 * The flow chart's rows for a plan's groups, each within `width` columns: with a return line on the left for each box
 * jumped back to when the width has room, else with each jump as a named branch under its box. Every choice between
 * layouts weighs the rows in both styles, so ASCII changes only the symbols.
 */
export const flowRows: GraphRows = (content: GraphContent, width: number, style: RenderStyle): Span[][] => {
  // A width that isn't a whole number of columns, or is below one, draws nothing.
  if (!Number.isSafeInteger(width) || width < 1) return [];
  const keys = keysOf(content.groups);
  const { boxes, jumps } = valuesOf(content.groups, keys);
  if (boxes.length === 0) return [];
  const chart = flowChart(boxes, jumps, width, content.selected === undefined ? -1 : keys.indexOf(content.selected));
  return (style.ascii === true ? chart.ascii : chart.unicode).map(spansOf);
};
