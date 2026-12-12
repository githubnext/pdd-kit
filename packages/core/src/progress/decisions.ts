import { join } from "node:path";

import { chatPlacesIn, type ChatPlace } from "./chat-place.ts";
import { readProjectFile } from "./progress-record.ts";

/** One answered question in a plan's decisions.md: its title, its text with the links taken out, and where it was answered. */
export interface Decision { title: string; text: string; place?: ChatPlace }

const linkPattern = /\s*\[[^\]]*\]\(pdd-chat:[^)\s]+\)/g;
const titlePattern = /^\*\*(.+?)\*\*\s*/;

/** The top-level list items of `markdown`, each with its continuation lines joined into one paragraph. */
function listItems(markdown: string): string[] {
  const items: string[] = [];
  let current: string[] | undefined;
  for (const line of markdown.split(/\r?\n/)) {
    if (/^[-*] /.test(line)) {
      if (current !== undefined) items.push(current.join(" "));
      current = [line.slice(2).trim()];
    } else if (current !== undefined && /^\s+\S/.test(line)) current.push(line.trim());
    else if (current !== undefined) {
      items.push(current.join(" "));
      current = undefined;
    }
  }
  if (current !== undefined) items.push(current.join(" "));
  return items;
}

/**
 * The answered questions of a decisions.md, in order: each list item that gives an **Answer:** or links to the chat.
 * The title is the item's leading bold words, without their last full stop.
 */
export function decisionsIn(markdown: string): Decision[] {
  return listItems(markdown).flatMap(item => {
    const places = chatPlacesIn(item);
    if (places.length === 0 && !item.includes("**Answer:**")) return [];
    const plain = item.replace(linkPattern, "").trim();
    const title = titlePattern.exec(plain)?.[1]?.replace(/\.$/, "") ?? plain.slice(0, 60);
    return [{ title, text: plain.replace(titlePattern, ""), ...places.length === 0 ? {} : { place: places.at(-1)! } }];
  });
}

/** The answered questions of plan `slug` in the project at `root`; none when it has no decisions.md. */
export async function planDecisions(root: string, slug: string): Promise<Decision[]> {
  const text = await readProjectFile(root, join(root, ".pdd-kit", "plans", slug, "decisions.md")).catch(() => undefined);
  return text === undefined ? [] : decisionsIn(text);
}
