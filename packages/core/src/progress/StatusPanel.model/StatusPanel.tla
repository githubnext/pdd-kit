----------------------------- MODULE StatusPanel -----------------------------
(***************************************************************************
 progressPanel in packages/core/src/progress/view.ts:533-766. One mounted
 Atomic or Pi overlay, opened by /pdd-status on the checklist or by
 /pdd-graph on the graph. Inputs are decoded keys, completed loads and async
 continuations. A load reads the record and the open folds before its last
 await and shows them when it completes. No claim about disk freshness,
 the watcher, parsing, text layout, scroll offset, what either view draws or
 the contents of a chat.

 review is the milestone a plan moved back from. jump1 to jump5 are its
 moves back to the contracts, in history order. jump5 has a place and the
 others have none. In a list with jump5, contracts is the contracts step,
 with the key of plan: it holds jump5's entry, so it links to jump5's place.
 With four moves, the contracts step is plan, without a place. In Two, ready
 is a second milestone a plan moved back from, to write, and back1 to back5
 are its moves back. The panel shows a milestone's three most recent moves.
 Its fold row, fold or fold2, stands for the older ones, which a load shows
 when expanded holds that fold. A load reads expanded before its last await.
 A load event is a load that reads after the latest Enter on a fold, as the
 load that Enter starts does. A stale event is a load that read earlier and
 completes later, so it shows the open folds it read. A stale load of a list
 without a fold shows what a load event shows. Only the lists with one fold
 have stale loads, so only whether fold was open matters to them, and opened
 holds fold once Enter has opened it. Any number of loads can be in flight,
 so a stale load can show fold open or folded once fold has been open. Tab, while
 a plan is shown, only starts a load of another plan, which the record loads
 already include, and it does nothing while a quick check is shown. So Tab
 has no event of its own. Records is a constant: MCStatusPanel reads every
 record but Two, and MCStatusPanelFolds reads Two with a few others.

 Each string names a whole serialized Openable. first and second are two
 recordings of quick, with different notes and places. old and plan are
 steps without a place. answer is a linked decision. Each list has unique
 row keys. answer2 is a second answered question, without a place. A load
 that was in flight can finish after disposal. Requests are numbered by
 creation order. A ticket represents the
 identity of a fresh loading Preview. At most MaxReads cache misses with a
 place. Hits and unlinked opens have no such bound. A reader returns found,
 unreachable, or rejects. Imports and host callbacks succeed without
 re-entering the panel. The host sends no keys after dispose. Render observes
 the current state, not the count or timing of render requests.
***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets                                      \* synth: standard modules
CONSTANT MaxReads                                                          \* synth: bound on fresh loading previews
CONSTANT Records                                                           \* synth: what a load reads, named by its rows with every fold closed
VARIABLE s                                                                 \* synth: one panel and its pending continuations

Folded4 == <<"plan", "review", "fold", "jump2", "jump3", "jump4">>          \* synth: four moves back, the oldest folded
Open4 == <<"plan", "review", "fold", "jump1", "jump2", "jump3", "jump4">>   \* synth: the same, opened
Folded5 == <<"contracts", "review", "fold", "jump3", "jump4", "jump5">>          \* synth: a fifth move back folds jump2 too
Open5 == <<"contracts", "review", "fold", "jump1", "jump2", "jump3", "jump4", "jump5">>  \* synth: the same, opened
Two == <<"plan", "review", "fold", "jump2", "jump3", "jump4",              \* synth: two milestones with folded moves back
         "write", "ready", "fold2", "back3", "back4", "back5">>            \* synth: the second folds back1 and back2
Small == {<<>>, <<"first">>, <<"second">>, <<"answer">>, <<"plan">>,       \* synth: records with no move back, including empty and decision-only
          <<"old", "plan">>, <<"plan", "answer">>, <<"old", "plan", "answer">>,  \* synth: a step can be added before an existing selection
          <<"answer", "answer2">>}                                         \* synth: two answers and no step
OneFold == {Folded4, Folded5}                                              \* synth: four and five moves back
AllRecords == Small \cup OneFold \cup {Two}                                \* synth: every record the stories and the replay read
Hidden(r, f) == IF f = "fold2" THEN <<"back1", "back2">>                   \* synth: the moves back each fold of a record folds
                ELSE IF r = Folded5 THEN <<"jump1", "jump2">> ELSE <<"jump1">>  \* synth: the moves back each fold of a record folds
RECURSIVE Expand(_, _, _)                                                  \* synth: each open fold followed by the moves it folds
Expand(r, x, i) == IF i > Len(r) THEN <<>>                                 \* synth: each open fold followed by the moves it folds
                   ELSE <<r[i]>> \o (IF r[i] \in x THEN Hidden(r, r[i]) ELSE <<>>) \o Expand(r, x, i + 1)  \* synth: each open fold followed by the moves it folds
Rows(r, x) == Expand(r, x, 1)                                              \* src: const shown = await progressViewAt(at, undefined, {}, { ...chosenPlan === undefined ? {} : { plan: chosenPlan }, expanded }).catch(() => undefined);
Linked == {"first", "second", "answer", "contracts", "jump5"}              \* synth: rows that carry a place
Answers == {"answer", "answer2"}                                           \* synth: the answered questions, the second without a place
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5",             \* src: const isMove = (key: string) => key.startsWith("jump:") || key.startsWith("fold:");
          "fold2", "back1", "back2", "back3", "back4", "back5"}            \* src: const isMove = (key: string) => key.startsWith("jump:") || key.startsWith("fold:");
Folds == {"fold", "fold2"}                                                 \* src: if (target.kind === "step" && target.key.startsWith("fold:")) {
Lists == {Rows(r, x) : r \in Records, x \in SUBSET Folds}                 \* synth: every list a load can show
Views == {"checklist", "graph"}                                            \* src: export type PanelView = "checklist" | "graph";
Key(t) == IF t \in {"first", "second"} THEN "quick"                       \* src: const keys = openables().map(entry => entry.key);
          ELSE IF t = "contracts" THEN "plan" ELSE t                       \* synth: the contracts step that holds a linked move back
Keys(ls) == {Key(ls[i]) : i \in DOMAIN ls}                                \* src: const keys = openables().map(entry => entry.key);
Index(ls, k) == CHOOSE i \in DOMAIN ls : Key(ls[i]) = k                   \* src: const at = selected === undefined ? -1 : keys.indexOf(selected);
Target(p) == p.rows[Index(p.rows, p.selected)]                              \* src: const target = openables().find(entry => entry.key === selected);
Card(t, status, id) == [card |-> t, chat |-> status, ticket |-> id]         \* synth: card and place, chat state, object identity while loading
Empty == Card("", "none", 0)                                               \* synth: no preview
Initial == [rows |-> <<>>, selected |-> "", closed |-> FALSE,              \* src: let content: PanelContent = { groups: [] };
            target |-> "", visible |-> Empty, pasted |-> "",                \* src: let open: { target: Openable; preview: Preview; scroll: number; file: number; files: StepFiles | undefined; request?: AbortController } | undefined;
            cache |-> [t \in Linked |-> Empty], jobs |-> <<>>,           \* src: const previews = new Map<string, Preview>();
            view |-> "checklist", expanded |-> {},                         \* src: const expanded = new Set<string>();
            opened |-> {}]                                                 \* synth: fold, once Enter has opened it
Init == s \in {[Initial EXCEPT !.view = v] : v \in Views}                  \* src: let view: PanelView = host.view ?? "checklist";

Load(p, ls) ==                                                             \* src: const load = async () => {
    LET steps == SelectSeq(ls, LAMBDA t : t \notin Answers \cup Moves)      \* synth: answers are decisions, and moves back are not steps
        pick == IF p.selected \in Keys(ls) THEN p.selected                 \* src: if (selected === undefined || !keys.includes(selected)) selected = keys.findLast((key, index) => openables()[index]!.kind === "step" && !isMove(key)) ?? keys[0];
                ELSE IF steps # <<>> THEN Key(steps[Len(steps)])           \* synth: the last step
                ELSE IF ls = <<>> THEN "" ELSE Key(ls[1])                  \* synth: otherwise the first row, or undefined
    IN IF p.closed THEN p ELSE [p EXCEPT !.rows = ls, !.selected = pick]  \* src: if (closed) return;

Move(p, delta) ==                                                          \* src: const move = (by: number) => {
    IF p.target # "" \/ p.rows = <<>> THEN p                               \* synth: preview scroll is invisible in this projection
    ELSE LET i == Index(p.rows, p.selected) + delta                         \* src: const at = selected === undefined ? -1 : keys.indexOf(selected);
             j == IF i < 1 THEN 1 ELSE IF i > Len(p.rows) THEN Len(p.rows) ELSE i  \* synth: one-based clamping
         IN [p EXCEPT !.selected = Key(p.rows[j])]                         \* src: selected = keys[Math.max(0, Math.min(keys.length - 1, at + by))];

Miss(p, t) == IF t \in Linked THEN p.cache[t].chat \in {"none", "loading"} ELSE FALSE  \* src: const initial = cached === undefined || cached.chat.state === "loading" ? previewOf(target) : cached;
Show(p, t) ==                                                              \* src: const show = async (target: Openable) => {
    LET fresh == Miss(p, t)                                                \* src: const cached = previews.get(key);
        initial == IF fresh THEN Card(t, "loading", Len(p.jobs) + 1)      \* synth: allocate a new identity even on a repeated opening
                   ELSE IF t \in Linked THEN p.cache[t] ELSE Card(t, "unreachable", 0)  \* synth: previewOf on a step with no place
        job == [target |-> t, stage |-> "import"]                          \* src: const { findChatPlace, readerContext, withHostReaders } = await import("./chat-find.ts");
    IN [p EXCEPT !.target = t, !.visible = initial,                         \* src: open = { target, preview: initial, scroll: 0, file: 0, files: undefined };
                 !.cache = IF fresh THEN [@ EXCEPT ![t] = initial] ELSE @,  \* src: if (initial.chat.state === "loading") previews.set(key, initial);
                 !.jobs = IF fresh THEN Append(@, job) ELSE @]            \* synth: asynchronous show calls can overlap

Toggle(p) == LET x == IF p.selected \in p.expanded THEN p.expanded \ {p.selected} ELSE p.expanded \cup {p.selected}  \* src: if (expanded.has(target.key)) expanded.delete(target.key);
             IN [p EXCEPT !.expanded = x, !.opened = @ \cup (x \cap {"fold"})]  \* synth: a load in flight may have read fold open

Resume(p, i, outcome) ==                                                   \* synth: one continuation for job i
    LET job == p.jobs[i]                                                   \* synth: the closure retains its own target and initial Preview
        t == job.target                                                    \* src: const key = JSON.stringify(target);
        stage == CASE job.stage = "import" ->                              \* synth: return from dynamic import
                           IF p.closed \/ p.visible.ticket # i THEN "done" ELSE "root"  \* src: if (closed || open?.preview !== initial) return;
                   [] job.stage = "root" -> "read"                         \* src: const result = await findChatPlace(initial.place, readerContext(await root, aborter.signal), readers).catch(() => undefined);
                   [] OTHER -> "done"                                     \* synth: the read finished
        q == [p EXCEPT !.jobs[i].stage = stage]                            \* synth: advance the continuation
        preview == Card(t, outcome, 0)                                     \* src: const preview = previewFound(initial, result, readers);
    IN IF job.stage # "read" \/ p.closed \/ outcome = "error" \/ p.cache[t].ticket # i THEN q  \* src: if (closed || result === undefined || previews.get(key) !== initial) return;
       ELSE [q EXCEPT !.cache[t] = preview,                                \* src: previews.set(key, preview);
                      !.visible = IF @.ticket # i THEN @ ELSE preview]     \* src: if (open?.preview !== initial) return;

Input(p, k) ==                                                             \* src: handleInput(data) {
    CASE k = "dispose" -> [p EXCEPT !.closed = TRUE]                       \* src: closed = true;
      [] k = "esc" -> IF p.target = "" THEN [p EXCEPT !.closed = TRUE]     \* src: if (host.isClose(data)) {
                      ELSE [p EXCEPT !.target = "", !.visible = Empty]     \* src: open = undefined;
      [] k = "up" -> Move(p, -1)                                         \* src: move(key === "down" ? 1 : -1);
      [] k = "down" -> Move(p, 1)                                        \* src: move(key === "down" ? 1 : -1);
      [] k = "g" -> IF p.target # "" THEN p                               \* src: return false;
                    ELSE [p EXCEPT !.view = IF @ = "checklist" THEN "graph" ELSE "checklist"]  \* src: view = view === "checklist" ? "graph" : "checklist";
      [] k = "enter" /\ p.target = "" /\ p.selected # "" ->               \* src: const target = openables().find(entry => entry.key === selected);
             IF Target(p) \in Folds THEN Toggle(p)                          \* src: if (target.kind === "step" && target.key.startsWith("fold:")) {
             ELSE Show(p, Target(p))                                       \* src: void show(target);
      [] k = "p" /\ p.visible.card \in Linked ->                            \* src: if (key === "paste" && host.putInPrompt !== undefined && open.preview.place !== undefined) {
             [p EXCEPT !.pasted = p.visible.card, !.closed = TRUE]         \* src: host.putInPrompt(chatLink(open.preview.place));
      [] OTHER -> p                                                       \* src: return false;

CanEnter(p) == IF p.target # "" \/ p.selected = "" THEN TRUE              \* synth: no extra read on ignored Enter
               ELSE Len(p.jobs) < MaxReads \/ ~Miss(p, Target(p))         \* synth: stop admitting new misses at the bound
Outcomes(j) == CASE j.stage = "read" -> {"found", "unreachable", "error"}  \* synth: success, reason, or rejected search
                 [] j.stage = "done" -> {}                                \* synth: each promise settles at most once
                 [] OTHER -> {j.stage}                                    \* synth: import and root each have one continuation
Events(p) ==                                                               \* synth: each event has a kind and argument
    {<<"load", r>> : r \in Records}                                       \* src: if (!closed) unwatch = watchProgress(at, () => void load());
    \cup {<<"stale", r, x>> : r \in Records \cap OneFold, x \in SUBSET p.opened \ {p.expanded \cap {"fold"}}}  \* src: const decisions = shown?.plan === undefined ? [] : await planDecisions(at, shown.plan).catch(() => []);
    \cup (IF p.closed THEN {}                                             \* synth: a load in flight can finish after disposal, and no key arrives
          ELSE {<<k, 0>> : k \in {"up", "down", "esc", "p", "g", "dispose"}}  \* synth: host keys and external disposal
               \cup (IF CanEnter(p) THEN {<<"enter", 0>>} ELSE {}))        \* synth: input within the read bound
    \cup UNION {{<<a, i>> : a \in Outcomes(p.jobs[i])} : i \in DOMAIN p.jobs}  \* synth: callbacks may finish after disposal
Step(p, e) == CASE e[1] = "load" -> Load(p, Rows(e[2], p.expanded))      \* synth: a load that read after the latest Enter on a fold
                [] e[1] = "stale" -> Load(p, Rows(e[2], e[3]))            \* synth: a load that read earlier
                [] e[1] \in {"root", "import", "found", "unreachable", "error"} -> Resume(p, e[2], e[1])  \* synth: asynchronous show continuation
                [] OTHER -> Input(p, e[1])                                \* synth: key or dispose
Next == \E e \in Events(s) : s' = Step(s, e)                              \* synth: no fairness or ordering assumption between requests
Spec == Init /\ [][Next]_s                                                 \* synth: allow stuttering
=============================================================================
