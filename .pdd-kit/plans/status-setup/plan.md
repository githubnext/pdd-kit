# Status line setup and removal Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit maintainers | `setup`, `uninstall`, `statusLine`, `TLA+` |

# Summary

- **What it does:** Setup offers a status line for one agent, and renews its own line for another PDD Kit command. Uninstall uses the latest restore record, which keeps the person's earlier setting across a renewal. TLC checked a model with two profiles, at most two offers and one restore. This draft does not prove the TypeScript.
- **Entrypoints:**
  - `pdd-kit setup` → `offerStatusLine`: Offers one agent a status line, renews setup's own line for another PDD Kit command, and records each edit for uninstall.
  - `pdd-kit uninstall` → `restoreStatusLine`: Checks the listed record and settings path before restoring the previous setting or keeping a later edit.

# Entrypoints

## 1. `pdd-kit setup` → [`offerStatusLine`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/packages/setup/src/status-line.ts#L164-L274)

- **Description:** Offers one agent a status line, renews setup's own line for another PDD Kit command, and records each edit for uninstall.

### Formal Model

<details>
<summary>Formal model</summary>

[`StatusLineSpec.tla:4-50`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLineSpec.tla#L4-L50)

```tla
\* An offer for another pdd-kit command finds the line setup itself wrote, in the file its live record names.
Renewing ==
    /\ req.mode \notin {"restore", "no"}
    /\ entry.rec.kind = "live" /\ entry.rec.file = req.file
    /\ entry[req.file].line = entry.rec.wrote /\ entry.rec.wrote # req.cmd

\* Setup skips the prompt for a saved command or another profile's record and keeps any command that appears during the prompt.
KeepsOwner ==
    req.mode # "restore" =>
    /\ (initial.saved # "missing" \/ (initial.rec.kind = "live" /\ initial.rec.file # req.file))
       => ~asked /\ IF Renewing THEN disk.saved = initial.saved ELSE disk = initial
    /\ entry.saved # "missing" => IF Renewing THEN disk.saved = entry.saved ELSE disk = entry

\* Setup needs a real yes to install. It records the previous setting before writing and keeps a live record on refusal.
Consent ==
    req.mode # "restore" /\ ~Renewing =>
    LET line == entry[req.file].line
        yes == ~req.dry /\ (req.mode = "yes" \/ (asked /\ req.mode = "askYes"))
        prior == IF line = "missing" THEN "empty" ELSE line
        offered == initial[req.file].line
        eligible == line \notin {"bad", req.cmd} /\ entry.saved = "missing" /\
                    (entry.rec.kind # "live" \/ entry.rec.file = req.file) /\
                    prior = (IF offered = "missing" THEN "empty" ELSE offered)
        personal == line = "mine"
    IN /\ req.dry => ~asked /\ disk = entry
       /\ ~yes => /\ disk.A = entry.A /\ disk.B = entry.B /\ disk.saved = entry.saved
                   /\ (disk.rec # entry.rec => asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ disk.rec.kind = "declined")
       /\ phase = "write" => disk.A = entry.A /\ disk.B = entry.B
       /\ phase = "write" \/ (phase = "offered" /\ result = "added") =>
            /\ yes /\ eligible /\ disk.rec.kind = "live" /\ disk.rec.file = req.file
            /\ disk.rec.created = (line = "missing") /\ disk.rec.before = prior
            /\ disk.rec.wrote = req.cmd /\ disk.rec.original = personal
            /\ disk.saved = IF personal THEN "mine" ELSE "missing"
       /\ phase = "offered" =>
            /\ (result = "added" <=> yes /\ eligible)
            /\ IF result = "added" THEN disk[req.file].line = req.cmd
               ELSE IF asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ entry.saved = "missing"
                    THEN disk.rec.kind = "declined" ELSE disk = entry

\* Setup renews its own line for another command without asking and keeps the person's earlier setting. A changed saved command or a dry run changes nothing.
Renew ==
    Renewing /\ phase = "offered" =>
    /\ ~asked /\ disk.B = entry.B /\ disk.saved = entry.saved
    /\ IF ~req.dry /\ (~entry.rec.original \/ entry.saved = "mine")
       THEN /\ result = "renewed" /\ disk[req.file] = [entry[req.file] EXCEPT !.line = req.cmd]
            /\ disk.rec = [entry.rec EXCEPT !.wrote = req.cmd]
       ELSE disk = entry
```

</details>

### Invariants

<details>
<summary>Setup skips the prompt for a saved command or another profile's record and keeps any command that appears during the prompt.</summary>

![Setup keeps profile A's command when it sees profile B](plan.assets/profiles.svg)

**Caption:** Blue shows the second offer. Profile B stays empty and profile A keeps `echo sky`.

**Formal model**

[`StatusLineSpec.tla:4-50`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLineSpec.tla#L4-L50)

```tla
\* An offer for another pdd-kit command finds the line setup itself wrote, in the file its live record names.
Renewing ==
    /\ req.mode \notin {"restore", "no"}
    /\ entry.rec.kind = "live" /\ entry.rec.file = req.file
    /\ entry[req.file].line = entry.rec.wrote /\ entry.rec.wrote # req.cmd

\* Setup skips the prompt for a saved command or another profile's record and keeps any command that appears during the prompt.
KeepsOwner ==
    req.mode # "restore" =>
    /\ (initial.saved # "missing" \/ (initial.rec.kind = "live" /\ initial.rec.file # req.file))
       => ~asked /\ IF Renewing THEN disk.saved = initial.saved ELSE disk = initial
    /\ entry.saved # "missing" => IF Renewing THEN disk.saved = entry.saved ELSE disk = entry

Consent ==
    req.mode # "restore" /\ ~Renewing =>
    LET line == entry[req.file].line
        yes == ~req.dry /\ (req.mode = "yes" \/ (asked /\ req.mode = "askYes"))
        prior == IF line = "missing" THEN "empty" ELSE line
        offered == initial[req.file].line
        eligible == line \notin {"bad", req.cmd} /\ entry.saved = "missing" /\
                    (entry.rec.kind # "live" \/ entry.rec.file = req.file) /\
                    prior = (IF offered = "missing" THEN "empty" ELSE offered)
        personal == line = "mine"
    IN /\ req.dry => ~asked /\ disk = entry
       /\ ~yes => /\ disk.A = entry.A /\ disk.B = entry.B /\ disk.saved = entry.saved
                   /\ (disk.rec # entry.rec => asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ disk.rec.kind = "declined")
       /\ phase = "write" => disk.A = entry.A /\ disk.B = entry.B
       /\ phase = "write" \/ (phase = "offered" /\ result = "added") =>
            /\ yes /\ eligible /\ disk.rec.kind = "live" /\ disk.rec.file = req.file
            /\ disk.rec.created = (line = "missing") /\ disk.rec.before = prior
            /\ disk.rec.wrote = req.cmd /\ disk.rec.original = personal
            /\ disk.saved = IF personal THEN "mine" ELSE "missing"
       /\ phase = "offered" =>
            /\ (result = "added" <=> yes /\ eligible)
            /\ IF result = "added" THEN disk[req.file].line = req.cmd
               ELSE IF asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ entry.saved = "missing"
                    THEN disk.rec.kind = "declined" ELSE disk = entry

Renew ==
    Renewing /\ phase = "offered" =>
    /\ ~asked /\ disk.B = entry.B /\ disk.saved = entry.saved
    /\ IF ~req.dry /\ (~entry.rec.original \/ entry.saved = "mine")
       THEN /\ result = "renewed" /\ disk[req.file] = [entry[req.file] EXCEPT !.line = req.cmd]
            /\ disk.rec = [entry.rec EXCEPT !.wrote = req.cmd]
       ELSE disk = entry
```

**Tests**

<details>
<summary>Scenario: profile B cannot replace A's record by declining</summary>

```gherkin
@test @checked @SpotOtherProfile
Scenario: profile B cannot replace A's record by declining
  Given A has the saved command echo sky and B has no settings
  When setup offers B a line with a no ready to answer
  Then setup reports the other profile without asking
  And B stays empty and A keeps its record and command
```

</details>

<details>
<summary>Scenario: asking B or changing anything would be wrong</summary>

```gherkin
@test @refuted @RefutedOtherProfile
Scenario: asking B or changing anything would be wrong
  Given A has a saved command and B has no settings
  When a claim says setup asks B or changes the files or record
  Then TLC finds a second offer with neither effect
```

</details>

<details>
<summary>Scenario: a record alone protects A</summary>

```gherkin
@test @checked @RejectsProfileWrite
Scenario: a record alone protects A
  Given setup manages A and has no saved command
  When an example adds kit1 to B after an explicit yes
  Then the rule rejects that write
```

</details>

<details>
<summary>Scenario: a saved command blocks a retry after manual clearing</summary>

```gherkin
@test @checked @SpotSavedCommand
Scenario: a saved command blocks a retry after manual clearing
  Given A now holds empty settings but echo sky remains saved
  When setup retries with yes
  Then it reports the saved command and leaves everything unchanged
```

</details>

<details>
<summary>Scenario: an explicit yes cannot reuse the stale command</summary>

```gherkin
@test @refuted @RefutedSavedCommand
Scenario: an explicit yes cannot reuse the stale command
  Given A has empty settings and echo sky remains saved
  When a claim says another yes installs the line
  Then TLC finds a retry that reports the saved command instead
```

</details>

<details>
<summary>Scenario: a saved command appears during the prompt</summary>

```gherkin
@integration @passed
Scenario: a saved command appears during the prompt
  Given Claude has either a personal command or no status line
  When another writer saves echo other during the question and the person says yes
  Then setup reports the saved command and neither replaces it nor installs a line that would run it
```

</details>

<details>
<summary>Scenario: another profile acquires the restore record during the prompt</summary>

```gherkin
@integration @passed
Scenario: another profile acquires the restore record during the prompt
  Given setup is waiting for an answer in profile A
  When another setup installs the line in B before A answers yes or no
  Then A remains empty and B keeps its record through the first setup's final save
  And uninstall removes the settings file setup made for B
```

</details>

<details>
<summary>Scenario: two actual Claude profiles share one restore record</summary>

```gherkin
@integration @passed
Scenario: two actual Claude profiles share one restore record
  Given Claude profile A had echo old-line
  When setup runs with yes and then interactively in empty profile B
  Then it asks nothing in B and leaves B empty
  And uninstall restores A byte for byte
```

</details>

<details>
<summary>Scenario: clearing the setting does not reinstall the saved command</summary>

```gherkin
@integration @passed
Scenario: clearing the setting does not reinstall the saved command
  Given the person removes statusLine after setup saved echo old-line
  When setup retries with yes and uninstall follows
  Then the settings remain empty and uninstall removes the saved command
```

</details>

</details>

<details>
<summary>Setup needs a real yes to install. It records the previous setting before writing and keeps a live record on refusal.</summary>

```mermaid
flowchart LR
  ask["A has no settings file"] --> answer{"Yes outside a dry run?"}
  answer -- no --> keep["No settings write"]
  answer -- yes --> same{"Same profile, record and setting, and no saved command?"}
  same -- no --> keep
  same -- yes --> record["Record the current settings state"] --> write["Write kit1"]
```

**Caption:** A yes applies to the offered setting. If only unrelated settings appeared, setup preserves them and records that it did not create the file.

**Formal model**

[`StatusLineSpec.tla:4-50`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLineSpec.tla#L4-L50)

```tla
\* An offer for another pdd-kit command finds the line setup itself wrote, in the file its live record names.
Renewing ==
    /\ req.mode \notin {"restore", "no"}
    /\ entry.rec.kind = "live" /\ entry.rec.file = req.file
    /\ entry[req.file].line = entry.rec.wrote /\ entry.rec.wrote # req.cmd

KeepsOwner ==
    req.mode # "restore" =>
    /\ (initial.saved # "missing" \/ (initial.rec.kind = "live" /\ initial.rec.file # req.file))
       => ~asked /\ IF Renewing THEN disk.saved = initial.saved ELSE disk = initial
    /\ entry.saved # "missing" => IF Renewing THEN disk.saved = entry.saved ELSE disk = entry

\* Setup needs a real yes to install. It records the previous setting before writing and keeps a live record on refusal.
Consent ==
    req.mode # "restore" /\ ~Renewing =>
    LET line == entry[req.file].line
        yes == ~req.dry /\ (req.mode = "yes" \/ (asked /\ req.mode = "askYes"))
        prior == IF line = "missing" THEN "empty" ELSE line
        offered == initial[req.file].line
        eligible == line \notin {"bad", req.cmd} /\ entry.saved = "missing" /\
                    (entry.rec.kind # "live" \/ entry.rec.file = req.file) /\
                    prior = (IF offered = "missing" THEN "empty" ELSE offered)
        personal == line = "mine"
    IN /\ req.dry => ~asked /\ disk = entry
       /\ ~yes => /\ disk.A = entry.A /\ disk.B = entry.B /\ disk.saved = entry.saved
                   /\ (disk.rec # entry.rec => asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ disk.rec.kind = "declined")
       /\ phase = "write" => disk.A = entry.A /\ disk.B = entry.B
       /\ phase = "write" \/ (phase = "offered" /\ result = "added") =>
            /\ yes /\ eligible /\ disk.rec.kind = "live" /\ disk.rec.file = req.file
            /\ disk.rec.created = (line = "missing") /\ disk.rec.before = prior
            /\ disk.rec.wrote = req.cmd /\ disk.rec.original = personal
            /\ disk.saved = IF personal THEN "mine" ELSE "missing"
       /\ phase = "offered" =>
            /\ (result = "added" <=> yes /\ eligible)
            /\ IF result = "added" THEN disk[req.file].line = req.cmd
               ELSE IF asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ entry.saved = "missing"
                    THEN disk.rec.kind = "declined" ELSE disk = entry

Renew ==
    Renewing /\ phase = "offered" =>
    /\ ~asked /\ disk.B = entry.B /\ disk.saved = entry.saved
    /\ IF ~req.dry /\ (~entry.rec.original \/ entry.saved = "mine")
       THEN /\ result = "renewed" /\ disk[req.file] = [entry[req.file] EXCEPT !.line = req.cmd]
            /\ disk.rec = [entry.rec EXCEPT !.wrote = req.cmd]
       ELSE disk = entry
```

**Tests**

<details>
<summary>Scenario: a no keeps the live record</summary>

```gherkin
@test @checked @SpotLiveDecline
Scenario: a no keeps the live record
  Given setup created A and someone cleared the setting with no saved command
  When setup asks again and gets no
  Then it reports the refusal and keeps the live record and files
```

</details>

<details>
<summary>Scenario: a new refusal cannot erase the old record</summary>

```gherkin
@test @refuted @RefutedLiveDecline
Scenario: a new refusal cannot erase the old record
  Given A has empty settings and a live record without a saved command
  When a claim says an interactive no replaces that record with declined
  Then TLC finds that the live record remains
```

</details>

<details>
<summary>Scenario: yes overrides an earlier refusal</summary>

```gherkin
@test @checked @SpotOverride
Scenario: yes overrides an earlier refusal
  Given the record says declined and no settings or saved file exists
  When the person passes yes outside a dry run
  Then setup creates A with kit1 and records that it created A without asking
```

</details>

<details>
<summary>Scenario: an earlier refusal does not prevent an explicit yes</summary>

```gherkin
@test @refuted @RefutedOverride
Scenario: an earlier refusal does not prevent an explicit yes
  Given A has only a remembered no
  When a claim says A stays missing after an explicit yes
  Then TLC finds that setup creates A
```

</details>

<details>
<summary>Scenario: writing before an answer fails the consent rule</summary>

```gherkin
@test @checked @RejectsEarlyInstall
Scenario: writing before an answer fails the consent rule
  Given A is absent and setup is asking for consent
  When an example installs kit1 before a no
  Then the rule rejects that write
```

</details>

<details>
<summary>Scenario: losing the previous command fails the consent rule</summary>

```gherkin
@test @checked @RejectsLostCommand
Scenario: losing the previous command fails the consent rule
  Given A has echo sky
  When a proposed installation reaches the settings write without saving echo sky
  Then the rule rejects that state
```

</details>

<details>
<summary>Scenario: skipping an eligible install fails the consent rule</summary>

```gherkin
@test @checked @RejectsSkippedInstall
Scenario: skipping an eligible install fails the consent rule
  Given A can accept kit1 and setup has consent
  When an example instead returns declined without changes
  Then the rule rejects that result
```

</details>

<details>
<summary>Scenario: a terminal refusal suppresses the next question</summary>

```gherkin
@integration @passed
Scenario: a terminal refusal suppresses the next question
  Given a fresh Claude profile
  When the person answers n and then runs setup again
  Then setup skips the question and leaves the settings absent
  And an explicit yes later adds the command
```

</details>

<details>
<summary>Scenario: no terminal and no option leave settings alone</summary>

```gherkin
@integration @passed
Scenario: no terminal and no option leave settings alone
  Given Claude, Copilot and Droid have no settings
  When setup runs without a terminal or an option
  Then setup creates no status lines and tells the person how to add them
```

</details>

<details>
<summary>Scenario: the no flag suppresses the question</summary>

```gherkin
@integration @passed
Scenario: the no flag suppresses the question
  Given a terminal with y ready to answer
  When setup receives --status-line no
  Then setup asks no question and creates no Claude settings
```

</details>

<details>
<summary>Scenario: the caller rejects an invalid option</summary>

```gherkin
@integration @passed
Scenario: the caller rejects an invalid option
  Given a Claude profile
  When the command receives --status-line maybe
  Then the command rejects maybe and names yes and no
```

</details>

<details>
<summary>Scenario: a dry run describes the change without printing the old command</summary>

```gherkin
@integration @passed
Scenario: a dry run describes the change without printing the old command
  Given Claude has a private command
  When setup receives --dry-run --status-line yes
  Then setup describes the proposed line without printing the private command or writing it
```

</details>

<details>
<summary>Scenario: the record and saved command have private permissions</summary>

```gherkin
@integration @passed
Scenario: the record and saved command have private permissions
  Given Claude has a private command and setup has a previous record
  When setup saves the command
  Then the saved command and setup.json have mode 0600
  And the new command folder has mode 0700
```

</details>

<details>
<summary>Scenario: an interactive no leaves setup.json usable</summary>

```gherkin
@integration @passed
Scenario: an interactive no leaves setup.json usable
  Given setup created Claude settings and someone cleared the setting
  When the next offer gets n
  Then the statusLine record in setup.json stays unchanged
```

</details>

<details>
<summary>Scenario: three agents accept new commands</summary>

```gherkin
@integration @passed
Scenario: three agents accept new commands
  Given Claude uses the opus model
  When setup receives --status-line yes
  Then Claude keeps opus and Claude, Copilot and Droid each get their own command
```

</details>

<details>
<summary>Scenario: profile options select the settings file</summary>

```gherkin
@integration @passed
Scenario: profile options select the settings file
  Given CLAUDE_CONFIG_DIR and COPILOT_HOME name custom folders
  When setup receives yes
  Then both custom settings files contain command lines
```

</details>

<details>
<summary>Scenario: the shell reads the quoted Droid path as one word</summary>

```gherkin
@integration @passed
Scenario: the shell reads the quoted Droid path as one word
  Given the home folder ends in it's home
  When setup writes Droid's command
  Then sh reads the executable path as one word
```

</details>

<details>
<summary>Scenario: setup keeps agent options while saving personal commands</summary>

```gherkin
@integration @passed
Scenario: setup keeps agent options while saving personal commands
  Given Claude has padding 2 and an interval of 3 and Droid has 2 rows
  When setup adds its own command
  Then Claude keeps those options and Droid gets 3 rows
  And the next setup reports Droid's line already set
```

</details>

<details>
<summary>Scenario: invalid settings prevent an edit</summary>

```gherkin
@integration @passed
Scenario: invalid settings prevent an edit
  Given Claude has an array, Copilot a static line and Droid invalid JSON
  When setup receives yes
  Then setup reports each problem and leaves all three files alone
```

</details>

<details>
<summary>Scenario: setup edits the target of a working link</summary>

```gherkin
@integration @passed
Scenario: setup edits the target of a working link
  Given Claude settings link to an existing empty JSON object
  When setup adds the line
  Then the link remains and its target contains a command
```

</details>

<details>
<summary>Scenario: a dangling link is not a working link</summary>

```gherkin
@integration @passed
Scenario: a dangling link is not a working link
  Given Claude's settings and OpenCode's tui.json are links to absent files
  When setup runs with --status-line yes
  Then both rows fail and name the absent target
  And each link stays and nothing is written through it
```

</details>

<details>
<summary>Scenario: Claude's simulated Windows command uses a bare path</summary>

```gherkin
@unit @passed
Scenario: Claude's simulated Windows command uses a bare path
  Given a Windows home ending in Ann Lee
  When setup constructs the default Claude command
  Then its path starts with ~/AppData/Local/
  And setup declines a drive path containing a space and a quote outside that home
```

</details>

<details>
<summary>Scenario: simulated Windows setup keeps a personal Droid command</summary>

```gherkin
@unit @passed
Scenario: simulated Windows setup keeps a personal Droid command
  Given Droid has mine.cmd on a simulated Windows machine
  When setup receives yes
  Then it keeps mine.cmd
  And for empty Copilot settings it double quotes the executable path
```

</details>

<details>
<summary>Scenario: a % in the path blocks Copilot's Windows command</summary>

```gherkin
@unit @passed
Scenario: a % in the path blocks Copilot's Windows command
  Given a simulated Windows pdd-kit path that contains %USERNAME%
  When setup receives yes for Copilot CLI
  Then it writes nothing and says that cmd.exe reads % as a variable even inside quotes
```

</details>

<details>
<summary>Scenario: consent does not follow a redirected link</summary>

```gherkin
@integration @passed
Scenario: consent does not follow a redirected link
  Given two identical settings files or two empty profile folders
  When the settings link or profile folder link switches to the second target during the prompt
  Then a yes changes neither target and setup reports the change
```

</details>

<details>
<summary>Scenario: consent does not cover a new personal command</summary>

```gherkin
@integration @passed
Scenario: consent does not cover a new personal command
  Given Claude's settings have no status line
  When a personal command appears before the person says yes
  Then setup names the changed setting and leaves the command in place without saving or wrapping it
```

</details>

<details>
<summary>Scenario: unrelated edits survive a first yes</summary>

```gherkin
@integration @passed
Scenario: unrelated edits survive a first yes
  Given the linked profile folder has no settings file
  When the person saves the opus model during the prompt and says yes
  Then setup adds the line without changing the model
  And uninstall keeps the file with just the model
```

</details>

<details>
<summary>Scenario: the model accepts the observed offer results</summary>

```gherkin
@differential @passed
Scenario: the model accepts the observed offer results
  Given 300 generated Claude traces with seed 9a1f and 30 fixed cases
  When setup runs in temporary homes and the model follows the calls
  Then the question flags, reply classes and abstract files and records match after each offer
```

</details>

</details>

<details>
<summary>Setup renews its own line for another command without asking and keeps the person's earlier setting. A changed saved command or a dry run changes nothing.</summary>

```mermaid
flowchart LR
  found["A holds kit1, which the record says setup wrote"] --> saved{"Saved command unchanged, or none recorded?"}
  saved -- no --> keep["Keep kit1, the record and the saved command"]
  saved -- yes --> dry{"Dry run?"}
  dry -- yes --> keep
  dry -- no --> record["Record kit2 as written; keep created, before and original"] --> write["Write kit2"]
```

**Caption:** Setup asks nothing. Only the setting and the record's written setting change. The person's earlier setting stays in the record for uninstall.

**Formal model**

[`StatusLineSpec.tla:4-50`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLineSpec.tla#L4-L50)

```tla
\* An offer for another pdd-kit command finds the line setup itself wrote, in the file its live record names.
Renewing ==
    /\ req.mode \notin {"restore", "no"}
    /\ entry.rec.kind = "live" /\ entry.rec.file = req.file
    /\ entry[req.file].line = entry.rec.wrote /\ entry.rec.wrote # req.cmd

KeepsOwner ==
    req.mode # "restore" =>
    /\ (initial.saved # "missing" \/ (initial.rec.kind = "live" /\ initial.rec.file # req.file))
       => ~asked /\ IF Renewing THEN disk.saved = initial.saved ELSE disk = initial
    /\ entry.saved # "missing" => IF Renewing THEN disk.saved = entry.saved ELSE disk = entry

Consent ==
    req.mode # "restore" /\ ~Renewing =>
    LET line == entry[req.file].line
        yes == ~req.dry /\ (req.mode = "yes" \/ (asked /\ req.mode = "askYes"))
        prior == IF line = "missing" THEN "empty" ELSE line
        offered == initial[req.file].line
        eligible == line \notin {"bad", req.cmd} /\ entry.saved = "missing" /\
                    (entry.rec.kind # "live" \/ entry.rec.file = req.file) /\
                    prior = (IF offered = "missing" THEN "empty" ELSE offered)
        personal == line = "mine"
    IN /\ req.dry => ~asked /\ disk = entry
       /\ ~yes => /\ disk.A = entry.A /\ disk.B = entry.B /\ disk.saved = entry.saved
                   /\ (disk.rec # entry.rec => asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ disk.rec.kind = "declined")
       /\ phase = "write" => disk.A = entry.A /\ disk.B = entry.B
       /\ phase = "write" \/ (phase = "offered" /\ result = "added") =>
            /\ yes /\ eligible /\ disk.rec.kind = "live" /\ disk.rec.file = req.file
            /\ disk.rec.created = (line = "missing") /\ disk.rec.before = prior
            /\ disk.rec.wrote = req.cmd /\ disk.rec.original = personal
            /\ disk.saved = IF personal THEN "mine" ELSE "missing"
       /\ phase = "offered" =>
            /\ (result = "added" <=> yes /\ eligible)
            /\ IF result = "added" THEN disk[req.file].line = req.cmd
               ELSE IF asked /\ req.mode = "askNo" /\ entry.rec.kind = "none" /\ entry.saved = "missing"
                    THEN disk.rec.kind = "declined" ELSE disk = entry

\* Setup renews its own line for another command without asking and keeps the person's earlier setting. A changed saved command or a dry run changes nothing.
Renew ==
    Renewing /\ phase = "offered" =>
    /\ ~asked /\ disk.B = entry.B /\ disk.saved = entry.saved
    /\ IF ~req.dry /\ (~entry.rec.original \/ entry.saved = "mine")
       THEN /\ result = "renewed" /\ disk[req.file] = [entry[req.file] EXCEPT !.line = req.cmd]
            /\ disk.rec = [entry.rec EXCEPT !.wrote = req.cmd]
       ELSE disk = entry
```

**Tests**

<details>
<summary>Scenario: a later setup from another path renews setup's own line</summary>

```gherkin
@test @checked @SpotRenewed
Scenario: a later setup from another path renews setup's own line
  Given A holds kit1, which the live record says setup wrote over echo sky
  And the saved command is unchanged
  When setup runs for kit2 with no terminal and no option
  Then it asks nothing and writes kit2
  And the record keeps echo sky as the earlier setting, and only its written setting changes
```

</details>

<details>
<summary>Scenario: a renewal never records kit1 as the earlier setting</summary>

```gherkin
@test @refuted @RefutedRenewed
Scenario: a renewal never records kit1 as the earlier setting
  Given the same renewal
  When a claim says the record's earlier setting becomes kit1
  Then TLC finds a run that keeps echo sky
```

</details>

<details>
<summary>Scenario: a second pdd-kit path renews the line, and uninstall still restores the person's command</summary>

```gherkin
@unit @passed
Scenario: a second pdd-kit path renews the line, and uninstall still restores the person's command
  Given Claude's settings ran echo old-line with padding 2 before setup added its line for /first/pdd-kit
  When setup runs for /second/pdd-kit with no terminal, after a dry run that writes nothing
  Then the line runs /second/pdd-kit with padding 2
  And the record's settings path, creation flag, earlier setting and saved command hash carry over
  And uninstall puts back echo old-line byte for byte and removes the saved command
```

</details>

<details>
<summary>Scenario: a changed saved command blocks a renewal</summary>

```gherkin
@unit @passed
Scenario: a changed saved command blocks a renewal
  Given setup saved echo old-line, and the saved file now runs echo something-else
  When setup runs for /second/pdd-kit with yes
  Then it names the changed saved command and leaves the settings as they were
```

</details>

</details>

## 2. `pdd-kit uninstall` → [`restoreStatusLine`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/packages/setup/src/status-line.ts#L302-L352)

- **Description:** Checks the listed record and settings path before restoring the previous setting or keeping a later edit.

### Formal Model

<details>
<summary>Formal model</summary>

[`StatusLineSpec.tla:52-66`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLineSpec.tla#L52-L66)

```tla
\* Uninstall changes nothing on a dry run, without a matching live record and path, or when it cannot read the settings.
Bound ==
    req.mode = "restore" /\ (req.dry \/ entry.rec.kind # "live" \/ ~req.bound \/ entry[req.file].line = "bad")
    => disk = entry

\* With permission, uninstall reverses only matching settings, deletes only unchanged files it created and drops the record even after edits.
Undo ==
    LET old == entry[req.file]
        r == entry.rec
        remove == r.created /\ ~old.extra
        nextLine == IF remove THEN "missing" ELSE r.before
    IN phase = "restored" /\ ~req.dry /\ req.bound /\ r.kind = "live" /\ old.line # "bad" =>
       /\ disk[req.file] = IF old.line = r.wrote THEN [old EXCEPT !.line = nextLine] ELSE old
       /\ disk.saved = IF r.original /\ entry.saved = "mine" THEN "missing" ELSE entry.saved
       /\ disk.rec.kind = "none" /\ disk.B = entry.B
```

</details>

### Invariants

<details>
<summary>Uninstall changes nothing on a dry run, without a matching live record and path, or when it cannot read the settings.</summary>

```mermaid
flowchart LR
  listed["Listed target: one.json"] --> target{"Still one.json?"}
  target -- "No: two.json" --> keep["Keep files and record"]
  target -- Yes --> read["Check settings"]
```

**Caption:** Changing the target to `two.json` blocks restoration even when both files have identical bytes.

**Formal model**

[`StatusLineSpec.tla:52-66`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLineSpec.tla#L52-L66)

```tla
\* Uninstall changes nothing on a dry run, without a matching live record and path, or when it cannot read the settings.
Bound ==
    req.mode = "restore" /\ (req.dry \/ entry.rec.kind # "live" \/ ~req.bound \/ entry[req.file].line = "bad")
    => disk = entry

Undo ==
    LET old == entry[req.file]
        r == entry.rec
        remove == r.created /\ ~old.extra
        nextLine == IF remove THEN "missing" ELSE r.before
    IN phase = "restored" /\ ~req.dry /\ req.bound /\ r.kind = "live" /\ old.line # "bad" =>
       /\ disk[req.file] = IF old.line = r.wrote THEN [old EXCEPT !.line = nextLine] ELSE old
       /\ disk.saved = IF r.original /\ entry.saved = "mine" THEN "missing" ELSE entry.saved
       /\ disk.rec.kind = "none" /\ disk.B = entry.B
```

**Tests**

<details>
<summary>Scenario: a mismatched listing keeps the saved command</summary>

```gherkin
@test @checked @SpotListing
Scenario: a mismatched listing keeps the saved command
  Given A still has kit1 and echo sky remains saved
  When the listing no longer matches
  Then uninstall reports the mismatch and keeps the files and record
```

</details>

<details>
<summary>Scenario: the wrong listing cannot authorize cleanup</summary>

```gherkin
@test @refuted @RefutedListing
Scenario: the wrong listing cannot authorize cleanup
  Given A has kit1 and the listing no longer matches
  When a claim says uninstall removes the saved echo sky command
  Then TLC finds that the command remains
```

</details>

<details>
<summary>Scenario: an example that removes an unlisted command fails</summary>

```gherkin
@test @checked @RejectsUnlistedRemoval
Scenario: an example that removes an unlisted command fails
  Given the listing no longer matches and echo sky remains saved
  When an example removes that saved file
  Then the rule rejects the removal
```

</details>

<details>
<summary>Scenario: changing a link or record during confirmation stops restoration</summary>

```gherkin
@integration @passed
Scenario: changing a link or record during confirmation stops restoration
  Given Claude settings point to claude.json
  When the person redirects the link to other.json with identical bytes during confirmation
  Then uninstall keeps both files and reports a change
  And changing the recorded path during confirmation also prevents restoration
```

</details>

</details>

<details>
<summary>With permission, uninstall reverses only matching settings, deletes only unchanged files it created and drops the record even after edits.</summary>

```mermaid
flowchart TD
  match{"Does A still hold kit1?"} -- No --> keep["Keep the person's edit"]
  match -- Yes --> created{"Did setup create A and are its bytes unchanged?"}
  created -- Yes --> remove["Remove A"]
  created -- No --> undo["Put back only the previous setting"]
  undo --> cleanup["Remove only an unchanged saved command, then drop the record"]
  keep --> cleanup
  remove --> cleanup
```

**Caption:** After a matching listing, an unrelated edit keeps A on disk. A changed status line also survives cleanup.

**Formal model**

[`StatusLineSpec.tla:52-66`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLineSpec.tla#L52-L66)

```tla
Bound ==
    req.mode = "restore" /\ (req.dry \/ entry.rec.kind # "live" \/ ~req.bound \/ entry[req.file].line = "bad")
    => disk = entry

\* With permission, uninstall reverses only matching settings, deletes only unchanged files it created and drops the record even after edits.
Undo ==
    LET old == entry[req.file]
        r == entry.rec
        remove == r.created /\ ~old.extra
        nextLine == IF remove THEN "missing" ELSE r.before
    IN phase = "restored" /\ ~req.dry /\ req.bound /\ r.kind = "live" /\ old.line # "bad" =>
       /\ disk[req.file] = IF old.line = r.wrote THEN [old EXCEPT !.line = nextLine] ELSE old
       /\ disk.saved = IF r.original /\ entry.saved = "mine" THEN "missing" ELSE entry.saved
       /\ disk.rec.kind = "none" /\ disk.B = entry.B
```

**Tests**

<details>
<summary>Scenario: an unrelated edit saves a created file</summary>

```gherkin
@test @checked @SpotCreated
Scenario: an unrelated edit saves a created file
  Given setup created A with kit1 and uninstall has permission
  When the person adds a theme before uninstall
  Then the theme remains without a status line
  And without the edit uninstall removes A
```

</details>

<details>
<summary>Scenario: creating a file does not authorize losing later edits</summary>

```gherkin
@test @refuted @RefutedCreated
Scenario: creating a file does not authorize losing later edits
  Given setup created A with kit1 and the person added a theme
  When a claim says uninstall removes A
  Then TLC finds that A still exists
```

</details>

<details>
<summary>Scenario: losing the theme fails the restore rule</summary>

```gherkin
@test @checked @RejectsLostEdit
Scenario: losing the theme fails the restore rule
  Given setup created A with kit1 and the person added a theme
  When an example deletes the whole file on a matching listing
  Then the rule rejects the deletion
```

</details>

<details>
<summary>Scenario: changing the line does not protect an unchanged saved file</summary>

```gherkin
@test @checked @SpotEdited
Scenario: changing the line does not protect an unchanged saved file
  Given A now runs echo night and the saved command is still echo sky
  When uninstall has permission
  Then it reports the change and keeps echo night
  And it removes the saved command and drops the record
```

</details>

<details>
<summary>Scenario: a later personal command wins</summary>

```gherkin
@test @refuted @RefutedEdited
Scenario: a later personal command wins
  Given A now runs echo night and the saved command is still echo sky
  When a claim says uninstall restores echo sky
  Then TLC finds that echo night remains
```

</details>

<details>
<summary>Scenario: uninstall after a renewal puts back the person's command</summary>

```gherkin
@test @checked @SpotTheirsAfterRenewal
Scenario: uninstall after a renewal puts back the person's command
  Given A holds kit2 after a renewal, and the record says echo sky was there before
  And the saved command is unchanged
  When uninstall has permission
  Then it restores echo sky and removes the saved command
```

</details>

<details>
<summary>Scenario: uninstall after a renewal does not restore kit1</summary>

```gherkin
@test @refuted @RefutedKitAfterRenewal
Scenario: uninstall after a renewal does not restore kit1
  Given the same renewal
  When a claim says uninstall restores kit1
  Then TLC finds a run that restores echo sky
```

</details>

<details>
<summary>Scenario: a dry run keeps files and a real uninstall restores the fixtures</summary>

```gherkin
@integration @passed
Scenario: a dry run keeps files and a real uninstall restores the fixtures
  Given Claude had ~/bin/mine.sh and Copilot had a dark theme and Droid had no file
  When the person previews uninstall and then confirms
  Then the preview keeps the saved command and Droid file
  And uninstall restores the two original files byte for byte for this layout and removes Droid's file
```

</details>

<details>
<summary>Scenario: unrelated edits survive in old and new files</summary>

```gherkin
@integration @passed
Scenario: unrelated edits survive in old and new files
  Given Claude changes from opus to sonnet and Droid gains a trusted folder
  When uninstall restores mine.sh
  Then Claude keeps sonnet and Droid keeps the trusted folder
```

</details>

<details>
<summary>Scenario: both edited commands survive</summary>

```gherkin
@integration @passed
Scenario: both edited commands survive
  Given the person changes the line to theirs.sh and the saved command to edited.sh
  When uninstall runs
  Then it keeps both files and reports both changes
```

</details>

<details>
<summary>Scenario: a path in place of a hash does not authorize deletion</summary>

```gherkin
@integration @passed
Scenario: a path in place of a hash does not authorize deletion
  Given someone replaces the recorded hash with an object naming another file
  When uninstall runs
  Then the unrelated file survives and the saved command remains
```

</details>

<details>
<summary>Scenario: the model accepts the observed restore results</summary>

```gherkin
@differential @passed
Scenario: the model accepts the observed restore results
  Given 300 generated Claude traces with seed 9a1f and 30 fixed cases
  When the real restore runs in temporary homes
  Then the model matches the reply classes, settings, saved commands and in-memory records
```

</details>

Still open: Should a new executable path retain the first restore record? Until someone answers, the plan assumes the latest record controls restoration.

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## Status lines

**Profile**:
A resolved settings path for one agent. A is the first path and B is another path with no settings file.
_Avoid_: account

**Setting**:
The `statusLine` value in a **profile**. The model distinguishes `mine` for `echo sky`, `theirs` for `echo night`, and `kit1` and `kit2` for different PDD Kit paths.
_Avoid_: entire file

**Restore record**:
One agent's previous **setting**, written setting, settings path, creation flag and hashes. `live` means this record exists. `declined` remembers a no instead.
_Avoid_: backup

**Renewal**:
Setup's update of its own **setting** for a PDD Kit command at another path. It keeps the **restore record**'s creation flag, earlier setting and **saved command**.
_Avoid_: second install

**Saved command**:
A separate file holding only a personal command, such as `echo sky`. `original` records the presence of its hash in the model.
_Avoid_: saved settings

**Permission**:
A non-preview restore with readable settings and a matching listing. The listing binds the serialized live **restore record** and the path as it resolves now.
_Avoid_: operating system permission

**Request (`req`)**:
One offer or restore. `mode` records the option or prompt behavior. `dry` marks a preview and `bound` represents the listing comparison.
_Avoid_: session

**Observed state (`disk`, `initial`, `entry`)**:
Two **profiles**, the **saved command** and the in-memory **restore record**. `initial` is the state at the start of the call. `entry` starts with that state and includes any modeled changes during the prompt.
_Avoid_: durable storage

**File**:
A pair of a line and an `extra` flag for one unrelated edit. `empty` has no line, `missing` has no file and `bad` represents invalid JSON.
_Avoid_: bytes

**Step (`phase`)**:
The current point in the call. `write` precedes the settings write. `offered` and `restored` mark replies. `asked` records a prompt and `result` classifies the reply.
_Avoid_: completion guarantee

## Checking

**Invariant**:
A rule that must hold in every reachable state of the **formal model** within its bounds.
_Avoid_: unbounded proof

**Test**:
One concrete example of an **invariant** checked against a **formal model** or the running code.
_Avoid_: SPOT

**Formal spec**:
A contract on the code itself. This plan has no such proof.
_Avoid_: model

**Formal model**:
A description of the code's behavior in TLA+ that TLC checks instead of the code.
_Avoid_: TypeScript proof

**TLC**:
The checker that explored 3,855 distinct states per configuration. Both searches finished with no queued states.
_Avoid_: proof of all executions

**Differential test**:
A comparison of real calls with modeled steps. The [replay](https://github.com/githubnext/pdd-kit/blob/c76f7c7fef1a2e64617dff749ad61b909ddd21f5/models/tla/StatusLine/crosscheck/TraceStatusLine.tla#L10-L30) checks the setting and saved command during the prompt and the results at call boundaries, not every internal write.
_Avoid_: proof of correspondence

**KeepsOwner**:
The [rule for offers](#1-pdd-kit-setup--offerstatusline) that protects a different **profile** and a **saved command**.
_Avoid_: multiple records per agent

**Consent**:
The [rule for installation](#1-pdd-kit-setup--offerstatusline) that requires a yes for the same **setting** setup offered and records what it found before writing. It doesn't cover a **renewal**. A first interactive no can write `declined` without editing settings.
_Avoid_: no writes of any kind on refusal

**Bound**:
The [rule for skipping restoration](#2-pdd-kit-uninstall--restorestatusline) when permission is absent.
_Avoid_: a file content check alone

**Undo**:
The [rule for restoration](#2-pdd-kit-uninstall--restorestatusline) using the last record. A matching personal command file can go even when the **setting** changed.
_Avoid_: full rollback

**Renewing**:
The condition for a **renewal**: the live **restore record** names this **profile**, its **setting** is the one setup wrote, and setup now runs another command. The `no` option never renews.
_Avoid_: reinstall

**Renew**:
The [rule for renewal](#1-pdd-kit-setup--offerstatusline): no prompt, only the **setting** and the record's written setting change, and the earlier setting stays for uninstall.
_Avoid_: new consent

## Relationships

- One agent has at most one live **restore record** and one **saved command** across both **profiles**.
- One modeled history has one initial offer, at most one retry after installation, and one restore if it reaches the end.
- One **request** has at most one prompt. Setup rechecks ownership, the resolved path and the **saved command** on either answer. Only a yes triggers another settings read.

## Flagged ambiguities

- “Restored” means the previous setting in the last record, not the whole file. A **renewal** keeps that setting, so a second executable doesn't leave `kit1` installed.
- “No” at the prompt can save a refusal. The `no` option does not save a refusal. A **renewal** asks nothing, since the person agreed when setup first wrote its line.
- “Same” means equal settings after sorting object keys. Whole-file deletion also needs a matching hash of the settings text.
- “Windows support” here means tests of command construction only. Setup writes no Copilot command for a path with `%`, since `cmd.exe` expands `%NAME%` even inside quotes.
- “Link” in the working-link test has an existing target. Setup refuses a dangling link and leaves it in place.
- “Checked” means that TLC found no violation in these bounds. Some deliberately changed rules and model steps survived the tests.

## Trusted Computing Base

**Translation of the calls** *(assumed)*:
The hand-written TLA+ model uses one agent off Windows, two paths, four command values and one unrelated edit. Calls do not overlap or crash. Settings can change during an interactive yes and between calls. A saved command can appear during either prompt reply. → [`StatusLine.tla:1-140`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/models/tla/StatusLine/StatusLine.tla#L1-L140)

**Settings and prompt** *(assumed)*:
The model assumes a stable profile and restore record during each call. The [setup regressions](https://github.com/githubnext/pdd-kit/blob/c76f7c7fef1a2e64617dff749ad61b909ddd21f5/packages/setup/test/setup.test.ts#L424-L526) exercise changes to both in temporary homes. Prompt replies reduce to yes or no. Output and command execution lie outside the model. → [`status-line.ts:100-274`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/packages/setup/src/status-line.ts#L100-L274)

**Path and listing comparison** *(assumed)*:
The model takes agreement of the serialized record and resolved path as one input. It does not check identity changes after comparison. → [`status-line.ts:277-309`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/packages/setup/src/status-line.ts#L277-L309)

**Equality and cleanup** *(assumed)*:
The four command values distinguish all modeled settings. Matching bytes have matching hashes without collisions. Only the `mine` saved file represents unchanged bytes in real folders. → [`status-line.ts:311-350`](https://github.com/githubnext/pdd-kit/blob/5cd2b7f8bd94ad5a91c1e24de37c61b3fab94002/packages/setup/src/status-line.ts#L311-L350)

**File operations** *(assumed)*:
JSON updates retain other settings. Each file operation succeeds separately. The checks exclude partial writes, exceptions and races between the checks and writes. → [`json-file.ts:5-42`](https://github.com/githubnext/pdd-kit/blob/c76f7c7fef1a2e64617dff749ad61b909ddd21f5/packages/setup/src/json-file.ts#L5-L42)

**Record persistence** *(assumed)*:
Setup saves its record before writing the setting. Restore changes only the in-memory record. Its caller saves later, outside this check. → [`uninstall.ts:344-359`](https://github.com/githubnext/pdd-kit/blob/c76f7c7fef1a2e64617dff749ad61b909ddd21f5/packages/setup/src/uninstall.ts#L344-L359)

</details>
