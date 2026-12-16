Status: draft

# `pdd-kit tool <backend> source` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `core`, `interface`, `behavior` |

# Summary

- **What it does:** Lists a backend's pinned sources or checks out one and points to its tests and refusal messages.
- **Entrypoints:**
  - `pdd-kit tool <backend> source` → `sourceTool`, `isFolderName`, `isPinnedCheckout`: Lists a backend's pinned sources or checks out one and points to its tests and refusal messages.

[Module](__plan__.md) · [Research](../../../../../research/packages/core/backends/source/source.md) · [Proof strategy](../../../../../research/packages/core/backends/source/source.md#proof-strategy) · [Source](../../../../../packages/core/src/backends/source.ts)

[PDD Kit scope and limits](../../../../../research/verification-scope.md)

**Conditions and security:** A cached checkout is identified by its detached HEAD and origin, not by a check of every working file. A listing does not verify local source contents.

**Boundary case:** Given Git is unavailable and the tools folder contains no TLA+ source checkout, I run pdd-kit tool tla source --list. The required outcome: the command exits 0, lists tla2tools and apalache and creates no checkout.

Related operations: [`pdd-kit tool <backend> <tool>`](../tool-cli/run-tool.md).

## Decisions

This is a proposed acceptance rule, not a reviewed proof claim.

[Review: PDD Kit](../../../../../research/verification-scope.md#intent-review).

# Entrypoints

## 1. `pdd-kit tool <backend> source` → [`sourceTool`](https://github.com/githubnext/pdd-kit/blob/65714b3bb140feac8076adb4d2b22cd8c48404f5/packages/core/src/backends/source.ts#L156), [`isFolderName`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L41-L43), `isPinnedCheckout`

- **Description:** Lists a backend's pinned sources or checks out one and points to its tests and refusal messages.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`source-rules.ts:41-43`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L41-L43)

```typescript
export function isFolderName(text: string): boolean {
  // The folder name rule accepts a name exactly when it starts with an ASCII letter or digit, holds only ASCII letters, digits, dots, underscores, pluses and hyphens, and no two dots in a row
  //@ ensures \result <==> (text.length >= 1 && isLetterOrDigit(text.slice(0, 1)) && forall(k: nat, k < text.length ==> isFolderChar(text.slice(k, k + 1))) && text.indexOf("..") < 0)
```

[`source-rules.ts:83-85`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L83-L85)

```typescript
export function isPinnedCheckout(head: string, pinned: boolean, commit: string, origin: string, repository: string): boolean {
  // The source rule takes a checkout as a tool's pinned source exactly when its HEAD is detached at a full commit, that commit is the pinned one when one is pinned, and its origin is the pinned repository
  //@ ensures \result <==> (head.length === 40 && forall(k: nat, k < head.length ==> isLowerHexDigit(head.slice(k, k + 1))) && (!pinned || head === commit) && origin !== "" && origin === repository)
```

</details>

### Invariants

<details>
<summary>The --list option prints the source choices without checking out a repository.</summary>

```mermaid
flowchart LR
    before["Git is unavailable and the tools folder contains no TLA+ source checkout"] --> call["I run pdd-kit tool tla source --list"] --> result["the command exits 0, lists tla2tools and apalache and creates no checkout"]
```

**Caption:** The --list option prints the source choices without checking out a repository.

**Tests**

<details>
<summary>Scenario: the command exits 0, lists tla2tools and apalache and creates no checkout</summary>

```gherkin
@integration @planned
Scenario: the command exits 0, lists tla2tools and apalache and creates no checkout
  Given Git is unavailable and the tools folder contains no TLA+ source checkout
  When I run pdd-kit tool tla source --list
  Then the command exits 0, lists tla2tools and apalache and creates no checkout
```

</details>

</details>

<details>
<summary>The folder name rule accepts a name exactly when it starts with an ASCII letter or digit, holds only ASCII letters, digits, dots, underscores, pluses and hyphens, and no two dots in a row</summary>

```mermaid
flowchart LR
  A["v4.34.0"] --> Y["one folder name"]
  B["pal-c++"] --> Y
  C["Lean4"] --> Y
  D["lean_v4"] --> Y
  E["empty"] --> N["refused"]
  F[".hidden, a first character that isn't a letter or digit"] --> N
  H["x..y, two dots in a row"] --> N
  I["a/b and a\\b, a separator"] --> N
  classDef ok fill:#d4edda,stroke:#2e7d32
  classDef bad fill:#f8d7da,stroke:#c62828
  class Y ok
  class N bad
```

**Caption:** Names the folder name rule judges: v4.34.0, pal-c++, Lean4 and lean_v4 start with a letter or digit and hold only letters, digits, dots, underscores, pluses and hyphens, so each is one folder name (green); an empty name, .hidden, x..y, a/b and a\b are refused (red). Value domain: no numbers; strings are proved as Unicode characters and tested in Node on UTF-16; every character a rule accepts is ASCII, so both readings agree. packages/core/test/source-rules-domain.test.ts checks it. The committed test: [`source-rules-domain.test.ts:1-48`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/test/source-rules-domain.test.ts#L1-L48).

**Formal spec**

[`source-rules.ts:41-43`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L41-L43)

```typescript
export function isFolderName(text: string): boolean {
  // The folder name rule accepts a name exactly when it starts with an ASCII letter or digit, holds only ASCII letters, digits, dots, underscores, pluses and hyphens, and no two dots in a row
  //@ ensures \result <==> (text.length >= 1 && isLetterOrDigit(text.slice(0, 1)) && forall(k: nat, k < text.length ==> isFolderChar(text.slice(k, k + 1))) && text.indexOf("..") < 0)
```

[`source-rules.ts:8-10`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L8-L10)

```typescript
export function isLetterOrDigit(c: string): boolean {
  // Note: the rule itself, so a proof that imports this file can apply it to a given character.
  //@ ensures \result <==> (c.length === 1 && (c >= "A" && c <= "Z" || c >= "a" && c <= "z" || c >= "0" && c <= "9"))
```

[`source-rules.ts:15-17`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L15-L17)

```typescript
export function isFolderChar(c: string): boolean {
  // Note: the rule itself, so a proof that imports this file can apply it to a given character.
  //@ ensures \result <==> (isLetterOrDigit(c) || c === "." || c === "_" || c === "+" || c === "-")
```

[`source-rules.ts:22-24`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L22-L24)

```typescript
export function allFolderChars(s: string): boolean {
  //@ type i nat
  //@ ensures \result <==> forall(k: nat, k < s.length ==> isFolderChar(s.slice(k, k + 1)))
```

**Tests**

<details>
<summary>Scenario: the character after 9 is no letter or digit</summary>

```gherkin
@test @proved @spotLetterAfterNine
Scenario: the character after 9 is no letter or digit
  When  isLetterOrDigit is asked about ":"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: two characters are not one letter</summary>

```gherkin
@test @proved @spotLetterTwoChars
Scenario: two characters are not one letter
  When  isLetterOrDigit is asked about "ab"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: an uppercase A is a letter</summary>

```gherkin
@test @proved @spotLetterUpperA
Scenario: an uppercase A is a letter
  When  isLetterOrDigit is asked about "A"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: an uppercase A refused (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteLetterUpperA
Scenario: an uppercase A refused (a wrong answer that must not prove)
  When  isLetterOrDigit is asked about "A"
  Then  the claim that it answers false does not prove
```

</details>

<details>
<summary>Scenario: a lowercase z is a letter</summary>

```gherkin
@test @proved @spotLetterLowerZ
Scenario: a lowercase z is a letter
  When  isLetterOrDigit is asked about "z"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a lowercase z refused (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteLetterLowerZ
Scenario: a lowercase z refused (a wrong answer that must not prove)
  When  isLetterOrDigit is asked about "z"
  Then  the claim that it answers false does not prove
```

</details>

<details>
<summary>Scenario: an uppercase Z is a letter</summary>

```gherkin
@test @proved @spotLetterUpperZ
Scenario: an uppercase Z is a letter
  When  isLetterOrDigit is asked about "Z"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a 9 is a digit</summary>

```gherkin
@test @proved @spotLetterDigitNine
Scenario: a 9 is a digit
  When  isLetterOrDigit is asked about "9"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: an underscore is one character of a folder name</summary>

```gherkin
@test @proved @spotFolderCharUnderscore
Scenario: an underscore is one character of a folder name
  When  isFolderChar is asked about "_"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a plus is one character of a folder name</summary>

```gherkin
@test @proved @spotFolderCharPlus
Scenario: a plus is one character of a folder name
  When  isFolderChar is asked about "+"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a backslash is not</summary>

```gherkin
@test @proved @spotFolderCharBackslash
Scenario: a backslash is not
  When  isFolderChar is asked about "\\"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: every character of a version is a folder name character</summary>

```gherkin
@test @proved @spotAllFolderChars
Scenario: every character of a version is a folder name character
  When  allFolderChars is asked about "0.2026.10.04.426d8b0"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a slash anywhere breaks it</summary>

```gherkin
@test @proved @spotAllFolderCharsSlash
Scenario: a slash anywhere breaks it
  When  allFolderChars is asked about "lean/v4"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: a version is a folder name</summary>

```gherkin
@test @proved @spotFolderNameVersion
Scenario: a version is a folder name
  When  isFolderName is asked about "v4.34.0"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: version refused (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFolderNameVersion
Scenario: version refused (a wrong answer that must not prove)
  When  isFolderName is asked about "v4.34.0"
  Then  the claim that it answers false does not prove
```

</details>

<details>
<summary>Scenario: a name with pluses and a hyphen is a folder name</summary>

```gherkin
@test @proved @spotFolderNamePlus
Scenario: a name with pluses and a hyphen is a folder name
  When  isFolderName is asked about "pal-c++"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a name starting with an uppercase letter is a folder name</summary>

```gherkin
@test @proved @spotFolderNameUpperStart
Scenario: a name starting with an uppercase letter is a folder name
  When  isFolderName is asked about "Lean4"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: upper start refused (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFolderNameUpperStart
Scenario: upper start refused (a wrong answer that must not prove)
  When  isFolderName is asked about "Lean4"
  Then  the claim that it answers false does not prove
```

</details>

<details>
<summary>Scenario: a name starting with a digit is a folder name</summary>

```gherkin
@test @proved @spotFolderNameDigitStart
Scenario: a name starting with a digit is a folder name
  When  isFolderName is asked about "0.2026.10.04"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a name with an underscore is a folder name</summary>

```gherkin
@test @proved @spotFolderNameUnderscore
Scenario: a name with an underscore is a folder name
  When  isFolderName is asked about "lean_v4"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: underscore refused (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFolderNameUnderscore
Scenario: underscore refused (a wrong answer that must not prove)
  When  isFolderName is asked about "lean_v4"
  Then  the claim that it answers false does not prove
```

</details>

<details>
<summary>Scenario: the empty name is no folder name</summary>

```gherkin
@test @proved @spotFolderNameEmpty
Scenario: the empty name is no folder name
  When  isFolderName is asked about ""
  Then  it answers false
```

</details>

<details>
<summary>Scenario: empty accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFolderNameEmpty
Scenario: empty accepted (a wrong answer that must not prove)
  When  isFolderName is asked about ""
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: two dots are no folder name</summary>

```gherkin
@test @proved @spotFolderNameDotDot
Scenario: two dots are no folder name
  When  isFolderName is asked about ".."
  Then  it answers false
```

</details>

<details>
<summary>Scenario: dot dot accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFolderNameDotDot
Scenario: dot dot accepted (a wrong answer that must not prove)
  When  isFolderName is asked about ".."
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: two dots inside a name break it</summary>

```gherkin
@test @proved @spotFolderNameInnerDots
Scenario: two dots inside a name break it
  When  isFolderName is asked about "x..y"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: inner dots accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFolderNameInnerDots
Scenario: inner dots accepted (a wrong answer that must not prove)
  When  isFolderName is asked about "x..y"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a leading dot is no folder name</summary>

```gherkin
@test @proved @spotFolderNameHidden
Scenario: a leading dot is no folder name
  When  isFolderName is asked about ".hidden"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: a path is no folder name</summary>

```gherkin
@test @proved @spotFolderNamePath
Scenario: a path is no folder name
  When  isFolderName is asked about "a/b"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: path accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFolderNamePath
Scenario: path accepted (a wrong answer that must not prove)
  When  isFolderName is asked about "a/b"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a backslash path is no folder name</summary>

```gherkin
@test @proved @spotFolderNameBackslash
Scenario: a backslash path is no folder name
  When  isFolderName is asked about "a\\b"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: the folder name rule keeps its contract on names holding astral characters, lone surrogates and combining marks</summary>

```gherkin
@integration @passed
Scenario: the folder name rule keeps its contract on names holding astral characters, lone surrogates and combining marks
  Given names holding astral characters, lone surrogates and combining marks, in packages/core/test/source-rules-domain.test.ts
  When  isFolderName and its contract read as JavaScript judge them
  Then  both answer the same
```

</details>

<details>
<summary>Scenario: a source's name and folder must be one safe folder name, and an scp-like repository names its host</summary>

```gherkin
@integration @passed
Scenario: a source's name and folder must be one safe folder name, and an scp-like repository names its host
  Given every source pdd-kit pins, in packages/core/test/backend-source.test.ts
  When  each source's name and folder are read
  Then  each is one folder name the rule accepts
```

</details>

</details>

<details>
<summary>The source rule takes a checkout as a tool's pinned source exactly when its HEAD is detached at a full commit, that commit is the pinned one when one is pinned, and its origin is the pinned repository</summary>

```mermaid
flowchart TD
  K["a checkout of a pinned tool"] --> H{"HEAD detached at a full commit, 40 lowercase hex digits?"}
  H -->|"ref: refs/heads/main, or 39 or 41 digits"| N1["not the pinned source"]
  H -->|yes| P{"the pinned commit, when one is pinned?"}
  P -->|"1123... where 0123... is pinned"| N2["not the pinned source"]
  P -->|"0123..., or nothing pinned"| O{"origin is the pinned repository?"}
  O -->|"tool-fork.git, or no origin"| N3["not the pinned source"]
  O -->|"https://example.org/tool.git"| Y["the pinned source"]
  classDef ok fill:#d4edda,stroke:#2e7d32
  classDef bad fill:#f8d7da,stroke:#c62828
  class Y ok
  class N1,N2,N3 bad
```

**Caption:** The source rule's three conditions on a checkout of https://example.org/tool.git pinned at 0123...: a branch HEAD or a commit id of 39 or 41 digits, another commit, or an origin that is a fork or missing each leave it not the pinned source (red); only a detached HEAD at the pinned commit with the pinned origin is (green). Value domain: no numbers; strings are proved as Unicode characters and tested in Node on UTF-16; every character a rule accepts is ASCII, so both readings agree. packages/core/test/source-rules-domain.test.ts checks it. The committed test: [`source-rules-domain.test.ts:1-48`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/test/source-rules-domain.test.ts#L1-L48).

**Formal spec**

[`source-rules.ts:83-85`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L83-L85)

```typescript
export function isPinnedCheckout(head: string, pinned: boolean, commit: string, origin: string, repository: string): boolean {
  // The source rule takes a checkout as a tool's pinned source exactly when its HEAD is detached at a full commit, that commit is the pinned one when one is pinned, and its origin is the pinned repository
  //@ ensures \result <==> (head.length === 40 && forall(k: nat, k < head.length ==> isLowerHexDigit(head.slice(k, k + 1))) && (!pinned || head === commit) && origin !== "" && origin === repository)
```

[`source-rules.ts:49-51`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L49-L51)

```typescript
export function isLowerHexDigit(c: string): boolean {
  // Note: the rule itself, so a proof that imports this file can apply it to a given character.
  //@ ensures \result <==> (c.length === 1 && (c >= "0" && c <= "9" || c >= "a" && c <= "f"))
```

[`source-rules.ts:56-58`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L56-L58)

```typescript
export function allLowerHexDigits(s: string): boolean {
  //@ type i nat
  //@ ensures \result <==> forall(k: nat, k < s.length ==> isLowerHexDigit(s.slice(k, k + 1)))
```

[`source-rules.ts:72-74`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L72-L74)

```typescript
export function isFullCommit(head: string): boolean {
  // Note: what git writes in HEAD when it is detached, 40 lowercase hexadecimal digits; a branch's HEAD names a ref instead.
  //@ ensures \result <==> (head.length === 40 && forall(k: nat, k < head.length ==> isLowerHexDigit(head.slice(k, k + 1))))
```

[`source-rules.ts:90-92`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/source-rules.ts#L90-L92)

```typescript
export function isLinkEntry(entry: string): boolean {
  // Note: git lists a tree entry as its mode, a space, its type, its object and its path; a symbolic link's mode is 120000.
  //@ ensures \result <==> entry.slice(0, 7) === "120000 "
```

**Tests**

<details>
<summary>Scenario: f is a lowercase hexadecimal digit</summary>

```gherkin
@test @proved @spotHexDigitF
Scenario: f is a lowercase hexadecimal digit
  When  isLowerHexDigit is asked about "f"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: g is not</summary>

```gherkin
@test @proved @spotHexDigitG
Scenario: g is not
  When  isLowerHexDigit is asked about "g"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: an uppercase A is not</summary>

```gherkin
@test @proved @spotHexDigitUpper
Scenario: an uppercase A is not
  When  isLowerHexDigit is asked about "A"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: every character of a short id is a lowercase hexadecimal digit</summary>

```gherkin
@test @proved @spotAllHexDigits
Scenario: every character of a short id is a lowercase hexadecimal digit
  When  allLowerHexDigits is asked about "426d8b0"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a commit id is a full commit</summary>

```gherkin
@test @proved @spotFullCommit
Scenario: a commit id is a full commit
  When  isFullCommit is asked about "0123456789abcdef0123456789abcdef01234567"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: full commit refused (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFullCommit
Scenario: full commit refused (a wrong answer that must not prove)
  When  isFullCommit is asked about "0123456789abcdef0123456789abcdef01234567"
  Then  the claim that it answers false does not prove
```

</details>

<details>
<summary>Scenario: 39 digits are no full commit</summary>

```gherkin
@test @proved @spotFullCommitShort
Scenario: 39 digits are no full commit
  When  isFullCommit is asked about "0123456789abcdef0123456789abcdef0123456"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: short commit accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFullCommitShort
Scenario: short commit accepted (a wrong answer that must not prove)
  When  isFullCommit is asked about "0123456789abcdef0123456789abcdef0123456"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: 41 digits are no full commit</summary>

```gherkin
@test @proved @spotFullCommitLong
Scenario: 41 digits are no full commit
  When  isFullCommit is asked about "0123456789abcdef0123456789abcdef012345678"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: long commit accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteFullCommitLong
Scenario: long commit accepted (a wrong answer that must not prove)
  When  isFullCommit is asked about "0123456789abcdef0123456789abcdef012345678"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: an uppercase commit id is no full commit</summary>

```gherkin
@test @proved @spotFullCommitUpper
Scenario: an uppercase commit id is no full commit
  When  isFullCommit is asked about "0123456789ABCDEF0123456789abcdef01234567"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: a branch's HEAD is no full commit</summary>

```gherkin
@test @proved @spotFullCommitBranch
Scenario: a branch's HEAD is no full commit
  When  isFullCommit is asked about "ref: refs/heads/main"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: HEAD at the pinned commit with the pinned origin is the pinned checkout</summary>

```gherkin
@test @proved @spotPinnedCheckout
Scenario: HEAD at the pinned commit with the pinned origin is the pinned checkout
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef01234567", true, "0123456789abcdef0123456789abcdef01234567", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: pinned checkout refused (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refutePinnedCheckout
Scenario: pinned checkout refused (a wrong answer that must not prove)
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef01234567", true, "0123456789abcdef0123456789abcdef01234567", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  the claim that it answers false does not prove
```

</details>

<details>
<summary>Scenario: HEAD at another commit than the pinned one is not</summary>

```gherkin
@test @proved @spotPinnedCheckoutOtherCommit
Scenario: HEAD at another commit than the pinned one is not
  When  isPinnedCheckout is asked about "1123456789abcdef0123456789abcdef01234567", true, "0123456789abcdef0123456789abcdef01234567", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: other commit accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refutePinnedCheckoutOtherCommit
Scenario: other commit accepted (a wrong answer that must not prove)
  When  isPinnedCheckout is asked about "1123456789abcdef0123456789abcdef01234567", true, "0123456789abcdef0123456789abcdef01234567", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a HEAD of 41 digits is not, even when no commit is pinned</summary>

```gherkin
@test @proved @spotPinnedCheckoutLong
Scenario: a HEAD of 41 digits is not, even when no commit is pinned
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef012345678", false, "", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: long head accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refutePinnedCheckoutLong
Scenario: long head accepted (a wrong answer that must not prove)
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef012345678", false, "", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a source that pins no commit takes any detached HEAD from its repository</summary>

```gherkin
@test @proved @spotPinnedCheckoutUnpinned
Scenario: a source that pins no commit takes any detached HEAD from its repository
  When  isPinnedCheckout is asked about "1123456789abcdef0123456789abcdef01234567", false, "", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a branch's HEAD is not, even when no commit is pinned</summary>

```gherkin
@test @proved @spotPinnedCheckoutBranch
Scenario: a branch's HEAD is not, even when no commit is pinned
  When  isPinnedCheckout is asked about "ref: refs/heads/main", false, "", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: branch accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refutePinnedCheckoutBranch
Scenario: branch accepted (a wrong answer that must not prove)
  When  isPinnedCheckout is asked about "ref: refs/heads/main", false, "", "https://example.org/tool.git", "https://example.org/tool.git"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: another repository's checkout of the pinned commit is not</summary>

```gherkin
@test @proved @spotPinnedCheckoutFork
Scenario: another repository's checkout of the pinned commit is not
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef01234567", true, "0123456789abcdef0123456789abcdef01234567", "https://example.org/tool-fork.git", "https://example.org/tool.git"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: fork accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refutePinnedCheckoutFork
Scenario: fork accepted (a wrong answer that must not prove)
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef01234567", true, "0123456789abcdef0123456789abcdef01234567", "https://example.org/tool-fork.git", "https://example.org/tool.git"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a checkout with no origin is not, even beside an empty repository</summary>

```gherkin
@test @proved @spotPinnedCheckoutNoOrigin
Scenario: a checkout with no origin is not, even beside an empty repository
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef01234567", false, "", "", ""
  Then  it answers false
```

</details>

<details>
<summary>Scenario: no origin accepted (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refutePinnedCheckoutNoOrigin
Scenario: no origin accepted (a wrong answer that must not prove)
  When  isPinnedCheckout is asked about "0123456789abcdef0123456789abcdef01234567", false, "", "", ""
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a symbolic link's tree entry is a link entry</summary>

```gherkin
@test @proved @spotLinkEntry
Scenario: a symbolic link's tree entry is a link entry
  When  isLinkEntry is asked about "120000 blob 0123456789abcdef0123456789abcdef01234567\ttest/pal.h"
  Then  it answers true
```

</details>

<details>
<summary>Scenario: a plain file's is not</summary>

```gherkin
@test @proved @spotLinkEntryFile
Scenario: a plain file's is not
  When  isLinkEntry is asked about "100644 blob 0123456789abcdef0123456789abcdef01234567\tsrc/main.rs"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: file entry linked (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteLinkEntryFile
Scenario: file entry linked (a wrong answer that must not prove)
  When  isLinkEntry is asked about "100644 blob 0123456789abcdef0123456789abcdef01234567\tsrc/main.rs"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a mode followed by a tab, not a space, is not a link entry</summary>

```gherkin
@test @proved @spotLinkEntryTab
Scenario: a mode followed by a tab, not a space, is not a link entry
  When  isLinkEntry is asked about "120000\tblob 0123456789abcdef0123456789abcdef01234567\ttest/pal.h"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: tab entry linked (a wrong answer that must not prove)</summary>

```gherkin
@test @refuted @refuteLinkEntryTab
Scenario: tab entry linked (a wrong answer that must not prove)
  When  isLinkEntry is asked about "120000\tblob 0123456789abcdef0123456789abcdef01234567\ttest/pal.h"
  Then  the claim that it answers true does not prove
```

</details>

<details>
<summary>Scenario: a seven-digit mode starting 120000 is not</summary>

```gherkin
@test @proved @spotLinkEntrySevenDigits
Scenario: a seven-digit mode starting 120000 is not
  When  isLinkEntry is asked about "1200000 blob 0123456789abcdef0123456789abcdef01234567\ttest/pal.h"
  Then  it answers false
```

</details>

<details>
<summary>Scenario: an empty entry is not</summary>

```gherkin
@test @proved @spotLinkEntryEmpty
Scenario: an empty entry is not
  When  isLinkEntry is asked about ""
  Then  it answers false
```

</details>

<details>
<summary>Scenario: a checkout at another commit, or a broken folder, isn't taken for the pinned one: the tool installs the pin in its place, and every later run reuses it</summary>

```gherkin
@integration @passed
Scenario: a checkout at another commit, or a broken folder, isn't taken for the pinned one: the tool installs the pin in its place, and every later run reuses it
  Given real git checkouts of a local repository at two commits, in packages/core/test/backend-source.test.ts
  When  the source tool runs on each
  Then  only the checkout at the pinned commit of the pinned repository is reused
```

</details>

<details>
<summary>Scenario: the installed check reads a checkout's .git/config only when its HEAD is detached at the pinned commit</summary>

```gherkin
@integration @passed
Scenario: the installed check reads a checkout's .git/config only when its HEAD is detached at the pinned commit
  Given a folder whose .git/HEAD is a branch, a wrong pinned commit, an uppercase id, or the pinned commit
  When  the installed check judges it while its file reads are traced
  Then  it reads .git/config only for the pinned commit
```

</details>

<details>
<summary>Scenario: the checkout rule keeps its contract on HEADs and origins holding astral characters and lone surrogates</summary>

```gherkin
@integration @passed
Scenario: the checkout rule keeps its contract on HEADs and origins holding astral characters and lone surrogates
  Given HEADs and origins holding astral characters and lone surrogates, in packages/core/test/source-rules-domain.test.ts
  When  isPinnedCheckout and its contract read as JavaScript judge them
  Then  both answer the same
```

</details>

<details>
<summary>Scenario: the link entry rule keeps its contract on entries starting with astral characters or lone surrogates</summary>

```gherkin
@integration @passed
Scenario: the link entry rule keeps its contract on entries starting with astral characters or lone surrogates
  Given tree entries starting with astral characters or lone surrogates
  When  isLinkEntry and its contract read as JavaScript judge them
  Then  both answer the same
```

</details>

</details>

# Glossary

[Glossary](../../../../glossary.md)
