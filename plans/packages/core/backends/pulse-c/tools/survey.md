Status: draft

# `pdd-kit tool pulse-c survey` Specification

| Author(s) | Tags |
| --- | --- |
| PDD Kit contributors | `core`, `interface`, `behavior` |

# Summary

- **What it does:** Runs PAL without permissive translation and separates unsupported C constructs from later type errors.
- **Entrypoints:**
  - `pdd-kit tool pulse-c survey` → `surveyTool`, `palAnnotationAt`, `isAnchorName`, `strippedPlan`, `palAssertAt`: Runs PAL without permissive translation and separates unsupported C constructs from later type errors.

[Module](__plan__.md) · [Research](../../../../../../research/packages/core/backends/pulse-c/tools/survey.md) · [Proof strategy](../../../../../../research/packages/core/backends/pulse-c/tools/survey.md#proof-strategy) · [Source](../../../../../../packages/core/src/backends/pulse-c/tools.ts)

[PDD Kit scope and limits](../../../../../../research/verification-scope.md)

**Conditions and security:** A survey reports translation limits, not proof success. A type error may still require an annotation before verification can succeed.

**Boundary case:** Given PAL's only error for src/msgbuf.c is (internal, after normalize_casts) not an array type on line 2, I run pdd-kit tool pulse-c survey src/msgbuf.c. The required outcome: the survey says PAL can annotate the code in place and separately lists one later type error on line 2.

Related operations: [`pdd-kit tool <backend> <tool>`](../../tool-cli/run-tool.md).

## Decisions

This is a proposed acceptance rule, not a reviewed proof claim.

[Review: PDD Kit](../../../../../../research/verification-scope.md#intent-review).

# Entrypoints

## 1. `pdd-kit tool pulse-c survey` → [`surveyTool`](https://github.com/githubnext/pdd-kit/blob/65714b3bb140feac8076adb4d2b22cd8c48404f5/packages/core/src/backends/pulse-c/tools.ts#L41), [`palAnnotationAt`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L283-L287), `isAnchorName`, `strippedPlan`, `palAssertAt`

- **Description:** Runs PAL without permissive translation and separates unsupported C constructs from later type errors.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`pal-annotation-rules.ts:283-287`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L283-L287)

```typescript
export function palAnnotationAt(tokens: readonly PlainToken[], values: readonly string[], at: number): string {
  //@ type at nat
  // A token starts a PAL annotation exactly when it is an annotate keyword, an opening parenthesis follows, and the string literals after that join to a value that starts with pal-
  //@ ensures \result === ((textAt(tokens, at) === "annotate" || textAt(tokens, at) === "__annotate__") && textAt(tokens, at + 1) === "(" && isPalValue(stringsFrom(tokens, values, at + 2)) ? stringsFrom(tokens, values, at + 2) : "")
  //@ ensures \result === palValue(tokens, values, at)
```

[`pal-annotation-rules.ts:188-190`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L188-L190)

```typescript
export function isAnchorName(s: string): boolean {
  // The anchor name rule accepts a name exactly when it is the anchor prefix, then one or more word characters, then the anchor infix, then one or more digits
  //@ ensures \result <==> exists(w: string, exists(d: string, s === "__pal_" + w + "_anchor_" + d && w.length >= 1 && forall(k: nat, k < w.length ==> isAnchorWordChar(w.slice(k, k + 1))) && d.length >= 1 && forall(k: nat, k < d.length ==> isAnchorDigit(d.slice(k, k + 1)))))
```

[`pal-annotation-rules.ts:463-468`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L463-L468)

```typescript
export function strippedPlan(tokens: readonly PlainToken[], values: readonly string[]): number[] {
  //@ type i nat
  // The stripping plan lists, in increasing order, the index of each token outside every PAL annotation group and PAL statement, and the first index of each PAL statement
  //@ ensures \result === strippedFrom(tokens, values, 0)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] >= 0 && \result[k] < tokens.length)
  //@ ensures forall(k: nat, k + 1 < \result.length ==> \result[k] < \result[k + 1])
```

[`pal-annotation-rules.ts:496-499`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L496-L499)

```typescript
export function palAssertAt(tokens: readonly PlainToken[], i: number): boolean {
  //@ type i nat
  // PAL's assert reads as C's assert exactly at a PAL assert token that an opening parenthesis follows
  //@ ensures \result <==> (textAt(tokens, i) === "__pal_c_assert" && textAt(tokens, i + 1) === "(")
```

</details>

### Invariants

<details>
<summary>A completed survey with only internal pass errors lists them as type errors rather than declaring that PAL cannot annotate the unit in place.</summary>

```mermaid
flowchart LR
    before["PAL&#x27;s only error for src/msgbuf.c is (internal, after normalize_casts) not an array type on line 2"] --> call["I run pdd-kit tool pulse-c survey src/msgbuf.c"] --> result["the survey says PAL can annotate the code in place and separately lists one later type error on line 2"]
```

**Caption:** A completed survey with only internal pass errors lists them as type errors rather than declaring that PAL cannot annotate the unit in place.

**Tests**

<details>
<summary>Scenario: the survey says PAL can annotate the code in place and separately lists one later type error on line 2</summary>

```gherkin
@integration @planned
Scenario: the survey says PAL can annotate the code in place and separately lists one later type error on line 2
  Given PAL's only error for src/msgbuf.c is (internal, after normalize_casts) not an array type on line 2
  When I run pdd-kit tool pulse-c survey src/msgbuf.c
  Then the survey says PAL can annotate the code in place and separately lists one later type error on line 2
```

</details>

</details>

<details>
<summary>A token starts a PAL annotation exactly when it is an annotate keyword, an opening parenthesis follows, and the string literals after that join to a value that starts with pal-</summary>

```mermaid
flowchart LR
  a["annotate ( #quot;pal-requires#quot; )"] --> r1["pal-requires"]
  b["__annotate__ ( #quot;pal-#quot; #quot;ensures#quot; , 1 )"] --> r2["pal-ensures"]
  c["annotate ( #quot;hot#quot; )"] --> r3["no annotation"]
  d["annotate #quot;pal-requires#quot;, no parenthesis"] --> r4["no annotation"]
```

**Caption:** palAnnotationAt reads annotate ( "pal-requires" ) as pal-requires and joins __annotate__'s adjacent strings, and reads no annotation in hot or without the parenthesis.

**Formal spec**

[`pal-annotation-rules.ts:283-287`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L283-L287)

```typescript
export function palAnnotationAt(tokens: readonly PlainToken[], values: readonly string[], at: number): string {
  //@ type at nat
  // A token starts a PAL annotation exactly when it is an annotate keyword, an opening parenthesis follows, and the string literals after that join to a value that starts with pal-
  //@ ensures \result === ((textAt(tokens, at) === "annotate" || textAt(tokens, at) === "__annotate__") && textAt(tokens, at + 1) === "(" && isPalValue(stringsFrom(tokens, values, at + 2)) ? stringsFrom(tokens, values, at + 2) : "")
  //@ ensures \result === palValue(tokens, values, at)
```

[`pal-annotation-rules.ts:61-67`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L61-L67)

```typescript
//@ pure
export function stringsFrom(tokens: readonly PlainToken[], values: readonly string[], i: number): string {
  //@ type i nat
  //@ decreases tokens.length - i
  if (i < tokens.length && i < values.length && kindAt(tokens, i) === "string") return valueAt(values, i) + stringsFrom(tokens, values, i + 1);
  return "";
}
```

[`pal-annotation-rules.ts:70-75`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L70-L75)

```typescript
//@ pure
export function isPalValue(value: string): boolean {
  // Note: a call is the function itself, which the proofs of the functions that call it rely on.
  //@ ensures \result === isPalValue(value)
  return value.slice(0, 4) === "pal-";
}
```

[`pal-annotation-rules.ts:18-25`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L18-L25)

```typescript
//@ pure
export function textAt(tokens: readonly PlainToken[], i: number): string {
  //@ type i nat
  // Note: a call is the function itself, which the proofs of the functions that call it rely on.
  //@ ensures \result === textAt(tokens, i)
  const one = tokens.slice(i, i + 1);
  return one.length > 0 ? one[0]!.text : "";
}
```

**Tests**

<details>
<summary>Scenario: annotate, a parenthesis and a string starting with pal- read as that annotation.</summary>

```gherkin
@test @proved @spotAnnotation
Scenario: annotate, a parenthesis and a string starting with pal- read as that annotation.
  Given the tokens annotate ( "pal-requires" )
  When  palAnnotationAt reads at 0
  Then  the annotation is "pal-requires"
```

</details>

<details>
<summary>Scenario: __annotate__ reads the same, its adjacent strings joined.</summary>

```gherkin
@test @proved @spotJoinedStrings
Scenario: __annotate__ reads the same, its adjacent strings joined.
  Given the tokens __annotate__ ( "pal-" "ensures" , 1 )
  When  palAnnotationAt reads at 0
  Then  the annotation is "pal-ensures"
```

</details>

<details>
<summary>Scenario: an annotation whose string doesn't start with pal- is none of PAL's.</summary>

```gherkin
@test @proved @spotOtherAnnotation
Scenario: an annotation whose string doesn't start with pal- is none of PAL's.
  Given the tokens annotate ( "hot" )
  When  palAnnotationAt reads at 0
  Then  it is "", no annotation
```

</details>

<details>
<summary>Scenario: refuted: another annotation read as PAL's</summary>

```gherkin
@test @refuted @refuteOtherAnnotationRead
Scenario: refuted: another annotation read as PAL's
  Given the tokens annotate ( "hot" )
  When  palAnnotationAt reads at 0
  Then  it would be "hot", which Lean doesn't prove
```

</details>

<details>
<summary>Scenario: annotate without its parenthesis is no annotation.</summary>

```gherkin
@test @proved @spotAnnotateWithoutParenthesis
Scenario: annotate without its parenthesis is no annotation.
  Given the tokens annotate "pal-requires"
  When  palAnnotationAt reads at 0
  Then  it is "", no annotation
```

</details>

</details>

<details>
<summary>The anchor name rule accepts a name exactly when it is the anchor prefix, then one or more word characters, then the anchor infix, then one or more digits</summary>

```mermaid
flowchart LR
  a["__pal_requires_anchor_12"] --> y["an anchor name"]
  b["__pal__anchor_1: no word"] --> n["no anchor name"]
  c["__pal_x_anchor_1a: ends in a letter"] --> n
  d["__pal_x-y_anchor_1: a dash in the word"] --> n
```

**Caption:** anchorNameAt accepts __pal_requires_anchor_12, and refuses a name with no word, one that ends in a letter, and one whose word holds a dash.

**Formal spec**

[`pal-annotation-rules.ts:188-190`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L188-L190)

```typescript
export function isAnchorName(s: string): boolean {
  // The anchor name rule accepts a name exactly when it is the anchor prefix, then one or more word characters, then the anchor infix, then one or more digits
  //@ ensures \result <==> exists(w: string, exists(d: string, s === "__pal_" + w + "_anchor_" + d && w.length >= 1 && forall(k: nat, k < w.length ==> isAnchorWordChar(w.slice(k, k + 1))) && d.length >= 1 && forall(k: nat, k < d.length ==> isAnchorDigit(d.slice(k, k + 1)))))
```

[`pal-annotation-rules.ts:150-155`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L150-L155)

```typescript
//@ pure
export function isAnchorWordChar(c: string): boolean {
  // Note: a call is the function itself, which the proofs of the functions that call it rely on.
  //@ ensures \result === isAnchorWordChar(c)
  return c.length === 1 && "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_".indexOf(c) >= 0;
}
```

[`pal-annotation-rules.ts:158-163`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L158-L163)

```typescript
//@ pure
export function isAnchorDigit(c: string): boolean {
  // Note: a call is the function itself, which the proofs of the functions that call it rely on.
  //@ ensures \result === isAnchorDigit(c)
  return c.length === 1 && "0123456789".indexOf(c) >= 0;
}
```

**Tests**

<details>
<summary>Scenario: pal.h's anchor name reads as one.</summary>

```gherkin
@test @proved @spotAnchorName
Scenario: pal.h's anchor name reads as one.
  Given the name __pal_requires_anchor_12
  When  anchorNameAt reads it
  Then  it is an anchor name
```

</details>

<details>
<summary>Scenario: an anchor name whose word holds A, Z, a, z, 0, 9 and _ and whose counter holds 0 and 9 reads as one.</summary>

```gherkin
@test @proved @spotAnchorNameEdgeCharacters
Scenario: an anchor name whose word holds A, Z, a, z, 0, 9 and _ and whose counter holds 0 and 9 reads as one.
  Given the name __pal_AZaz09__anchor_09
  When  anchorNameAt reads it
  Then  it is an anchor name
```

</details>

<details>
<summary>Scenario: an anchor name with no word between __pal_ and _anchor_ doesn't.</summary>

```gherkin
@test @proved @spotAnchorNameWithoutWord
Scenario: an anchor name with no word between __pal_ and _anchor_ doesn't.
  Given the name __pal__anchor_1
  When  anchorNameAt reads it
  Then  it is no anchor name
```

</details>

<details>
<summary>Scenario: refuted: an anchor with no word accepted</summary>

```gherkin
@test @refuted @refuteAnchorWithoutWordAccepted
Scenario: refuted: an anchor with no word accepted
  Given the name __pal__anchor_1
  When  anchorNameAt reads it
  Then  it would be an anchor name, which Lean doesn't prove
```

</details>

<details>
<summary>Scenario: an anchor name that ends in a letter doesn't.</summary>

```gherkin
@test @proved @spotAnchorNameEndingInLetter
Scenario: an anchor name that ends in a letter doesn't.
  Given the name __pal_x_anchor_1a
  When  anchorNameAt reads it
  Then  it is no anchor name
```

</details>

<details>
<summary>Scenario: a name that starts _pal_ rather than __pal_ is no anchor name.</summary>

```gherkin
@test @proved @spotAnchorNameWithoutPrefix
Scenario: a name that starts _pal_ rather than __pal_ is no anchor name.
  Given the name _pal__x_anchor_1
  When  anchorNameAt reads it
  Then  it is no anchor name
```

</details>

<details>
<summary>Scenario: a name with no _anchor_ before its digits is no anchor name.</summary>

```gherkin
@test @proved @spotAnchorNameWithoutInfix
Scenario: a name with no _anchor_ before its digits is no anchor name.
  Given the name __pal_x_other__1
  When  anchorNameAt reads it
  Then  it is no anchor name
```

</details>

<details>
<summary>Scenario: a name whose word holds a dash is no anchor name.</summary>

```gherkin
@test @proved @spotAnchorNameWithDash
Scenario: a name whose word holds a dash is no anchor name.
  Given the name __pal_x-y_anchor_1
  When  anchorNameAt reads it
  Then  it is no anchor name
```

</details>

<details>
<summary>Scenario: a name with no digits after _anchor_ is no anchor name.</summary>

```gherkin
@test @proved @spotAnchorNameWithoutDigits
Scenario: a name with no digits after _anchor_ is no anchor name.
  Given the name __pal_x_anchor_
  When  anchorNameAt reads it
  Then  it is no anchor name
```

</details>

</details>

<details>
<summary>The stripping plan lists, in increasing order, the index of each token outside every PAL annotation group and PAL statement, and the first index of each PAL statement</summary>

```mermaid
flowchart LR
  t["int, then __attribute__ ( ( annotate ( #quot;pal-requires#quot; ) ) ), then f ;"] --> p["strippedPlan"] --> k["keeps 0, 10 and 11: int f ;"]
  m["__attribute__ ( ( annotate ( #quot;pal-requires#quot; ) , noinline ) )"] --> p2["strippedPlan"] --> w["keeps every token"]
  s["( { __attribute__ ( ( annotate ( #quot;pal-assert#quot; , 1 ) ) ) { } } ) ;"] --> p3["strippedPlan"] --> v["keeps 0, for ((void)0), and 17, the ;"]
```

**Caption:** The plan drops an attribute that holds only PAL annotations, keeps a mixed one whole, and keeps a PAL statement only at its first index, where ((void)0) goes.

**Formal spec**

[`pal-annotation-rules.ts:463-468`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L463-L468)

```typescript
export function strippedPlan(tokens: readonly PlainToken[], values: readonly string[]): number[] {
  //@ type i nat
  // The stripping plan lists, in increasing order, the index of each token outside every PAL annotation group and PAL statement, and the first index of each PAL statement
  //@ ensures \result === strippedFrom(tokens, values, 0)
  //@ ensures forall(k: nat, k < \result.length ==> \result[k] >= 0 && \result[k] < tokens.length)
  //@ ensures forall(k: nat, k + 1 < \result.length ==> \result[k] < \result[k + 1])
```

[`pal-annotation-rules.ts:247-259`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L247-L259)

```typescript
//@ pure
export function strippedFrom(tokens: readonly PlainToken[], values: readonly string[], i: number): number[] {
  //@ type i nat
  //@ decreases tokens.length - i
  if (i >= tokens.length) return [];
  const statement = statementEnd(tokens, values, i);
  if (statement > i) return [entryOf(i)].concat(strippedFrom(tokens, values, statement + 1));
  const gnu = gnuGroupEnd(tokens, values, i);
  if (gnu > i) return strippedFrom(tokens, values, gnu + 1);
  const c23 = c23GroupEnd(tokens, values, i);
  if (c23 > i) return strippedFrom(tokens, values, c23 + 1);
  return [entryOf(i)].concat(strippedFrom(tokens, values, i + 1));
}
```

[`pal-annotation-rules.ts:223-232`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L223-L232)

```typescript
//@ pure
export function statementEnd(tokens: readonly PlainToken[], values: readonly string[], at: number): number {
  //@ type at nat
  //@ type \result nat
  if (textAt(tokens, at) !== "(" || textAt(tokens, at + 1) !== "{") return 0;
  const group = gnuGroupEnd(tokens, values, at + 2);
  if (group === 0) return 0;
  if (palValue(tokens, values, at + 5) !== "pal-assert" && palValue(tokens, values, at + 5) !== "pal-ghost-stmt") return 0;
  return joinedTexts(tokens, group + 1, group + 5) === "{ } } )" ? group + 4 : 0;
}
```

[`pal-annotation-rules.ts:138-147`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L138-L147)

```typescript
//@ pure
export function gnuGroupEnd(tokens: readonly PlainToken[], values: readonly string[], at: number): number {
  //@ type at nat
  //@ type \result nat
  if (textAt(tokens, at) !== "__attribute__" && textAt(tokens, at) !== "__attribute") return 0;
  if (textAt(tokens, at + 1) !== "(" || textAt(tokens, at + 2) !== "(") return 0;
  const inner = closeFrom(tokens, at + 2, 0);
  const outer = closeFrom(tokens, at + 1, 0);
  return outer === inner + 1 && at + 3 < inner && palListFrom(tokens, values, at + 3, inner, false) ? outer : 0;
}
```

[`pal-annotation-rules.ts:208-217`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L208-L217)

```typescript
//@ pure
export function c23GroupEnd(tokens: readonly PlainToken[], values: readonly string[], at: number): number {
  //@ type at nat
  //@ type \result nat
  if (textAt(tokens, at) !== "[" || textAt(tokens, at + 1) !== "[") return 0;
  const inner = closeFrom(tokens, at + 1, 0);
  const outer = closeFrom(tokens, at, 0);
  if (outer !== inner + 1 || at + 2 >= inner || !palListFrom(tokens, values, at + 2, inner, true)) return 0;
  return anchorFollows(tokens, outer) ? outer + 7 : outer;
}
```

**Tests**

<details>
<summary>Scenario: a GNU attribute holding only a PAL annotation goes, and the declaration around it stays.</summary>

```gherkin
@test @proved @spotGnuAttributeGoes
Scenario: a GNU attribute holding only a PAL annotation goes, and the declaration around it stays.
  Given the tokens int __attribute__ ( ( annotate ( "pal-requires" ) ) ) f ;
  When  strippedPlan reads them
  Then  the plan is 0, 10 and 11: int, f and ;
```

</details>

<details>
<summary>Scenario: a GNU attribute holding two PAL annotations goes whole.</summary>

```gherkin
@test @proved @spotTwoAnnotationsGo
Scenario: a GNU attribute holding two PAL annotations goes whole.
  Given the tokens __attribute__ ( ( annotate ( "pal-requires" ) , annotate ( "pal-ensures" ) ) ) x
  When  strippedPlan reads them
  Then  the plan is 14: x
```

</details>

<details>
<summary>Scenario: a GNU attribute mixing a PAL annotation with another attribute stays whole.</summary>

```gherkin
@test @proved @spotMixedAttributeStays
Scenario: a GNU attribute mixing a PAL annotation with another attribute stays whole.
  Given the tokens __attribute__ ( ( annotate ( "pal-requires" ) , noinline ) )
  When  strippedPlan reads them
  Then  the plan is every index, 0 to 10
```

</details>

<details>
<summary>Scenario: refuted: a mixed attribute removed</summary>

```gherkin
@test @refuted @refuteMixedAttributeRemoved
Scenario: refuted: a mixed attribute removed
  Given the tokens __attribute__ ( ( annotate ( "pal-requires" ) , noinline ) )
  When  strippedPlan reads them
  Then  the plan would be empty, which Lean doesn't prove
```

</details>

<details>
<summary>Scenario: a GNU attribute whose brackets never close stays whole.</summary>

```gherkin
@test @proved @spotUnclosedAttributeStays
Scenario: a GNU attribute whose brackets never close stays whole.
  Given the tokens __attribute__ ( ( annotate ( "pal-requires" ) )
  When  strippedPlan reads them
  Then  the plan is every index, 0 to 7
```

</details>

<details>
<summary>Scenario: refuted: an unclosed attribute removed</summary>

```gherkin
@test @refuted @refuteUnclosedAttributeRemoved
Scenario: refuted: an unclosed attribute removed
  Given the tokens __attribute__ ( ( annotate ( "pal-requires" ) )
  When  strippedPlan reads them
  Then  the plan would be empty, which Lean doesn't prove
```

</details>

<details>
<summary>Scenario: a C23 attribute holding a PAL annotation goes with the anchor function after it.</summary>

```gherkin
@test @proved @spotC23AttributeAndAnchorGo
Scenario: a C23 attribute holding a PAL annotation goes with the anchor function after it.
  Given the tokens [ [ clang :: annotate ( "pal-type" ) ] ] void __pal_type_anchor_7 ( void ) { } int
  When  strippedPlan reads them
  Then  the plan is 17: int
```

</details>

<details>
<summary>Scenario: a C23 attribute holding a PAL annotation goes, and a function after it that isn't an anchor stays.</summary>

```gherkin
@test @proved @spotC23AttributeBeforeFunction
Scenario: a C23 attribute holding a PAL annotation goes, and a function after it that isn't an anchor stays.
  Given the tokens [ [ clang :: annotate ( "pal-type" ) ] ] void g ( void ) { }
  When  strippedPlan reads them
  Then  the plan is 10 to 16: void g ( void ) { }
```

</details>

<details>
<summary>Scenario: refuted: the function after the attribute removed</summary>

```gherkin
@test @refuted @refuteFunctionAfterAttributeRemoved
Scenario: refuted: the function after the attribute removed
  Given the tokens [ [ clang :: annotate ( "pal-type" ) ] ] void g ( void ) { }
  When  strippedPlan reads them
  Then  the plan would be empty, which Lean doesn't prove
```

</details>

<details>
<summary>Scenario: the statement pal.h's _assert makes becomes ((void)0) at its first token, and the semicolon after it stays.</summary>

```gherkin
@test @proved @spotAssertStatementPlaces
Scenario: the statement pal.h's _assert makes becomes ((void)0) at its first token, and the semicolon after it stays.
  Given the tokens ( { __attribute__ ( ( annotate ( "pal-assert" , 1 ) ) ) { } } ) ;
  When  strippedPlan reads them
  Then  the plan is 0 and 17
```

</details>

<details>
<summary>Scenario: of those two entries, the statement's ends at its last ), where the caller puts ((void)0), and the semicolon's ends nowhere.</summary>

```gherkin
@test @proved @spotAssertStatementEnds
Scenario: of those two entries, the statement's ends at its last ), where the caller puts ((void)0), and the semicolon's ends nowhere.
  Given the same tokens
  When  statementEndAt reads at 0 and at 17
  Then  the ends are 16 and 0
```

</details>

<details>
<summary>Scenario: refuted: the assert statement missed</summary>

```gherkin
@test @refuted @refuteAssertStatementMissed
Scenario: refuted: the assert statement missed
  Given the same tokens
  When  statementEndAt reads at 0 and at 17
  Then  both would be 0, which Lean doesn't prove
```

</details>

<details>
<summary>Scenario: the statement pal.h's _ghost_stmt makes ends at its last ), as _assert's does.</summary>

```gherkin
@test @proved @spotGhostStatementEnds
Scenario: the statement pal.h's _ghost_stmt makes ends at its last ), as _assert's does.
  Given the tokens ( { __attribute__ ( ( annotate ( "pal-ghost-stmt" , 1 ) ) ) { } } ) ;
  When  statementEndAt reads at 0 and at 17
  Then  the ends are 16 and 0
```

</details>

<details>
<summary>Scenario: a statement-shaped block whose attribute holds another PAL annotation is no PAL statement: its attribute goes and the rest stays.</summary>

```gherkin
@test @proved @spotStatementShapedOtherAnnotation
Scenario: a statement-shaped block whose attribute holds another PAL annotation is no PAL statement: its attribute goes and the rest stays.
  Given the tokens ( { __attribute__ ( ( annotate ( "pal-requires" ) ) ) { } } ) ;
  When  strippedPlan reads them
  Then  the plan is 0, 1 and 11 to 15
```

</details>

<details>
<summary>Scenario: the __attribute spelling of a GNU attribute holding only a PAL annotation goes too.</summary>

```gherkin
@test @proved @spotShortAttributeSpellingGoes
Scenario: the __attribute spelling of a GNU attribute holding only a PAL annotation goes too.
  Given the tokens __attribute ( ( annotate ( "pal-requires" ) ) ) x
  When  strippedPlan reads them
  Then  the plan is 9: x
```

</details>

<details>
<summary>Scenario: a C23 attribute naming __clang__::annotate goes as clang::annotate does.</summary>

```gherkin
@test @proved @spotUnderscoredClangGoes
Scenario: a C23 attribute naming __clang__::annotate goes as clang::annotate does.
  Given the tokens [ [ __clang__ :: annotate ( "pal-type" ) ] ] int
  When  strippedPlan reads them
  Then  the plan is 10: int
```

</details>

<details>
<summary>Scenario: a C23 attribute mixing a PAL annotation with another attribute stays whole.</summary>

```gherkin
@test @proved @spotC23MixedAttributeStays
Scenario: a C23 attribute mixing a PAL annotation with another attribute stays whole.
  Given the tokens [ [ clang :: annotate ( "pal-type" ) , nodiscard ] ] int
  When  strippedPlan reads them
  Then  the plan is every index, 0 to 12
```

</details>

<details>
<summary>Scenario: a GNU attribute with an empty list holds no PAL annotation and stays.</summary>

```gherkin
@test @proved @spotEmptyAttributeStays
Scenario: a GNU attribute with an empty list holds no PAL annotation and stays.
  Given the tokens __attribute__ ( ( ) ) x
  When  strippedPlan reads them
  Then  the plan is every index, 0 to 5
```

</details>

<details>
<summary>Scenario: an empty stretch of tokens joins to no text.</summary>

```gherkin
@test @proved @spotJoinedTextsEmpty
Scenario: an empty stretch of tokens joins to no text.
  Given the one token a
  When  joinedTexts joins its tokens from 0 up to 0
  Then  the text is ""
```

</details>

<details>
<summary>Scenario: the PAL annotation rules give what their contracts say on strings and names outside ASCII, astral characters and lone surrogates included</summary>

```gherkin
@integration @passed
Scenario: the PAL annotation rules give what their contracts say on strings and names outside ASCII, astral characters and lone surrogates included
  Given annotations, anchor names and token lists holding astral characters and lone surrogates
  When  node --test runs pal-annotation-rules.test.ts
  Then  each rule gives what its contract says, read on JavaScript's UTF-16 text
```

</details>

<details>
<summary>Scenario: the PAL annotation rules scan 200,000 tokens and a 200,000-character name without growing the stack</summary>

```gherkin
@integration @passed
Scenario: the PAL annotation rules scan 200,000 tokens and a 200,000-character name without growing the stack
  Given 200,000 tokens and a 200,000-character name
  When  node --test runs pal-annotation-rules.test.ts
  Then  strippedPlan and anchorNameAt return, with no stack overflow
```

</details>

</details>

<details>
<summary>PAL's assert reads as C's assert exactly at a PAL assert token that an opening parenthesis follows</summary>

```mermaid
flowchart LR
  a["__pal_c_assert ( x )"] --> y["reads as assert ( x )"]
  b["x __pal_c_assert, the last token"] --> n["stays __pal_c_assert"]
```

**Caption:** __pal_c_assert reads as assert when an opening parenthesis follows it, and stays as it is at the end of the tokens.

**Formal spec**

[`pal-annotation-rules.ts:496-499`](https://github.com/githubnext/pdd-kit/blob/426f1f5c98e97019bd36a7620485ecef6ea79239/packages/core/src/backends/pulse-c/pal-annotation-rules.ts#L496-L499)

```typescript
export function palAssertAt(tokens: readonly PlainToken[], i: number): boolean {
  //@ type i nat
  // PAL's assert reads as C's assert exactly at a PAL assert token that an opening parenthesis follows
  //@ ensures \result <==> (textAt(tokens, i) === "__pal_c_assert" && textAt(tokens, i + 1) === "(")
```

**Tests**

<details>
<summary>Scenario: __pal_c_assert called reads as assert.</summary>

```gherkin
@test @proved @spotPalAssert
Scenario: __pal_c_assert called reads as assert.
  Given the tokens __pal_c_assert ( x )
  When  palAssertAt reads at 0
  Then  it reads as assert
```

</details>

<details>
<summary>Scenario: __pal_c_assert as the last token, never called, doesn't.</summary>

```gherkin
@test @proved @spotPalAssertNotCalled
Scenario: __pal_c_assert as the last token, never called, doesn't.
  Given the tokens x __pal_c_assert
  When  palAssertAt reads at 1
  Then  it doesn't read as assert
```

</details>

</details>

# Glossary

[Glossary](../../../../../glossary.md)
