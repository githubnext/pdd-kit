# Gobra annotations and proof patterns

Part of the [gobra](../SKILL.md) skill. Use this example to check that an ordinary Go test and its
proof exercise the same call. All four files belong to the existing `limiter` package.

## State the result in the caller's terms

In `limit.go`, name the result in the signature so the contract can refer to it. Put the plan's
invariant sentence above the clause it describes. An upper bound alone would also allow a function
that always returned the limit. The examples use `// @`, the form `gofmt` can give `//@` above a
function. Check the formatted files, not a pre-format copy.

```go
package limiter

// Amounts at or below the limit are unchanged.
// @ ensures amount <= limit ==> res == amount
// Larger amounts are capped at the limit.
// @ ensures amount > limit ==> res == limit
func Limit(amount, limit int) (res int) {
	if amount > limit {
		return limit
	}
	return amount
}
```

`requires` states facts and permissions the caller must supply. Don't exclude a case the function
must handle. An `ensures` clause states what follows on return. State any termination claim separately
and prove it with `decreases` measures for the function, loops and recursive calls as needed.

## Run the example the verifier checks

In `limit_spots_test.go`, a SPOT makes a concrete call with no precondition of its own. The checker
must derive its exact answer from the callee's contract. Keep `testing` out of this file.

```go
package limiter

// pdd_spot: an amount of 7 capped at 4 returns 4.
// @ ensures res == 4
func spotOverLimit() (res int) {
	return Limit(7, 4)
}
```

In `limit_test.go`, run that same function and check the returned value. Go ignores the `ensures`
comment. Merely calling the SPOT without checking its answer would miss a wrong result at runtime.

```go
package limiter

import "testing"

func TestOverLimit(t *testing.T) {
	if got := spotOverLimit(); got != 4 {
		t.Fatalf("got %d, want 4", got)
	}
}
```

In `limit_refute_uncapped.go`, keep the call but claim the wrong answer. Match the build tag to the
filename suffix. Leave a blank line before `package`.

```go
//go:build pdd_refute_uncapped

package limiter

// @ ensures res == 7
func refuted_uncapped() (res int) {
	return Limit(7, 4)
}
```

Run `pdd-kit tool gobra check limit.go` from this package, then check `limit_refute_uncapped.go`
separately with the same command. The first must pass. The second must fail at the false postcondition,
not at the call. Use `pdd-kit tool gobra report limit_refute_uncapped.go` to inspect the failure.
After implementation, run `pdd-kit tool gobra trust limit.go limit_spots_test.go`. The gate finds
the refuted file itself. Run `go test .` without the refutation tag.

## Permissions and arithmetic

For a method that updates a field, give it permission before reading the field, and return that
permission to its caller. This block annotation on a `Counter` with an `int` field `Value` uses
`old(c.Value)` for the value on entry. Leave a blank line after the block so `gofmt` doesn't
reformat its delimiters as documentation:

```go
/*@
requires acc(&c.Value) && c.Value < 1000
ensures acc(&c.Value) && c.Value == old(c.Value) + 1
@*/

func (c *Counter) Inc() {
	c.Value++
}
```

- `preserves P` requires and returns `P`. Preserving `acc(&c.Value)` returns permission, not the old
  value. A fraction such as `acc(&c.Value, 1/2)` allows a read, not a write.
- For a slice, `forall i int :: 0 <= i && i < len(s) ==> acc(&s[i])` grants write permission to each
  element. Carry the needed permissions and index bounds in `invariant` clauses above the loop.
- Bound intermediate expressions as well as the result. For `0 <= lo && lo <= hi`, use
  `lo + (hi-lo)/2` rather than `(lo+hi)/2`. Don't generalize that subtraction to arbitrary signed
  endpoints. Check narrowing conversions and increments against the actual target's bounds.
- Keep executable Go outside annotations. Put a proof-only declaration entirely inside an annotation
  or in `gobra_specs.gobra`. Prefix proof-only calls in annotations with `ghost`.
- In `gobra_specs.gobra`, write clauses directly; `//@` there would be a comment. Put `decreases` on
  its own line above a nonrecursive `pure func` helper. For recursion, supply a decreasing measure.
