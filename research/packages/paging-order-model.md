# AstGrepPaging: implementation correspondence

[Module](__research__.md) · [Executable transitions](../../models/tla/AstGrepPaging/AstGrepPaging.tla) · [Properties](../../models/tla/AstGrepPaging/AstGrepPagingSpec.tla)

A sequence of keys represents an ordered result set. Each accepted skip extends the displayed prefix. File, pattern or root changes invalidate the fixed-set assumption.

## Trace evidence

The paging integration test follows the cursor over real search results. There is no TLC replay harness for this model. Treat correspondence beyond the observed pages as an assumption.

## Operations

- [`ast_grep`](core/tools/ast-grep/ast-grep.md#proof-strategy)
- [`astGrep`](natives/ast/ast-grep.md#proof-strategy)
