# `resources/read`: evidence and limits

[Module](__research__.md) · [Plan](../../../../../plans/packages/core/mcp/server/resources-read.md) · [Invariants](../../../../../plans/packages/core/mcp/server/resources-read.md#invariants)

[Current implementation](../../../../../packages/core/src/mcp/server.ts) · [`readResource` at the reference revision](https://github.com/githubnext/pdd-kit/blob/65714b3bb140feac8076adb4d2b22cd8c48404f5/packages/core/src/mcp/server.ts#L255)

## Evidence

The resource handler distinguishes its own URI from other requests before constructing a footer.

## Proof strategy

Interleave a roots withdrawal with a footer read. Compare its last permission check with the workspace tool.

This is a proposed test strategy. The boundary example is not a proof for other inputs.

**Trust boundary:** Use the thread location only under the active project permissions.

[McpProgress correspondence](status-permissions-model.md) · [PDD Kit terms](../../../../../plans/glossary.md)

Related operations: [`pdd_status`](pdd-status.md).
