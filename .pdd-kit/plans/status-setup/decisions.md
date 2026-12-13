# Intent review

**Matches my intent.** The maintainer confirmed the following scope for [#639](https://github.com/githubnext/pdd-kit/pull/639).

A status line belongs to the profile that accepted the offer. Setup preserves other profiles. Uninstall restores only the matching setting.

## Limits

The bounded model covers one agent, two profiles, two offers and one restore. The follow-ups in [issue 645](https://github.com/githubnext/pdd-kit/issues/645) are part of this plan now: setup refuses a dangling settings link, writes no Copilot command for a path with `%`, and renews its own line for another PDD Kit command. The maintainer confirmed that setup renews its own line for another PDD Kit command without asking again, since the person agreed when setup first wrote it, and that `--status-line no` still prevents it.
