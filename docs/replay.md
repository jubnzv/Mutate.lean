# Replay skill

A Claude Code skill that checks whether a specification would have caught the bugs that are already known, in `Bad.lean`.

## Install
```
ln -s /path/to/Sanity.lean/skills/replay ~/.claude/skills/replay
```
`.claude/skills` of a project works too.

## Use
From the root of a built project:
1. `/replay Foo/Spec.lean`. The agent collects known bugs from the fix commits, the issues, the errata of the standard, similar products and the reference implementation, adds generic ones (an effect dropped, everything accepted, the input ignored) and writes `Bad.lean` at the root of the project. It changes no other file. Name the issue tracker or the standard in the prompt when the project does not.
2. Change the specification for the `bad_cex_…` that matter. Such a theorem then no longer compiles: replace it with its negation, `bad_…`, and keep that. When the specification is a set of theorems, `Bad.lean` holds a copy of their statements in a structure: change the copy too.

## Result
- `bad_cex_…` states that the whole specification accepts a known-bad thing. This is the finding, also when the docs of the project admit the gap.
- `bad_…` states that the specification rejects one. It no longer compiles when a later change lets the bug back in.
- `bad_…_symptom` states that the bad thing really shows the bug.
- No `sorry`, no declared axioms (`native_decide` is used), and `lake env lean Bad.lean` prints no errors.

The final message lists the accepted bad things with their sources, then the rejected ones, then the undecided ones: no source, no proof either way, or outside the model. A known bug that passes for the same reason as a generic one is listed under its theorem.
