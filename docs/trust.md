# Trust skill

A Claude Code skill that lists what the proofs of a project do not cover and compares that with what the project claims, in `Trust.md`.

## Install
```
ln -s /path/to/Sanity.lean/skills/trust ~/.claude/skills/trust
```
`.claude/skills` of a project works too. Do not copy the directory: the skill finds `src/Boundary.lean` through the symlink.

## Use
From the root of a built project:
1. `/trust`, or `/trust the FFI and the JSON parser` for a part of the project. The agent runs [Boundary.lean](./boundary.md) (up to 5 GB of memory), adds what the tool cannot see (parsers, the FFI, build targets, the CI, guard scripts, assumptions in comments), maps the claims of the docs to theorems and attacks the unchecked rows that a claim rests on. It writes `Trust.md` and changes no other file.
2. For each finding either prove the claim, add the check, or correct the claim. A `trust_cex_…` that no longer compiles after the fix is replaced with its negation, `trust_…`.

## Result
`Trust.md`, at the root of the project, names the commit it describes and holds:
- The rows: what is assumed, who can violate it, what breaks, checked by a proof, a test, a review or `nothing`.
- The claims, quoted with file and line, each with the theorem that carries it or with none.
- One line for each of timing, termination, completeness, resource use and malformed input: covered or not.

A claim is a finding when it is false, when it needs a row checked by `nothing`, or when the default build or the CI skips its theorem. An unchecked row by itself is not, nor is a gap that the docs admit and no claim contradicts.

`Trust.lean` is there only when an attack gave facts in Lean:
- `trust_cex_…` states that a boundary does what its source forbids. This is a finding.
- `trust_…` proves that a claim or a boundary holds where no theorem of the project does.
- No `sorry`, no declared axioms (`native_decide` is used), and `lake env lean Trust.lean` prints no errors.

The final message lists the findings with their sources, then the unchecked rows that no claim rests on, then what was not looked at.
