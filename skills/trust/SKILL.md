---
name: trust
description: Lists what the proofs of a Lean 4 project do not cover and checks whether the project claims more than it proves, delivered as Trust.md. Use when asked what a proof trusts, assumes or leaves out, whether a "verified" claim holds, to audit axioms, FFI, parsers, build targets and CI of a verified project, or to act on Boundary.lean output. To test definitions on concrete values use pin, to replay known bugs against a spec use replay.
---

# Trust

Find what stands between the theorems and the claims of the project. Read the claims before the code: README, docs, module headers, the doc comments of definitions and of the top theorems. Write the commit of the project at the top of `Trust.md` and compare it again before the final message: a row can go stale while you work.

## Rows

A row is one assumption that no theorem discharges: what is assumed, who could violate it, what breaks then, checked by. `checked by` is a proof, a test, a review or `nothing`: name the file or the CI step. A test counts only if something runs it, and only for what it compares.

1. Run `lake env lean --run <root>/src/Boundary.lean` from the root of the built project, once, into a file outside of it. `<root>` is two directories above this file, by its real path when the skill is installed through a symlink. It takes up to 5 GB of memory. `<root>/docs/boundary.md` explains the lines.
2. Group its lines into rows by what is assumed, not one row per line. A definition that a theorem merely mentions is not covered: read what the theorem says about it. Leave out the modules that git does not track, but a check that exists only in them is a row.
3. Add what the tool cannot see: parsers and printers, the FFI and the code on its other side, the default build targets against the `ROOT` lines, what each CI step builds and checks, the scripts that guard the proofs, assumptions stated in comments and docs. When the code has several entry points, compare them: a check that one makes and another skips is a row.
4. Compare the hypotheses and the fixed parameters of the top theorems with the inputs that the project ships: count those that the theorem does not apply to, or say that it ships none.
5. When a definition transcribes a standard or a reference implementation, the transcription is a row: compare its tables (opcodes, costs, lengths) with the source entry by entry, and name the revision of the source.
6. For each `axiom`, `opaque`, `partial`, `@[extern]`, `@[implemented_by]` and assumed lemma: name a wrong implementation that satisfies its contract, or say that there is none. The contract of a `partial` function is its type: nothing about its value or its termination is proved.

## Claims

Quote each claim with its file and line, and name the theorem that carries it. Read the statement, not the name, and look up every theorem and file that the docs name: some do not exist. It is a finding when the claim is false, when it needs a row checked by `nothing`, or when the default build or the CI skips the theorem. A claim that holds but that no theorem carries is not a finding: prove it in `Trust.lean` if that is cheap and list it as true but unproved.

A finding needs a source for what should hold: the claim, the standard, the reference implementation. What merely seems sensible is not one. A gap that the docs admit is a row and not a finding, unless another claim contradicts it.

## Attacks

Attack the rows checked by `nothing` that a claim rests on. No fuzzing, no builds.
- Both sides run in Lean: prove a theorem about concrete inputs, one or a table of boundary values. A parser accepts what its source rejects, a printer and a parser do not round-trip, compiled code differs from its logical body. Go through the public entry point: `native_decide` also evaluates the `partial` and private code behind it.
- A guard script: if it lists theorems, compare the list with the top theorems. Then plant in a scratch copy outside the project what its patterns miss, not the word they name: a modifier in front of `axiom`, an axiom with a new name, `decide +native`, `sorryAx`, `@[implemented_by]`, a private theorem. Run only the check in question; compiling the one planted file is not a build.
- A binary that is already built: a handful of hand-written inputs, each under `timeout`.

An attack that does not succeed after a few attempts leaves the row as it was: write down what was tried. One that proves the claim instead changes `checked by` to its `trust_…` theorem, with the note that nothing in the project runs it.

## Deliverable

`Trust.md` at the root of the project, unless the user names another place: the table of rows, then the claims with their theorems, then one line for each of timing, termination, completeness, resource use and malformed input: covered by which theorem, or not covered.

`Trust.lean` next to it if an attack gave facts in Lean:
- Imports, definitions, theorems. Every theorem is named `trust_…`. One that shows a boundary doing what its source forbids is named `trust_cex_…`.
- No `sorry` and no declared axioms. `native_decide` is fine.
- `lake env lean Trust.lean` prints no errors.

No other file changes. Finish with the findings, each with its row and its source, then the rows checked by `nothing` that no claim rests on, then what was not looked at.
