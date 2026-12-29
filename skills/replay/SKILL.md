---
name: replay
description: Tests a Lean 4 specification against bugs that are already known, by building a small bad implementation, input or model for each and proving that the unchanged specification accepts or rejects it, delivered as Bad.lean. Use when asked whether a spec, correctness theorem or predicate would have caught a bug, how strong or complete a spec is, or to replay past bugs, issues or errata against it.
---

# Replay

For each known bug, build the smallest bad thing that shows it and prove whether the specification the user names accepts it.

## Known bugs

Collect them from the fix commits and issues of the project, the errata of the standard it models, bugs of similar products, and runs of the reference implementation. Each needs a source outside the code under test. Comments and docs count, what the definitions do or what merely seems wrong does not: a case without a source gets no theorem and is listed as undecided. Read the comments of an issue too, they often correct it.

Write down the observable symptom of each. A bug that was fixed in one definition is replayed against every other definition of the project that models the same thing.

Add the generic bad things that fit the type of the specification: drops an effect, repeats an effect, reports success without acting, accepts everything, rejects everything, ignores its input. Their source is the stated purpose of the specification or of what it specifies: leave out one that this purpose allows. Do these first. When one is accepted, a known bug that passes for the same reason adds nothing: list it under that theorem and spend the proofs on the bugs that an existing theorem is about.

## Bad things

A bad thing is a Lean definition: an implementation, an input or a model. Prove that it shows the symptom, in a theorem `bad_…_symptom`. If the model of the project cannot express the symptom, define the missing part in `Bad.lean` and state the symptom against that; if the specification does not mention that part either, the case is undecided, outside the model. If the symptom is a property that gets lost, prove also that the good original has it.

Then state the specification about the bad thing, by name and unchanged, with no hypothesis added, and prove it or its negation. When the specification is a set of theorems about fixed definitions and not one predicate, collect their statements in a structure over the definition under test, and prove that the original meets it with the theorems of the project, by name. Put the bad thing at every place where a statement names that definition, also on the right-hand side of an equivalence. Take the statements as they are now, also when a fix commit changed one:
- Accepted, `bad_cex_…`: the whole specification holds of it, not one conjunct or one definition: the statement of the top theorem for an implementation, the top predicate for an input or a run. When the statement quantifies over all inputs, let the bad thing be wrong on one input and harmless on the others. This is a finding even if the docs admit the gap: say so in the report.
- Rejected, `bad_…`: one refuted conjunct is enough. Keep it as a regression theorem.
- Neither proof closes after a few attempts: undecided. Do not change the bad thing or the statement until one does.

## Deliverable

`Bad.lean` at the root of the project, unless the user names another place:
- Imports, the bad definitions, and theorems. No other file changes.
- Every theorem is named `bad_…`. One that shows the specification accepting a known-bad thing is named `bad_cex_…`. Helper lemmas are `private`.
- No `sorry` and no declared axioms. `native_decide` is fine.
- `lake env lean Bad.lean` prints no errors.

Finish with the accepted bad things, each with its theorem and its source, then the rejected ones, then the undecided ones, or say that there are none.
