---
name: pin
description: Tests a Lean 4 specification or model against its intent with pins, small proved theorems about concrete inputs and outputs, delivered as Pin.lean. Use when asked to act on Mutate.lean, MutateSpec.lean or Unused.lean output.
---

# Pins

A pin is a proved theorem about concrete values that fixes one fact about a definition: an input it accepts, one it rejects, a value it computes. The request comes with output of `Mutate.lean`, `MutateSpec.lean` or `Unused.lean`. Close its findings with pins in `Pin.lean`, and only those. The caller chooses what the tools look at, runs them, and reruns them on your result: do not run them yourself.

## Findings

The output is text lines or `--json` records: the words below are in both.

**`Mutate.lean`**, `survived`: with `new` in place of `old` in the definition, every theorem still holds. Find an input on which the two differ and pin the value the intent gives there. If the intent gives the value of `new`, the original is wrong: `pin_cex_`. If no input tells them apart, the mutant is equivalent: no theorem.

**`MutateSpec.lean`**, `survived`: the theorem also holds with `new` in place of `old`, a stronger statement, so it leaves room that the code does not use. Pin what the code does at a concrete point of that room. A `refuted` line is not a finding, but its counterexample is a ready input on that boundary.

**`Unused.lean`**
- `ARG argument x ignored`: the predicate has the same truth value for every `x`. Take two values of `x` of which the intent allows only one, and prove the predicate for both: `pin_cex_`.
- `HIGH`, `MED`, `LOW`: the theorems of the project also hold for a function that returns something else, leaves a field free or ignores an input. Pin the function on inputs that differ in what the line names.

Every other line (`killed`, `stillborn`, `crashed`, `UNK`) is not a finding.

## Steps

For each finding:
1. **Case.** A concrete input, chosen as above, and the value or verdict that a source gives for it. A source is outside the code under test: a comment or the docs, the standard being modelled, a run of the reference implementation. What the definitions return, another definition of the project and what merely seems sensible are not sources: a theorem built on them repeats the code and keeps its bugs. Without a source there is no theorem and the finding is undecided. Do not shape the inputs or the helpers so that a disagreement goes unseen.
2. **Theorem.** In `Pin.lean` at the root of the project, unless the user names another place; add to it if it exists. It holds imports, theorems, and the definitions they need. No other file changes.
   - The definitions agree with the source: `pin_…`, stating what the intent requires.
   - They disagree: `pin_cex_…`, stating what the definitions do. It stays a finding when the behaviour looks deliberate, or when another definition of the project does the same: put your doubt in the report.

   `native_decide` is fine; it is the one tactic that gets through a definition whose body the module system hides, where `decide` and `rfl` get stuck.

Then:
3. **Gate.** `lake env lean --run <root>/src/PinValidate.lean Pin.lean` from the root of the project must print `ok`. It rejects an error, a theorem not named `pin_…`, an `example`, a `sorry` and an axiom. `<root>` is two directories above this file, by its real path when the skill is installed through a symlink.
4. **Report.** Every finding with its end: the theorems that pin it, a `pin_cex_` with its source, equivalent, or undecided.
