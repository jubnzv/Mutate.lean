# How Mutate.lean works

## How a mutant is judged
The baseline is elaborated once, keeping the state before every command and the cost of each command. A mutant then:
1. starts from the state before the command it mutates;
2. runs the rest with every tactic proof replaced by `sorry` -- this catches stillborn mutants and everything that is not a proof;
3. runs for real only the proofs whose statement or baseline proof term reaches the mutated definition, cheapest first, stopping at the first failure.

## Which proofs are deferred
A proof is deferred in step 2 only if sorrying it in the baseline leaves the same statements behind, no definition mentions it in its value, and nothing it stops defining (a `let rec` inside the proof) is used later. A command that reads proof terms (`#print axioms` under `#guard_msgs`) keeps the proofs it names real.

A mutant that reaches a coercion instance, a match pattern, a macro, or an elaborator makes every later proof run: the elaborator inlines or executes those, so their users keep no trace of them.

## Info trees and linters
Info trees and linters are off unless the source uses `#guard_msgs` or `warningAsError`, the two ways a warning can become a verdict.

## Limitations
Step 3 trusts the baseline proof term. It misses a tactic that looks at the mutated definition without leaving it in the term (`fail_if_success`, a failed `first` branch, an unused `simp` lemma with a hypothesis about it), and a definition that computes through a proof more than one theorem deep.

