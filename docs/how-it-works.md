# How Mutate.lean works

## How a mutant is judged
The baseline is elaborated once, keeping the state before every command and the cost of each command. A mutant then:
1. starts from the state before the command it mutates;
2. runs the rest with every tactic proof replaced by `sorry` -- this catches stillborn mutants and everything that is not a proof;
3. runs for real only the proofs that can notice the mutant, cheapest first, stopping at the first failure.

## Which proofs are deferred
A proof is deferred in step 2 only if sorrying it in the baseline leaves the same statements behind, no definition mentions it in its value, and nothing it stops defining (a `let rec` inside the proof) is used later. A command that reads proof terms (`#print axioms` under `#guard_msgs`) keeps the proofs it names real.

## Which proofs are re-run
A deferred proof is run for real in step 3 when one of these holds:
- its statement or its baseline proof term reaches the mutated definition;
- it writes an identifier that can name something the mutant reaches: some component of the identifier equals the last component of such a constant, as `open` and field notation shorten names. This covers what a branch tried and dropped: a failed `first` alternative, a `try`, an unused `simp [foo]`;
- it contains `fail_if_success` or `success_if_fail_with_msg`: what the failing tactic tried is written nowhere;
- it is an `example`, which leaves no constant to follow.

A mutant that reaches a coercion instance, a match pattern, a macro, or an elaborator makes every later proof run: the elaborator inlines or executes those, so their users keep no trace of them. So does a command that defines one of those and writes such an identifier or `fail_if_success`.

## Spliced files
In default mode there is one source per killer that no other killer imports: the target, then the files between it and that killer. A source imports what its own files import. Sources with the same imports share one environment and one elaboration of the target; every other set of imports costs one more of each, in the baseline and for every mutant that gets that far. Before the first command of each file the state is switched to that file: its own main module (`private` names carry it), whether it is a `module` (only a `module` reaches the private names of an `import all`), an empty index of declared names (Lean's refuses a second declaration that differs only in being private to another file), a fresh scope (no namespace, `open`, `variable` or option of the file before), the scoped extensions back to what is global, the tokens its own imports give it (the builtin ones, those of the modules its imports load and of the spliced files among them), and no matcher or auxiliary lemma to reuse (Lean makes one for equal `match`es or statements of a module, so each file gets a `match_1` and a `_proof_1` of its own). A mutant forks from the state kept before its command, so it gets the same switch. When a spliced file does `import all` of another one, the switch leaves out the main module and the index of declared names: only a shared main module reaches those private names.

The files of a source are in import order. Lean refuses a private name when a public one is already there, also when the file with the private name does not import the other, but accepts the public name after the private one. So when the baseline fails on such a pair, the file with the private name moves before the other, together with what it imports, and the baseline is elaborated again from the first file that moved. This repeats until no such pair is left. Mutants run in the order the baseline ends with.

## Isolation
In default mode the tool starts itself again as a worker and only watches it through a journal file. A mutant in flight for more than 10 times the baseline plus 30 s gets the worker killed and is reported `crashed`; so is the mutant in flight when the worker dies. When several were in flight, each is run again alone to find the one. The worker is restarted for the rest. Under `--disk` the tool runs in a child of itself too. The child gets a 256 MB stack through `sh`: Lean 4.31 overflows the default 8 MB on a large `match`. Without `/proc/self/cmdline` or `sh` the run stays in one process, unprotected.

## Info trees and linters
Info trees and linters are off unless the source uses `#guard_msgs` or `warningAsError`, the two ways a warning can become a verdict.

## Limitations
Re-running trusts the baseline proof term and the names a proof writes. It misses a proof that depends on the mutated definition only through something found implicitly in a branch that fails in the baseline and is not under `fail_if_success` (an instance, a `@[simp]` lemma or a coercion inside a failed `first` alternative), a name built at run time in an `elab`, and a definition that computes through a proof more than one theorem deep.

Mutation sites are taken from the commands as the baseline elaboration parsed them, each with the syntax declared before it. Under `--disk` the tool still elaborates the target once for that, to the end of the file whatever fails: a command that declares syntax and fails there (it may need an option from the lakefile) leaves the defs that use that syntax without mutants.
