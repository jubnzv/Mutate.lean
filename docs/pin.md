# Pin skill

A Claude Code skill that closes the findings of [Mutate.lean](./mutate.md), [MutateSpec.lean](./mutate-spec.md) and [Unused.lean](./unused.md) with pins: proved theorems about concrete values, in `Pin.lean`.

## Install
```
ln -s /path/to/Sanity.lean/skills/pin ~/.claude/skills/pin
```
`.claude/skills` of a project works too. Do not copy the directory: the skill finds `src/PinValidate.lean` through the symlink.

## Use
From the root of a built project:
1. Run a tool and keep what it prints:
   ```
   lake env lean --run /path/to/Sanity.lean/src/Unused.lean --json Foo/Bar.lean
   lake env lean --run /path/to/Sanity.lean/src/MutateSpec.lean --json Foo/Thm.lean
   lake env lean --run /path/to/Sanity.lean/src/Mutate.lean --json --include-def f,g Foo/Bar.lean
   ```
   Without `--json` a line of `Mutate.lean` has neither the place nor the replaced text.
2. `/pin` with that output, pasted or as a file. The agent writes `Pin.lean` at the root of the project, or adds to it. It changes no other file and does not run the three tools.
3. Run the same `Mutate.lean` or `Unused.lean` command with `Pin.lean` after the other files, so that its theorems count. Repeat 2 and 3 until what is left is equivalent or undecided.

Pins do not remove an `ARG` finding of `Unused.lean` or a survivor of `MutateSpec.lean`: only a change of the predicate or of the theorem does. The pins of such a survivor record what the code does where the theorem is silent.

## Result
- `pin_…` states a fact that the intent requires.
- `pin_cex_…` states what the code does where it disagrees with a source. This is the finding, also when the behaviour looks deliberate: the agent puts its doubt in the final message.
- Every expected value has a source outside the code: a comment, the docs, the standard, a run of the reference implementation. A `pin_cex_` is only as good as its source: check it.
- The final message gives the end of every finding: the theorems that pin it, a `pin_cex_` with its source, equivalent (no input tells the mutant from the original), or undecided (no source, so no theorem).

## Gate
The agent runs it before it finishes:
```
lake env lean --run /path/to/Sanity.lean/src/PinValidate.lean Pin.lean
```
It elaborates the file and prints `ok: N theorems, M pin_cex_` with exit code 0, or one line `Pin.lean:LINE: what` per violation with exit code 1:
- an error of the file,
- a theorem whose name does not start with `pin_`, or an `example`,
- a `sorry` or an axiom under any theorem or definition of the file, or an `axiom` of its own. `propext`, `Classical.choice`, `Quot.sound` and what `native_decide` leaves are allowed,
- `implemented_by` or `extern` on a definition of the file, or `debug.skipKernelTC` set anywhere in it: with these `native_decide` and `decide +kernel` prove false statements,
- a declaration that the kernel rejects when it is checked again after elaboration: a `run_cmd` can add one with the kernel check off and no `set_option` to see,
- no theorem at all.

It does not check that a theorem states the intent: that is still yours to read.
