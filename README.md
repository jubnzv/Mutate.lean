# Mutate.lean — mutation testing for Lean4
Checks that your theorems constrain your `def`s. It mutates `def`/`instance`/`abbrev` bodies, re-elaborates each mutant in-process, and classifies via the compiler.

The tool requires **Lean >=4.28**. It is supposed to always support the latest version of Lean, because internally it uses the Lean compiler frontend.

## Usage
Run it from the target project's `lake` dir:
```
cd <your-lean-project>
lake env lean --run /path/to/Mutate.lean/Mutate.lean [-v] [--disk] [--include-def P,..] [--exclude-def P,..] [--ops O,..] [--no-ops O,..] [--sample N] [--seed S] [--shard I/N] YourFile.lean [Killer.lean ..]
```

Output: one line per mutant `  <def>  <op>  <verdict>  <killer-theorem>`, then a summary `killed=.. survived=.. stillborn=..`. A clean run is `survived=0` (modulo provably-equivalent noise).
- **killed** — some theorem/`example` now fails to elaborate => that operator is constrained. Good. The name is the cheapest proof that fails, not the first one in the file.
- **stillborn** — the mutant is ill-typed. Skip.
- **survived** — everything still compiles with the mutated def => a coverage gap. Add an invariant.

### Options
`-v`/`--verbose` shows progress: site count, baseline time + ETA, `[i/N]`, running tally. Off by default. Mutants are judged by 4 workers in one process, so lines arrive as mutants finish; `i` is the site, the same in every run.

`--include-def P,..` / `--exclude-def P,..` mutate only defs whose name contains one of the substrings / skip those that do. Unset by default.

`--ops O,..` / `--no-ops O,..` mutate only these operator classes / skip them. Names: the operators from the swap table plus `lit`, `ident`, `flip`, `args`, `operands`, `body`, `odl`, `mnr`, `cbr`, `cbe`, `unary`. Unset by default.

`--sample N` `--seed S` mutate a deterministic random subset of N sites; the summary then says which sample it was. Off by default.

`--shard I/N` mutate only sites `i % N == I`, so N processes can run disjoint slices in parallel; concatenate their output. Off by default.

`--disk` writes each mutant over the target file and runs `lake build` on every module between the target and the killers, one module per call in import order, stopping at the first failure; the target is restored and rebuilt at the end. Without it, those modules are spliced into one source under the union of their imports, which breaks when a file's notations, `open`s or `private` names leak into another (e.g. an imported `syntax "this"` reserves `this` for every spliced module). A kill outside the target is reported as `<Module>:<line>`; a failed build with no Lean error position is `crashed` (e.g. an OOM-killed `lean`). Slower: every mutant rebuilds the path. Off by default.

## How a mutant is judged
The baseline is elaborated once, keeping the state before every command and what each command cost. A mutant then:
1. starts from the state before the command it mutates;
2. runs the rest with every tactic proof replaced by `sorry` -- this catches stillborn mutants and everything that is not a proof;
3. runs for real, cheapest first and stopping at the first failure, only the proofs whose statement or baseline proof term reaches the mutated definition.

A proof is deferred in step 2 only if sorrying it in the baseline leaves the same statements behind; a command that reads proof terms (`#print axioms` under `#guard_msgs`) keeps the proofs it names real.

Step 3 trusts the baseline proof term: a tactic that looks at the mutated definition without leaving it in the term (a failed `first` branch, an unused `simp` lemma with a hypothesis about it) is not re-run.

## Benchmark
`./bench.sh <rev> <project-dir> <target.lean> [killer.lean ..]` runs `Mutate.lean` of `<rev>` and of the working tree on the same 40-mutant sample, prints wall time and peak RSS of both, and fails when any mutant changes class.

## Use-cases
The main purpose of the tool is to **get extra feedback to LLMs writing specifications**.

This tool gives the model cheap, fast feedback, so the generated code is more complete before manual review. Example — proving some Move smart-contract properties:

![](./img/llm-screenshot.png)

It works great with small isolated spec files describing math algorithms.

For good-quality hand-written specs, the tool generates mostly noise, while it is still capable of highlighting some specification gaps or dead code; here is [an example finding](https://github.com/Verified-zkEVM/CompPoly/issues/248).

## Acknowledgments
* [MutDafny](https://github.com/MutDafny/mutdafny) -- ported their `odl`, `mnr`, `cbr`, `cbe`, `unary` mutations and the `++`/`∘` swap in `operands`
