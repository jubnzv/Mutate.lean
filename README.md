# Mutate.lean
Mutate.lean is a mutation testing tool for Lean4. It checks that your theorems constrain your `def`s. It mutates `def`/`instance`/`abbrev` bodies, re-elaborates each mutant in memory without rebuilding the project, and classifies it via the compiler.

## Use cases
1. **Feedback for LLMs writing proofs** – a cheap deterministic gate that forces the model to cover all the structural properties.
2. **Finding bugs** – surviving mutants show what the proofs don't cover. Those gaps often hide completeness bugs in the spec, and sometimes bugs in the implementation it models.

## Usage
The tool is built on the Lean compiler frontend, so it tracks the latest Lean release. Versions older than [lean-toolchain](./lean-toolchain) may not work.

Clone the repo and run the tool from your project's Lake directory:
```
cd <your-lean-project>
lake env lean --run /path/to/Mutate.lean/Mutate.lean [<options>] YourFile.lean [Killer.lean ..]
```

See [docs/usage.md](./docs/usage.md) for options and scenarios.

## Acknowledgments
* [MutDafny](https://github.com/MutDafny/mutdafny) -- ported their `odl`, `mnr`, `cbr`, `cbe`, `unary` mutations and the `++`/`∘` swap in `operands`
