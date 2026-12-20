# Mutate.lean
Mutate.lean is a mutation testing tool for Lean4. It checks that your theorems constrain your `def`s. It mutates `def`/`instance`/`abbrev` bodies, re-elaborates each mutant in-process, and classifies it via the compiler.

## Use cases
1. **Feedback for LLMs writing proofs** – a cheap deterministic gate that forces the model to cover all the structural properties.
2. **Finding bugs** – surviving mutants show what the proofs don't cover. Those gaps often hide completeness bugs in the spec, and sometimes bugs in the implementation it models.

## Usage
The tool requires **Lean >=4.28**. It is supposed to always support the latest version of Lean because it internally uses the Lean compiler frontend.

Clone the repo and run it from the target project's `lake` dir:
```
cd <your-lean-project>
lake env lean --run /path/to/Mutate.lean/Mutate.lean [<options>] YourFile.lean [Killer.lean ..]
```

See options and usage scenarios in [docs/usage.md](./docs/usage.md).

## Acknowledgments
* [MutDafny](https://github.com/MutDafny/mutdafny) -- ported their `odl`, `mnr`, `cbr`, `cbe`, `unary` mutations and the `++`/`∘` swap in `operands`
