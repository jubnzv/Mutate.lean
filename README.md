# Sanity.lean
Sanity.lean is a set of tools and agent skills that help write better Lean4 specifications and find bugs in them.

### Use cases
1. **Feedback for LLMs writing proofs** – cheap deterministic gates name what the theorems leave open, and a skill closes those findings.
2. **Finding bugs** – the tools and the audit skills show what the proofs don't cover. Those gaps often hide completeness bugs in the spec, and sometimes bugs in the implementation it models.

## Contents

### Tools

| Tool | Description | Usage |
|---|---|---|
| [Mutate.lean](./src/Mutate.lean) | Mutation testing tool. It checks that your theorems constrain your `def`s. It mutates `def`/`instance`/`abbrev` bodies, re-elaborates each mutant in memory without rebuilding the project, and classifies it via the compiler. | [docs/mutate.md](./docs/mutate.md) |
| [MutateSpec.lean](./src/MutateSpec.lean) | Does the same as `Mutate.lean`, but mutates theorem statements to challenge their strength. | [docs/mutate-spec.md](./docs/mutate-spec.md) |
| [Unused.lean](./src/Unused.lean) | Flags functions whose arguments the theorems never use or whose result they never constrain. | [docs/unused.md](./docs/unused.md) |
| [Vacuity.lean](./src/Vacuity.lean) | Finds theorems whose hypotheses contradict each other, so they prove nothing. | [docs/vacuity.md](./docs/vacuity.md) |
| [Boundary.lean](./src/Boundary.lean) | Reports proof boundaries: axioms, code the kernel does not check (`partial`, `opaque`, `extern`), functions no theorem mentions, and modules that are never imported or built. | [docs/boundary.md](./docs/boundary.md) |
| [PinValidate.lean](./src/PinValidate.lean) | Deterministic gate for the [pin](#agent-skills) skill. | [docs/pin.md](./docs/pin.md#gate) |

### Agent skills

| Skill | Description | Usage |
|---|---|---|
| [pin](./skills/pin/SKILL.md) | Closes the findings of `Mutate.lean`, `MutateSpec.lean` and `Unused.lean`. It reads their output and writes a pin for each finding: a proved theorem about concrete values, with the expected value taken from a source outside the code. | [docs/pin.md](./docs/pin.md) |
| [trust](./skills/trust/SKILL.md) | Trust audit. It lists what the proofs of a project do not cover, who could violate each assumption and how it is checked today, and compares that with what the project claims. It starts from the output of `Boundary.lean`. | [docs/trust.md](./docs/trust.md) |
| [replay](./skills/replay/SKILL.md) | Replay of known bugs. It asks whether a specification would have caught them: each becomes a small bad implementation, input or model, and a proved theorem says whether the unchanged specification accepts it. | [docs/replay.md](./docs/replay.md) |

## Acknowledgments
* [MutDafny](https://github.com/MutDafny/mutdafny) – ported their `odl`, `mnr`, `cbr`, `cbe`, `unary` mutations and the `++`/`∘` swap in `operands`
* [IronSpec: Increasing the Reliability of Formal Specifications](https://dl.acm.org/doi/10.5555/3691938.3691985) – `Unused.lean` follows its sanity checker
