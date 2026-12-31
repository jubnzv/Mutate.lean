# Development

## Benchmark
`./scripts/bench.sh <rev> <project-dir> <target.lean> [killer.lean ..]` runs `Mutate.lean` from `<rev>` and from the working tree on the same 40-mutant sample, prints the wall time and peak RSS of both, and fails when any mutant changes class or cannot be accounted for.
