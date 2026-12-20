# Usage

## Output
The output is one line per mutant, `  <def>  <replacement>  <verdict>  <killer>` (`  <def>  -> <replacement>  survived` for a survivor), then a summary, `killed=.. survived=.. stillborn=..`. A clean run is `survived=0` (modulo provably-equivalent noise).
- **killed** — some theorem/`example` now fails to elaborate => that operator is constrained. Good. The killer is the cheapest proof that fails, not the first one in the file.
- **stillborn** — the mutant is ill-typed. Skip.
- **survived** — everything still compiles with the mutated def => a coverage gap. Add an invariant.

The last column is the name of the command that fails. A command without a name (`example`, `#guard`, an anonymous `instance`) is shown as `<Module>:<line>`, where `<line>` is the line of its first error in the original file.

### JSON
With `--json` stdout carries one JSON object per mutant, one per line, as mutants finish. The summary and the `-v` progress go to stderr. Pretty-printed, with the keys reordered:
```json
{
  "file": "Foo/Bar.lean",
  "line": 42, "col": 7, "endLine": 42, "endCol": 25,
  "def": "f", "op": "cbe",
  "old": "if a then b else c", "new": "(b)",
  "verdict": "killed",
  "killer": {"name": "f_spec", "file": "Foo/Spec.lean", "line": 9}
}
```
- `line`/`col` to `endLine`/`endCol` is the mutated range in the original file: lines from 1, columns from 0 in codepoints, the end is exclusive. `old` is the text in that range, `new` replaces it; both are complete, newlines included. CRLF is read as LF.
- `file`, the range, `op` and `new` together identify a mutant, also across `--shard` runs.
- `op` is the operator class, as in `--ops`.
- `def` is `null` for an anonymous `instance`.
- `verdict` is `killed`, `survived`, `stillborn` or `crashed`.
- `killer` is `null` for `survived` and `stillborn`. `line` is the line of the first error. `name` is `null` for a command without a name, and for a kill outside the target under `--disk`. For `crashed` only `file` is known, if anything. The killer can change between runs when several proofs catch the mutant at about the same cost, the verdict does not.

The target's own code runs while it is elaborated and may print to the same stdout (an `IO.println` in an `elab`, a child process), so filter the records out instead of parsing the stream as is:
```
jq -cR 'fromjson? | objects | select(.verdict)'
```
A run is complete if it exits with 0; the number of records then equals the sum of the summary.

## Options
- `-v`/`--verbose` shows progress: the site count, the baseline time, the number of deferred proofs, `[i/N]`, and a running tally with a measured ETA. Off by default. Mutants are judged by 4 workers in one process, so lines arrive as mutants finish; `i` is the site, the same in every run.
- `--json` prints the verdicts as JSON lines, see [JSON](#json). Off by default.
- `--include-def P,..` / `--exclude-def P,..` mutate only defs whose names contain one of the substrings / skip such defs. Unset by default.
- `--ops O,..` / `--no-ops O,..` mutate only these operator classes / skip them. Names: the operators from the swap table plus `lit`, `ident`, `flip`, `args`, `operands`, `body`, `odl`, `mnr`, `cbr`, `cbe`, `unary`. Unset by default.
- `--sample N` and `--seed S` mutate a deterministic random subset of N sites; the summary then says which sample it was. Off by default.
- `--shard I/N` mutates only sites `i % N == I`, so N processes can run disjoint slices in parallel; concatenate their output. Off by default.
- `--disk` writes each mutant over the target file and runs `lake build` on every module between the target and the killers, one module per call in import order, stopping at the first failure; the target is restored and rebuilt at the end. Without it, those modules are spliced into one source under the union of their imports (the result is itself a `module`, with the `public`/`meta`/`all` import modifiers kept, when every spliced file is one), so a declaration hidden from another module in the real build is visible in the splice; this breaks when a file's notations, `open`s or `private` names leak into another (e.g. an imported `syntax "this"` reserves `this` for every spliced module). A kill outside the target is reported as `<Module>:<line>`; a failed build with no Lean error position is `crashed` (e.g. an OOM-killed `lean`). Slower: every mutant rebuilds the path. Off by default.

## Running with live results
If you're asked to execute the mutation testing NOT in background: start it with Bash `run_in_background` from the target project, then watch the log with Monitor (stdout is flushed per line, so every verdict is an event):
```
cd <project> && lake env lean --run /path/to/Mutate.lean -v File.lean > <log> 2>&1
tail -n +1 -f <log> | grep --line-buffered -E 'killed|survived|stillborn|error|baseline'
```

With `--json`, keep stderr in a file of its own and watch the records, e.g. only the survivors:
```
cd <project> && lake env lean --run /path/to/Mutate.lean -v --json File.lean > <out> 2> <log>
tail -n +1 -f <out> | jq --unbuffered -cR 'fromjson? | objects | select(.verdict == "survived")'
```
