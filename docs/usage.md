# Usage

## Output
The output is one line per mutant, `  <def>  <replacement>  <verdict>  <killer>` (`  <def>  -> <replacement>  survived` for a survivor), then a summary, `killed=.. survived=.. stillborn=..`, with `crashed=..` added when there is one. A clean run is `survived=0` (modulo provably-equivalent noise).
- **killed** — some theorem/`example` now fails to elaborate => that operator is constrained. Good. The killer is the cheapest proof that fails, not the first one in the file.
- **stillborn** — the mutant does not parse or is ill-typed. Skip.
- **survived** — everything still compiles with the mutated def => a coverage gap. Add an invariant.
- **crashed** — the mutant could not be judged: it ran for more than 10 times the baseline plus 30 s (an endless loop), or it took down the process that elaborated it (stack overflow, out of memory). Neither a kill nor a gap: look at it by hand.

The last column is the name of the command that fails. A command without a name (`example`, `#guard`, an anonymous `instance`) is shown as `<Module>:<line>`, where `<line>` is the line of its first error in the original file. For `crashed` it is `?`, or under `--disk` the module whose build died.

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
- `killer` is `null` for `survived` and `stillborn`. `line` is the line of the first error. `name` is `null` for a command without a name, and for a kill outside the target under `--disk`. For `crashed` it is `null`, or under `--disk` an object where only `file` is known. The killer can change between runs when several proofs catch the mutant at about the same cost, the verdict does not.

The target's own code runs while it is elaborated and may print to the same stdout (an `IO.println` in an `elab`, a child process), so filter the records out instead of parsing the stream as is:
```
jq -cR 'fromjson? | objects | select(.verdict)'
```
A run is complete if it exits with 0; the number of records then equals the sum of the summary.

## Options
- `-v`/`--verbose` shows progress: the site count, the baseline time, the number of deferred proofs, `[i/N]`, and a running tally with a measured ETA. Off by default. Mutants are judged by 4 workers in a child process that the tool starts from itself and watches, so lines arrive as mutants finish; `i` is the site, the same in every run.
- `--json` prints the verdicts as JSON lines, see [JSON](#json). Off by default.
- `--include-def P,..` / `--exclude-def P,..` mutate only defs whose names contain one of the substrings / skip such defs. Unset by default.
- `--ops O,..` / `--no-ops O,..` mutate only these operator classes / skip them. Names: the operators from the swap table plus `lit`, `ident`, `flip`, `args`, `operands`, `body`, `odl`, `mnr`, `cbr`, `cbe`, `unary`, `sdl`, `fdl`, `sib`, `adl`, `ldl`, `dif`, `mca`, `unw`, `edl`. Unset by default.
- `--sample N` and `--seed S` mutate a deterministic random subset of N sites; the summary then says which sample it was. Off by default.
- `--shard I/N` mutates only sites `i % N == I`, so N processes can run disjoint slices in parallel; concatenate their output. Off by default.
- `--disk` judges each mutant by a real build instead of in memory, see [Default mode and `--disk`](#default-mode-and---disk). Slower: every mutant rebuilds the path. Off by default.

A valued option is written `--opt V` or `--opt=V`. An unknown option, an option without its value, an empty list, a value that is not a number and a `--shard` that is not `I/N` with `I < N` are errors: the tool exits with 1 before anything runs.

## Default mode and `--disk`
By default the target and the files between it and a killer are spliced into one source under the union of the imports of these files and elaborated in memory, one source per killer that no other killer imports. A killer that does not import the target is ignored. Every spliced file is still elaborated as a module of its own: its `private` names, `open`s, namespaces, `variable`s, options and its `local` and `scoped` notations, instances and attributes end with the file. What still differs from the real build:
- The imports are shared inside a source, not between sources: a file sees the names, instances and attributes that the other files of its source import. Keywords are not shared: an imported `syntax "this"` reserves `this` only in the files whose own imports lead to it. Two exceptions: a notation that one file of a source imports also applies in its other files that have all the keywords, and the keywords of a `scoped` syntax are reserved in every file of the source that opens its namespace.
- A spliced `module` is elaborated as a module, with the `public`/`meta`/`all` import modifiers kept, any other file as a plain one, also when a path has both. A body the module system hides from importers is visible in the splice.
- When one spliced file does `import all` of another spliced file, all of them go into one source and share one main module: a file sees the names of every file before it, `private` ones included, and the run is refused when two files have the same `private` name or one has a `private` name that is public in the other. Their `open`s, namespaces, `variable`s, options and `local` and `scoped` notations still end with the file.
- Files that one killer imports together share its source and see each other's public names.
- A `private` declaration (in a `module`, any that is not `public`) with the name of a public one that its file does not see in the real build is accepted only if its file can be elaborated before the other. The run is refused with Lean's error, ``a non-private declaration `x` has already been declared``, when two files clash this way in both directions, when the public name comes from a file outside the splice that another file of the same source imports, and when it comes from a file reached only through a non-`public` import.
- `#exit` in a file ends its source, in the target all of them.

In both modes a def after `#exit` in the target is dead code and is not mutated.

`--disk` has none of these. It writes each mutant over the target file and runs `lake build` on every module between the target and the killers, one module per call in import order, stopping at the first failure.
- Before the first mutant it builds the path once with `def «mutate probe» : Unit := ()` appended to the target, to measure a full rebuild. A mutant whose build takes more than 10 times that plus 30 s is stopped and reported `crashed`. The run is refused when the probe does not build.
- A kill outside the target is reported as `<Module>:<line>`. A failed build with no Lean error position is `crashed` (e.g. an OOM-killed `lean`).
- The target is restored and rebuilt at the end. On SIGTERM, SIGINT and SIGHUP the running `lake` is killed and the target restored before the tool exits (143, 130, 129). SIGKILL, an OOM kill or a power loss can leave the mutant in the file: check `git diff` after one.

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
