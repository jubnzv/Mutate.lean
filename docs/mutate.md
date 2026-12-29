# Mutate.lean

Mutation testing tool. It checks that your theorems constrain your `def`s. It mutates `def`/`instance`/`abbrev` bodies, re-elaborates each mutant in memory without rebuilding the project, and classifies it via the compiler.

## Usage
The tool is built on the Lean compiler frontend, so it tracks the latest Lean release. Versions older than [lean-toolchain](../lean-toolchain) may not work.

Run it from the root of your project, with the imports built:
```
lake env lean --run /path/to/Sanity.lean/src/Mutate.lean [<options>] YourFile.lean [Killer.lean ..]
```
The first file is the target, the one that is mutated. Its mutants are judged by its own commands and by the killers: the files, such as those with the theorems, that import it, and every file between.

## Output
One line per mutant, `  <def>  <replacement>  <verdict>  <killer>` (`  <def>  -> <replacement>  survived` for a survivor), then a summary, `killed=.. survived=.. stillborn=..`, with `crashed=..` when there is one.
- **killed**: a theorem, an `example` or another command now fails to elaborate, so the mutated code is constrained. The killer is the cheapest proof that fails, not the first one in the file.
- **stillborn**: the mutant does not parse or is ill-typed. Skip.
- **survived**: everything still compiles with the mutated def. This is a coverage gap, unless the mutant is equivalent to the original: add an invariant.
- **crashed**: the mutant could not be judged: it ran for more than 10 times the baseline plus 30 s (an endless loop), or it took down the process that elaborated it (stack overflow, out of memory). Neither a kill nor a gap: look at it by hand.

The last column is the name of the command that fails. A command without a name (`example`, `#guard`, an anonymous `instance`) is shown as `<Module>:<line>`, where `<line>` is the line of its first error in the original file. For `crashed` it is `?`, or under `--disk` the module whose build died.

Proofs, `have` values and termination hints inside a def get no mutants. Predicates (a def, `structure`, `class` or `inductive` whose declared type ends in `Prop`) get none either: one line on stderr names them, `skipped 2 predicates, they get no mutants here: p, q`, under `--shard` only in the run of slice 0.

### JSON
With `--json` stdout carries one JSON object per mutant, one per line. The summary and the `-v` progress go to stderr. Pretty-printed, with the keys reordered:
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
- `killer` is `null` for `survived` and `stillborn`. `line` is the line of the first error. `name` is `null` for a command without a name, and for a kill outside the target under `--disk`. For `crashed` it is `null`, or under `--disk` an object where only `file` is known. The killer can change between runs when several proofs catch the mutant at about the same cost, the verdict does not.

The target's own code runs while it is elaborated and may print to the same stdout (an `IO.println` in an `elab`, a child process), so filter the records out instead of parsing the stream as is:
```
jq -cR 'fromjson? | objects | select(.verdict)'
```
In a complete run the number of records equals the sum of the summary.

## Options
All are off by default.
- `-v`/`--verbose` shows progress: the site count, the baseline time, the number of deferred proofs, `[i/N]`, and a running tally with a measured ETA. 4 workers (one under `--disk`) judge the mutants, so lines arrive as mutants finish; `i` is the site, the same in every run.
- `--json` prints the verdicts as JSON lines, see [JSON](#json).
- `--include-def P,..` / `--exclude-def P,..` mutate only defs whose names contain one of the substrings / skip such defs.
- `--ops O,..` / `--no-ops O,..` mutate only these operator classes / skip them. The classes are the operators `+ - * / % < ≤ > ≥ == != = ≠ ∧ ∨ && || &&& ||| ^^^ <<< >>>` and `lit`, `ident`, `flip`, `args`, `operands`, `body`, `odl`, `mnr`, `cbr`, `cbe`, `unary`, `sdl`, `fdl`, `sib`, `adl`, `ldl`, `dif`, `mca`, `unw`, `edl`.
- `--sample N` and `--seed S` mutate a deterministic random subset of N sites; the summary then says which sample it was.
- `--shard I/N` mutates only sites `i % N == I`, so N processes can run disjoint slices in parallel; concatenate their output.
- `--disk` judges each mutant by a real build instead of in memory, see [Default mode and `--disk`](#default-mode-and---disk). Slower: every mutant rebuilds the path.

A valued option is written `--opt V` or `--opt=V`.

The exit code is 0 when the run is complete, with or without survivors, also when the target has no mutation site. It is 1 when an option, an operator class or a file is wrong, when the baseline has an error, and when `--include-def`, `--exclude-def`, `--ops` or `--no-ops` leave no site.

## Default mode and `--disk`
By default the target and the files between it and a killer are spliced into one source under the union of the imports of these files and elaborated in memory, one source per killer that no other killer imports. A killer that does not import the target is ignored. Sources with the same imports share one environment and one elaboration of the target; every other set of imports costs one more of each, in the baseline and for every mutant that gets that far.

Every spliced file is still elaborated as a module of its own: its `private` names, `open`s, namespaces, `variable`s, options and its `local` and `scoped` notations, instances and attributes end with the file. What still differs from the real build:
- Options set in the lakefile are not applied.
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
For an agent that is asked to run the tool NOT in background: start it with Bash `run_in_background` from the target project, then watch the log with Monitor (stdout is flushed per line, so every verdict is an event):
```
lake env lean --run /path/to/Mutate.lean -v File.lean > <log> 2>&1
tail -n +1 -f <log> | grep --line-buffered -E 'killed|survived|stillborn|crashed|error|exception|baseline'
```

With `--json`, keep stderr in a file of its own and watch the records, e.g. only the survivors:
```
tail -n +1 -f <out> | jq --unbuffered -cR 'fromjson? | objects | select(.verdict == "survived")'
```

## How it works

### How a mutant is judged
The baseline is elaborated once, keeping the state before every command and the cost of each command. A mutant then:
1. starts from the state before the command it mutates;
2. runs the rest with the deferred proofs replaced by `sorry`, which catches stillborn mutants and everything that is not a proof;
3. runs for real only the proofs that can notice the mutant, cheapest first, stopping at the first failure.

### Which proofs are deferred
A tactic proof is deferred only if sorrying it in the baseline leaves the same statements behind, no definition mentions it in its value, and nothing it stops defining (a `let rec` inside the proof) is used later. A command that reads proof terms (`#print axioms` under `#guard_msgs`) keeps the proofs it names real.

### Which proofs are re-run
A deferred proof is run for real when one of these holds:
- its statement or its baseline proof term reaches the mutated definition;
- it writes an identifier that can name something the mutant reaches: some component of the identifier equals the last component of such a constant, as `open` and field notation shorten names. This covers what a branch tried and dropped: a failed `first` alternative, a `try`, an unused `simp [foo]`;
- it contains `fail_if_success` or `success_if_fail_with_msg`: what the failing tactic tried is written nowhere;
- it is an `example`, which leaves no constant to follow.

A mutant that reaches a coercion instance, a match pattern, a macro, or an elaborator makes every later proof run: the elaborator inlines or executes those, so their users keep no trace of them. So does a command that defines one of those and writes such an identifier or `fail_if_success`.

### Isolation
In default mode the tool starts itself again as a worker and watches it through a journal file. When a mutant is over the time limit, the worker is killed and restarted for the rest. When the worker dies with several mutants in flight, each is run again alone to find the one that crashes. Under `--disk` the tool runs in a child of itself too. The child gets a 256 MB stack through `sh`, as a large `match` overflows the default 8 MB. Without `/proc/self/cmdline` or `sh` the run stays in one process, unprotected.

### Info trees and linters
Info trees and linters are off unless the source uses `#guard_msgs` or `warningAsError`, the two ways a warning can become a verdict.

## Limitations
Files are looked up by module name from the current directory. In a project with a `srcDir` the killers are not recognized as importers of the target and are ignored.

Re-running trusts the baseline proof term and the names a proof writes. It misses a proof that depends on the mutated definition only through something found implicitly in a branch that fails in the baseline and is not under `fail_if_success` (an instance, a `@[simp]` lemma or a coercion inside a failed `first` alternative), a name built at run time in an `elab`, and a definition that computes through a proof more than one theorem deep.

Mutation sites are taken from the commands as the baseline elaboration parsed them, each with the syntax declared before it. Under `--disk` the tool still elaborates the target once for that, to the end of the file whatever fails: a command that declares syntax and fails there (it may need an option from the lakefile) leaves the defs that use that syntax without mutants.
