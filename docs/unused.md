# Unused.lean

Flags functions whose arguments the theorems never use or whose result they never constrain.

## Running
From the root of a built project, on every function and predicate of the project:
```
lake env lean --run /path/to/Unused.lean
```
Only the functions of some files:
```
lake env lean --run /path/to/Unused.lean Foo/Bar.lean Pin.lean
```
- A built module is judged by the theorems of the whole project and of the other files on the command line.
- A file that is not a built module, such as a `Pin.lean` that imports the project, is elaborated on top of the whole project and of the files before it. Its own functions are judged too.
- Without a module on the command line, every file is judged alone, by its own theorems.

A file that elaborates alone but not on top of the project is judged alone: its findings and summary come first, and its theorems do not count for the modules. stderr then says `Pin.lean does not elaborate with the project and is judged alone:` and the first error, such as a name that is already taken.

The project is what `lake build` left in the build directory: nothing is rebuilt or written. Dependencies are not checked. The only option is `--json`, see [JSON](#json).

stderr names the modules whose last build is `older than the source`, and those that did not take part: `not built`, or `skipped` and `not loaded`, because they define the same constant as another module (a second executable with a `main`) or import such a module. A library of which nothing is built is not named.

The exit code is 0 when the run is complete, with or without findings, and 1 when a file is missing or does not elaborate on its own, or when the project is not built. The output is the same on every run.

Native code gives the same output without the start-up (about 15 s) and with half of the memory. Build it with the toolchain of the project:
```
P=$(lean --print-prefix)
O=~/.cache/unused
lean -R /path/to -c $O.c /path/to/Unused.lean
leanc -O3 -DNDEBUG -o $O $O.c -L$P/lib/lean -lInit_shared -lleanshared_2 -lleanshared_1 -lleanshared -Wl,-rpath,$P/lib/lean
lake env $O
```

## Output
One line per finding, `  <name>  <level>  <what>  <theorems>`, with at most five theorems and the number of the others as `+<n>`. An argument without a name is shown by its position, `#2`.
- **HIGH** `output unconstrained`: the theorems hold for any output.
- **HIGH** `output not tied to input`: the theorems hold for a function that ignores its inputs. With `` `c` satisfies every theorem `` the function that always returns `c` is one.
- **MED** `field f unconstrained`: the output is a structure and the theorems hold for any value of the field `f`.
- **LOW** `argument x unused`: the theorems hold for a function that ignores `x`, but not for one that ignores every input.
- **ARG** `argument x ignored`: a predicate has the same truth value for every `x`.

`UNK` lines are functions without a verdict, with the reason and the place:
- `indirect`: theorems reach the function only through a caller that is not unfolded.
- `recursive caller`, `inductive type`, `instance`, `opaque caller`: some theorem uses the function through such a definition.
- `size cap`: a statement or a predicate is too large after unfolding, or more than 40 theorems reach the function only through callers.
- `dependent type`: a type or a proof in the statement depends on the output.
- `check budget`: the check for `dependent type` ran out of heartbeats or of recursion depth.
- `exception`: the analysis failed.

A line that ends with `the other clauses: ..` or `the direct theorems: ..` names the finding that the rest of the theorems give: worth a look, but not certified.

The summary counts the findings by level, the functions and predicates by class, and the `UNK` lines by reason. The classes are `finding`, `fine` (analyzed, nothing found), `unknown` and, for functions, `none` (no theorem mentions it, directly or through a caller).

### JSON
`--json` prints one JSON object per finding and per `UNK` line and moves the summary to stderr.
```json
{"def":"left","file":"P/A.lean","level":"LOW","line":13,"theorems":["left_ge"],"what":"argument b unused"}
```
- `file` is made from the module name (`Foo.Bar` is `Foo/Bar.lean`), so it lacks a `srcDir`. For a file that is not a built module it is the path as given.
- `line` is where the declaration starts, docstring and attributes included, from 1.
- `level` is `HIGH`, `MED`, `LOW`, `ARG` or `UNK`, and `what` is the text after it.
- `theorems` has all the theorem names. It is empty for `ARG` and `UNK`.

## What is certified
Every finding rests on lemmas "if the clause holds here, it holds for any other value there". Tactics look for the proofs, the kernel checks them, and a proof that depends on `sorryAx` does not count. Heuristics only remove findings or turn them into `UNK`.

Each lemma is about one clause of one theorem. The step to all theorems together is not a kernel proof: `not tied to input` and `unused` are reported only if the clauses cover the same inputs, since `f x = 1` for `x < 5` and `f x = 2` for the rest pass one by one and still tie the output to `x`. A constant and an unconstrained output or field need no such step.

`fine` is not certified: no proof was found within the budget, and the specification can still be weak, as `f x ≤ x + 100`.

## Limits
- Functions without an input that carries data, functions that return a type, instances and `unsafe` functions are not judged.
- An input is reported only if it is an explicit argument that carries data. Types, instances and proofs are not.
- `LOW` is silent for step counters (named `fuel` or `gas`, or a recursion that fails at 0) and for an argument that the preconditions fix from the others. `LOW` and `output not tied to input` are silent when the theorems define the output completely.
- Constants tried as outputs are small: `0`, `1`, `""`, constructors on such values, and closed terms from the theorems.
- A constant that only makes a precondition false, as `none` for `f x = some y → P y`, is not a finding.
- An `example` is not a theorem.
