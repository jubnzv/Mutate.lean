# Boundary.lean

Reports proof boundaries: axioms, code the kernel does not check (`partial`, `opaque`, `extern`), functions no theorem mentions, and modules that are never imported or built.

## Running
From the root of a built project:
```
lake env lean --run /path/to/Boundary.lean
```
Only the declarations of some modules, by module prefix:
```
lake env lean --run /path/to/Boundary.lean Foo.Spec Foo.Impl
```
The prefixes only filter what is printed: the whole project is loaded, and what reaches what is computed over all of it. Nothing is rebuilt or written. The only option is `--json`, see [JSON](#json).

stderr names the modules whose last build is `older than the source`, and those that did not take part: `not built`, or `skipped` and `not loaded`, because they define the same constant as another module (a second executable with a `main`) or import such a module. `no imports read from` names a source that does not parse: its imports are missing from the `ROOT` lines.

The exit code is 0 when the run is complete, whatever it prints, and 1 when the project is not built or a prefix matches no module.

## Output
One line per item, sorted by name inside each kind, and a summary line at the end.

- `TRUST <name> <markers> [runs] theorems=<n>`: a declaration that the kernel does not check, or whose compiled code differs from what the kernel sees. The markers are `axiom`, `partial`, `opaque`, `unsafe`, `extern` and `implemented_by`. `<n>` theorems of the project reach it through their statement or proof. The axiom that `native_decide` leaves behind counts as an axiom of the project.
- `UNREACHED <name> [runs]`: a function or predicate that no theorem statement mentions, directly or through the definitions it mentions. A use inside a proof or in the body of a `partial` or `opaque` function does not count. Lines with `runs` come first: code that executes and that no theorem talks about.
- `TOP <name> axioms=[..] trust=[..]`: a theorem that no other declaration uses. `axioms` are the axioms it depends on, dependencies included, without `propext`, `Classical.choice` and `Quot.sound`. `trust` are the `TRUST` declarations its statement or proof reaches, so an axiom of the project is in both lists. `clean` stands for two empty lists.
- `ROOT <module> only=<n>`: a module that no other module of the project imports, and the number of modules that only it reaches, itself included. The build targets are not read: a root that belongs to none is a part of the project that the default build skips.
- `UNBUILT <module>`: a source without a compiled module. Its declarations are in none of the lines above.

`runs` means that `main` or a function with `@[export]` reaches the declaration. The walk follows the code that is compiled: the replacement for `csimp` and `implemented_by`, and the real body of a `partial` function.

### JSON
`--json` prints one JSON object per item, in the same order, and moves the summary to stderr. Every record has `file`, `line`, `def` and `kind`, and the keys of its kind:

| `kind` | keys |
| --- | --- |
| `TRUST` | `markers` (array), `runs` (bool), `theorems` (number) |
| `UNREACHED` | `runs` (bool) |
| `TOP` | `axioms`, `trust` (arrays, both empty for `clean`) |
| `ROOT` | `module`, `only` (number) |
| `UNBUILT` | `module` |

- `file` is made from the module name (`Foo.Bar` is `Foo/Bar.lean`), so it lacks a `srcDir`.
- `line` is where the declaration starts, docstring and attributes included, from 1. It is `null` when Lean has no range for it, and for `ROOT` and `UNBUILT`.
- `def` is the name as in the text output, `null` for `ROOT` and `UNBUILT`.

```json
{"def":"spin","file":"Fx/Core.lean","kind":"TRUST","line":6,"markers":["partial"],"runs":true,"theorems":0}
```

## What it does not do
- A function without an `UNREACHED` line is only mentioned. Whether the statements say anything about it is the question of [Unused.lean](./unused.md).
- `runs` can be printed for code that the compiler erases or never calls: a mention is enough.
- A `csimp` theorem is proved, so it is not a `TRUST` line. Usually nothing uses it by name, so it is a `TOP`.
- A `partial` function that is not recursive is an ordinary definition for Lean and has no `TRUST` line.
- Constants without inputs, instances, types, functions that return a type and what Lean generates are not in `UNREACHED`.
- A `sorry` is visible only as `sorryAx` in a `TOP` line. In a definition that no theorem reaches it is not reported.
- An `example` is not a theorem.
- Every `.lean` file below a source directory counts as a module, also a script or a test that no target lists, except in a directory with its own lakefile.
