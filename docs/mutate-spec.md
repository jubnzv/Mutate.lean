# MutateSpec.lean

Does the same as [Mutate.lean](./mutate.md), but mutates theorem statements to challenge their strength.

## Running
From the root of a built project:
```
lake env lean --run /path/to/MutateSpec.lean [options] Foo/Bar.lean [Foo/Baz.lean ..]
```
Every `theorem` and `lemma` in the files is mutated, except those with an error in the baseline and those that use `sorry`, directly or through another theorem of the file: stderr lists them as `skipped`. Nothing is written into the project.

The options and the exit codes are those of [Mutate.lean](./mutate.md#options), without `--disk`, but an error in a file only skips its theorem. `--include-def` and `--exclude-def` match the names of the theorems as written after `theorem`, `--ops` and `--no-ops` take the [operators](#operators) below. `--sample` and `--shard` count the sites of all files together.

Files are judged one after another, each in a process of its own. With several files `--sample` elaborates the ones it picks from twice, to count the sites first.

Native code gives the same records about 3 times faster and with a third of the memory: build it as shown for [Unused.lean](./unused.md#running), with `MutateSpec.lean` as the file, and run `lake env $O [options] Foo/Bar.lean`.

## Output
One line per mutant, `  <theorem>  <line>:<col>  <old> -> <new>  <verdict>  <why>`, then the summary `killed=.. survived=.. stillborn=.. refuted=..`, with `crashed=..` when there is one. `<old>` is the replaced text and `<line>:<col>` where it starts, `<file>:<line>:<col>` with several files. `∅` is the `<new>` of an instance that is removed. Two of the lines for `theorem t (a b c : Nat) : a ≤ b → 0 ≤ c → a ≤ b + c := by omega`:
```
  t  1:34  0 ≤ c -> True  survived
  t  1:26  a ≤ b -> True  refuted  a := 1, b := 0, c := 0
```
- **survived**: the stronger statement is proved, with no error and no `sorry`. This is the finding. When the original proof fails on it, `omega`, `decide`, `simp_all` and `grind` are tried once each under a small heartbeat limit, and the last column names the one that proved it.
- **refuted**: the proof fails and the mutant is false. The last column is a counterexample, `a := 5, l := []`, checked by the kernel. `decide` instead of values means that the whole statement was decided at once. The theorem cannot be strengthened in this one way. A stronger statement that no operator writes can still hold: every mutant of `(h : a ≤ b) : a ≤ max b c` is refuted, and `a ≤ b` is true.
- **killed**: the proof fails, and nothing else is known. The mutant can still be true: a proof that names a changed hypothesis breaks even if a small repair would do. The last column is `<Module>:<line>`, the first error of the replayed proof in the original file.
- **stillborn**: the mutated statement does not elaborate, such as `l[i]` without the hypothesis `i < l.length`, or a variable in it changed its type. The last column is the place, as for `killed`. Skip.
- **crashed**: the mutant ran for more than 10 times the baseline of its command plus 30 s, or took down the process. The last column is `?`.

A survivor is a proved fact, but not always a defect. Read the theorem: an unused hypothesis or instance, a bound that is off by one and an `→` that is an `↔` are worth fixing, a deliberately simple corollary is not.

A survivor of `gol` is a vacuous theorem: its hypotheses contradict each other, or a variable has an empty type such as `Fin 0`, so they prove anything. `refuted` is the opposite, values that make all hypotheses true at once; the fresh proposition is `False` there and is left out of the counterexample. A theorem without hypotheses and one that concludes `False` or `¬ A` have no `gol` mutant.

### JSON
`--json` prints the records of [Mutate.lean](./mutate.md#json). `def` is the theorem, `verdict` can also be `refuted`, `killer` is `null` except for `killed`, where its `name` is `null`, and there are two more keys, `null` where they do not apply:
- `by`: for `survived`, `proof` when the original proof still works, else the tactic.
- `witness`: for `refuted`, the counterexample as in the text output.

## Operators
A position is positive if the theorem claims what stands there, negative if it assumes it. It flips on the left of `→`, in a hypothesis, under `¬` and for the bound of `∀ x ∈ s`.

| Op | Position | Example |
|---|---|---|
| `hyp` | negative | `(h : A)` ⟹ `(h : True)`, `A → B` ⟹ `True → B`, `∀ x ∈ s, P` ⟹ `∀ x, True ∨ x ∈ s → P` |
| `ins` | negative | `[LawfulBEq α]` ⟹ nothing, for an instance that is a proposition |
| `cnj` | negative | `A ∧ B` ⟹ `True ∧ B`, `A ∧ True`; `∃ x ∈ s, P` ⟹ `∃ x, (True ∨ x ∈ s) ∧ P`, `∃ x ∈ s, True` |
| `c2d` | negative | `A ∧ B` ⟹ `A ∨ B` |
| `iff` | negative | `A ↔ B` ⟹ `A → B`, `B → A` |
| `dsj` | positive | `A ∨ B` ⟹ `False ∨ B`, `A ∨ False` |
| `d2c` | positive | `A ∨ B` ⟹ `A ∧ B` |
| `imp` | positive | `A → B` ⟹ `A ↔ B` |
| `cmp` | negative | `a < b` ⟹ `a ≤ b`, `a ≠ b`; `a = b` ⟹ `a ≤ b`, `a ≥ b` |
| `cmp` | positive | `a ≤ b` ⟹ `a < b`, `a = b`; `a ≠ b` ⟹ `a < b`, `a > b` |
| `lit` | both | positive `x ≤ 5` ⟹ `x ≤ 4`, negative `x ≤ 5` ⟹ `x ≤ 6` |
| `gol` | conclusion | `(h : A) (k : B) : C` ⟹ `(h : A) (k : B) : G` for a fresh `G`, written `(«any prop» : Prop)`; a variable that has its type only from `C` keeps it |

- A dropped part becomes `True` or `False` instead of disappearing, so that a proof can still name it or take it apart. It becomes `True ∨ A` or `False ∧ A` when a variable bound without a type may get its type from `A`.
- `cmp` and `lit` need `<` and `≤` to be those of a preorder: `Std.IsPreorder` and `Std.LawfulOrderLT` must have instances. A project's own order without them is left alone. A literal moves only if the move does not wrap around, as it can in `Fin n`.
- Next to `0` in `Nat` the comparisons that change nothing or always hold (`0 < n` ⟹ `0 ≠ n`, `0 ≤ n`) are left out. In `Bool` an `=` or `≠` next to `true` or `false` has no `cmp` mutant: `b ≥ true` is `b = true`, `b ≤ true` is `True`.

## Limits
- Positions are followed through `→`, `∀`, `∃`, `∧`, `∨`, `¬`, `let` and the bounds of `∀ x ∈ s` and `∃ x ∈ s`. Nothing is mutated below anything else: a predicate of the project, a conclusion that is an `↔` or an `=`, an `if`, a `match`. A theorem `P ↔ Q` without hypotheses has no mutants.
- `variable`s and `example`s are not mutated.
- `gol` binds its proposition as an auto-bound implicit, so its mutant is `stillborn` under `set_option autoImplicit false in`. A `killed` `gol` mutant says nothing: a proof that looks at the shape of its goal fails on the new one whatever the hypotheses are.
- Whether the theorems that use the mutated one still go through is not checked.
- A theorem proved by recursion passes its hypotheses to itself, so a mutant that weakens one is usually killed.
- Attributes are dropped from the mutant: a `@[simp]` lemma counts as proved even if `simp` would reject its new form.
- A counterexample needs a decidable statement. Values are tried, at most 64 times per mutant, only when the variables are `Prop`, `Nat`, `Int`, `Bool`, `Fin n`, `Option`, `List`, pairs or constant functions of these, or a type variable; else only `decide` on the whole statement.
- `sorry` in an imported file is not noticed.
- Options set in the lakefile are not applied.
