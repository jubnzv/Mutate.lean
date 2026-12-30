# Vacuity.lean

Finds theorems whose hypotheses contradict each other, so they prove nothing.

## Running
From the root of a built project:
```
lake env lean --run /path/to/Vacuity.lean "<modules to import>" [--json] [raw|witness] <scope>...
```
For example, every declaration of the modules below `Foo.Spec`:
```
lake env lean --run /path/to/Vacuity.lean Foo Foo.Spec
```
- **modules**: one argument, separated by spaces. Only the modules they import are visible.
- **scope**: a module prefix. Every declaration in a matching module is checked, and only definitions from matching modules are unfolded. Names of declarations next to the prefixes limit the scan to these declarations, for cheap rechecks. Nothing is scanned and the exit code is 1 if a prefix matches no imported module, if there is no prefix at all, or if a named declaration is in none of the matching modules.
- **raw**: tiers [B and C](#what-is-checked) check the hypotheses only as written, with nothing unfolded.
- **witness**: looks for instances of the hypotheses instead, see [Witnesses](#witnesses).
- **--json**: verdicts as JSON on stdout, see [JSON](#json). Not with `witness`.

The first run on a toolchain compiles the tool into `$XDG_CACHE_HOME/vacuity/<Lean commit>` (default `~/.cache`), about 20 s. Nothing is written into the project. The script needs Linux, the command below does not.

The exit code is 0 when the scan ran, whatever it found, 2 on wrong arguments, and 1 on any other failure, such as a module that cannot be imported.

### As a Lake dependency
Needed only for the [configuration](#configuration):
```toml
[[require]]
name = "Sanity"
git = "https://github.com/<owner>/Sanity.lean"
rev = "master"
```
Put the command in a file of its own and run it with `lake build && lake env lean Check.lean`:
```lean
import Vacuity
import Foo.Spec

set_option stderrAsMessages false
#vacuity Foo.Spec
```
The commands are `#vacuity [json] [raw] <scope>...` and `#vacuity_witness <scope>...`. `stderrAsMessages false` prints every verdict as soon as it is decided.

## Output
Without `--json` everything goes to stderr:
```
SCAN <scope>: <n> decls [(only <k> named)]
HIT <tier> <name> [<module>] by <tactic> [<k> extra axioms: …] <ms> ms: #<i> <hypothesis>; …
REJECT <tier> <name> [<module>] <ms> ms: <tactic>: <reason>; …
TIMEOUT <tier> <name> <ms> ms
MISS <tier> <name> <ms> ms
DONE <scope>: scanned <n>, hits <n>, rejected <n>, timed out <n>, skipped [<reason> <n>, …], <ms> ms
```
- **HIT**: the listed hypotheses are contradictory. They are what is left after dropping every one that the tactic does not need, with their positions. `(alone)` marks one of several hypotheses that is refuted by itself, `(full set rejected: …)` a hit found after dropping hypotheses from a rejected proof.
- **REJECT**: a tactic closed the goal, but the proof does not count: a logged error, a `sorry`, a new axiom, or the error of the kernel. Undecided.
- **TIMEOUT**: undecided, not cleared. A satisfiable precondition often ends here.
- **MISS**: no tactic found a contradiction.
- `DEPTH` names a tactic that died on the recursion limit, `INST` the instance behind a hit of tier U, `ERROR` a declaration on which the analysis failed.

`scanned` counts checks, not declarations: a theorem can be checked in several tiers. A retry replaces the check it repeats, so a `TIMEOUT` followed by a `MISS` in a retry is not counted as timed out.

### JSON
With `--json` the `HIT`, `REJECT`, `TIMEOUT` and `MISS` lines become JSON objects on stdout, one per line. All other lines stay on stderr. Every record has all the keys, `null` where they do not apply. Pretty-printed, with the keys reordered:
```json
{
  "file": "P/R.lean", "line": 5,
  "def": "full", "kind": "HIT", "tier": "B",
  "by": "simp_all", "axioms": [],
  "hyps": [{"i": 1, "text": "x = 1", "alone": false}, {"i": 2, "text": "x = 2", "alone": false}],
  "reasons": [{"tactic": "omega", "reason": "sorry in proof"}],
  "ms": 71
}
```
- `file` is the source path from the project root (`src/Foo/Bar.lean`). `line` is where the declaration starts, docstring and attributes included, `null` if Lean has no range for it.
- `HIT`: `by`, `axioms` (all extra axioms) and `hyps`. `reasons` holds the `(full set rejected: …)` entries as `{"tactic", "reason"}`, else it is `null`.
- `REJECT`: `reasons`. An entry about one hypothesis alone also has `i` and `text`.

Lean's own messages, such as a failed import, are still printed on stdout: filter with `jq -cR 'fromjson? | objects | select(.kind)'`. The records bypass Lean's messages and go to the stdout of the process, so do not use `#vacuity json` in a file that is open in an editor.

## What is checked
- **A**, preconditions: every definition whose type is a `vacuity_pre` type, see [Configuration](#configuration).
- **P**, predicates: every other definition that returns a `Prop`, and every structure-like `Prop` (one constructor, no indices).
- **B**, theorem hypotheses. A binder that is a proposition is a hypothesis unless a later binder depends on it. Skipped: theorems that conclude `False`, those without such a binder, and those with a `ByteArray` literal over 64 bytes in a hypothesis.
- **C**, hypotheses hidden in the conclusion, for theorems without a hit in B. The conclusion is walked through `∀`, `→`, `∧`, `∃`, definitions and structure-like propositions, at most 8 unfoldings deep. A point whose conclusion is `False` is skipped: `¬A` is meant to have a contradictory `A`.
- **U**, universal hypotheses, for theorems without a hit so far. A hypothesis `∀ b, P b` is instantiated with values whose `Nat`, `List`, `Array` and `ByteArray` parts are larger than every literal in the statement and the definitions it uses. `∀ b : Block, b.data.size ≤ 4096` is false for a large enough block.

Hypotheses are unfolded two layers deep, and conjunctions, existentials and structures among them are split. An undecided check in B or C is repeated with big `ByteArray` definitions folded (`B2`, `C2`), then as written (`B3`, `C3`); `raw` does only the last. A tier C name goes on with the definitions opened on the way, `C>Foo.Safe`, and a tier U name with the position of the hypothesis, `U#2`.

## What is certified
The tactics are `omega`, `simp_all`, `bv_omega`, `grind`, variants of these, `aesop` when the project has it, and `vhammer` (printed as `hammer`), each under a heartbeat limit. A closed goal is a hit only if the proof and every auxiliary lemma it depends on are accepted by the kernel again, on an environment from before the attempt. An axiom that the tactic created is rejected, as that of `native_decide`. Axioms of the project are allowed, and those beyond `propext`, `Classical.choice` and `Quot.sound` are counted on the `HIT` line, with the names of the first three.

## Witnesses
For every theorem with hypotheses that is not applied to a closed instance anywhere in the scope, it tries to build one from the closed theorems and values of the scope, then with `plausible` when the project has it. The output is on stderr:
```
SAT <used|leaf> <name> [<module>] via [<theorems>]
SAT <used|leaf> <name> [<module>] by test: <counterexample to "the hypotheses are contradictory">
NOWITNESS <used|leaf> <name> [<module>]: <hypothesis>; …
WITNESS <scope>: <n> theorems with hypotheses, <n> applied to a closed instance, <n> synthesized, <n> without witness, …
```
`leaf` means that nothing in the scope uses the theorem. `NOWITNESS` is a place to look at, not a finding.

## Configuration
In any module that the scan imports:

| Command | Effect |
|---|---|
| `attribute [vacuity_pre] T` | `T` is a reducible type, such as `abbrev Inv := State → Prop`. Its definitions are checked in tier A. |
| `attribute [vacuity_grind] l₁ l₂` | Lemmas passed to `grind`, for example ones that build a witness against an invariant. |
| `vacuity_skip "s"` | Theorems in modules whose name contains `s` are not checked unless a scope contains `s` too. Their definitions are still unfolded. |
| ``macro_rules \| `(tactic\| vhammer) => …`` | A prover of your own. Without one `vhammer` fails. |

[LeanHammer](https://github.com/JOSHCLUNE/LeanHammer) as `vhammer`, offline, in a project that requires it:
```lean
import Vacuity
import Hammer

set_library_suggestions open Lean.LibrarySuggestions in sineQuaNonSelector

macro_rules
  | `(tactic| vhammer) => `(tactic| set_option premiseSelection.apiBaseUrl "http://127.0.0.1:9" in
      hammer {disableAuto := true, autoPremises := 0, aesopPremises := 0})
```

## Limits
- Library vocabulary stays folded only if its module is out of scope, and `grind` lemmas match only folded terms.
- Only `ByteArray` literals count as big. `Array` and `List` literals are unfolded whatever their size.
