import Lean
import Lean.Replay
open Lean Meta Elab Parser.Command

partial def nds (s : Syntax) : List Syntax :=
  if s.isQuot then [] else
  if [``«theorem», ``«example», ``«axiom»].contains s.getKind then [s] else s.getArgs.toList.flatMap nds

def opt (s : Syntax) : Bool :=
  [``«set_option», ``Parser.Term.«set_option», ``Parser.Tactic.«set_option»].contains s.getKind && s[1].getId.eraseMacroScopes == `debug.skipKernelTC

partial def skp (s : Syntax) : List Syntax :=
  if s.isQuot then [] else (if opt s then [s] else []) ++ s.getArgs.toList.flatMap skp

-- the info trees hold what macros such as `lemma` expand to
def infs (s : Frontend.State) : List Info :=
  s.commandState.infoState.trees.foldl (fun a t => t.foldInfo (fun _ i a => i :: a) a) []

-- `native_decide` asserts `e = true` as an axiom: only one that evaluates to `true` once more is its own
def ntv (n : Name) : MetaM Bool := do
  let .str (.str (.str _ "_native") t) _ := n | return false
  let some (.axiomInfo i) := (← getEnv).find? n | return false
  let some (_, a, b) := i.type.eq? | return false
  if !["native_decide", "decide"].contains t || !b.isConstOf ``true then return false
  try return (← withoutModifyingEnv (nativeEqTrue `pin a)) matches .success _ catch _ => return false

def errs (m : MessageLog) : IO (List (Nat × String)) :=
  (m.toList.filter (·.severity == .error)).mapM fun m => return (m.pos.line, "error: " ++ (← m.data.toString))

-- HACK: Lean 4.33 has only `Environment.replay`, which later versions deprecate for one on `Kernel.Environment`
set_option linter.deprecated false in
def audit (s : Frontend.State) (m : FileMap) (e : Environment) : MetaM (List (Nat × String) × String) := do
  let es ← errs s.commandState.messages
  let is := infs s
  let ns := (is.filterMap (fun i => match i with | .ofCommandInfo i => some i.stx | _ => none) ++ s.commands.toList).flatMap nds
  let ids k := (ns.filterMap fun x => match x[1][0].getId.eraseMacroScopes with
    | .str _ n => if x.isOfKind k then some (m.toPosition (x[1].getPos?.getD 0), n) else none
    | _ => none).eraseDups
  let ts := ids ``«theorem»
  let mut r := es
  for (p, n) in ts do if !"pin_".isPrefixOf n then r := (p.line, s!"theorem {n}: the name does not start with pin_") :: r
  for x in ns do if x.isOfKind ``«example» then r := ((m.toPosition (x.getPos?.getD 0)).line, "example: use a theorem pin_") :: r
  if ts.isEmpty then r := (1, "no theorems") :: r
  for x in s.commands.toList.flatMap skp ++ (is.map (·.stx)).filter opt do r := ((m.toPosition (x.getPos?.getD 0)).line, "set_option debug.skipKernelTC") :: r
  let cs := (← getEnv).constants.map₂.toList.map (·.1)
  let mut rs : NameMap DeclarationRanges := {}
  for c in cs do if let some q ← findDeclarationRanges? c then rs := rs.insert (privateToUserName c) q
  let xs := (ids ``«axiom»).map (·.1)
  let mut ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut no : List Name := []
  let mut k := []
  if es.isEmpty then
    if let .error x ← (e.replay (.ofList (← getEnv).constants.map₂.toList)).toBaseIO then k := (toString x).splitOn "\n"
  for c in cs do
    let mut o := (privateToUserName c, rs.find? (privateToUserName c))
    let mut n := o.1
    while !n.isAnonymous do
      n := n.getPrefix
      if let some q := rs.find? n then
        if o.2.all fun p => !p.range.pos.lt q.range.pos && !q.range.endPos.lt p.range.endPos then o := (n, some q)
    let l := (o.2.map (·.selectionRange.pos.line)).getD 1
    let bad := o.2.any fun q => es.any fun (l, _) => q.range.pos.line ≤ l && l ≤ q.range.endPos.line
    if k.head? == some s!"while replaying declaration '{c}':" then
      r := (l, s!"{privateToUserName c}: the kernel rejects it: {k[1]?.getD ""}") :: r
      k := []
    -- Lean 4.36 itself gives a `T.ctorIdx` the implementation `T.ctorIdx._impl`
    if let some g := Compiler.getImplementedBy? (← getEnv) c then
      if g != .str c "_impl" || (rs.find? (privateToUserName g)).isSome then r := (l, s!"{privateToUserName c}: implemented_by") :: r
    if (getExternAttrData? (← getEnv) c).isSome then r := (l, s!"{privateToUserName c}: extern") :: r
    for a in ← collectAxioms c do
      if !ok.contains a && !no.contains a then
        if !(rs.find? (privateToUserName a)).any (xs.contains ·.selectionRange.pos) && (← ntv a) then ok := a :: ok else no := a :: no
      if ok.contains a || a == ``sorryAx && bad then continue
      r := (l, if a == c then s!"axiom {o.1}" else if a == ``sorryAx then s!"{o.1}: sorry" else s!"{o.1}: axiom {privateToUserName a}") :: r
  if !k.isEmpty then r := (1, s!"the kernel rejects it: {" ".intercalate k}") :: r
  return (r, s!"ok: {ts.length} theorems, {(ts.filter ("pin_cex_".isPrefixOf ·.2)).length} pin_cex_")

unsafe def file (p : String) : IO (List (Nat × String) × String) := do
  enableInitializersExecution
  let c := Parser.mkInputContext (← IO.FS.readFile p).crlfToLf p
  let (h, s, m) ← Parser.parseHeader c
  let o := ({} : Options).setBool `linter.all false
  let (e, m) ← processHeader h {} m c
  if m.hasErrors then return (← errs m, "")
  let s ← IO.processCommands c s (Command.mkState e m o)
  return (← (audit s c.fileMap e).toIO { fileName := p, fileMap := c.fileMap, options := o, maxHeartbeats := 0 } { env := s.commandState.env }).1

unsafe def main (as : List String) : IO UInt32 := do
  let [p] := as | throw <| IO.userError "usage: lake env lean --run PinValidate.lean Pin.lean"
  initSearchPath (← findSysroot)
  let (r, k) ← try file p catch x => pure ([(1, toString x)], "")
  for (l, v) in (r.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2).eraseDups do
    IO.println s!"{p}:{l}: {" ".intercalate (((v.splitOn "\n").flatMap (·.splitOn " ")).filter (· != ""))}"
  if r.isEmpty then IO.println k
  return if r.isEmpty then 0 else 1
