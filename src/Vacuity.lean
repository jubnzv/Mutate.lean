import Lean
open Lean Meta Elab Tactic Command

namespace Vacuity

def use : IO UInt32 := do
  IO.eprintln "usage: lake env lean --run Vacuity.lean \"<modules to import>\" [--json] [raw|witness] <scope>..."
  return 2

def go (f : String) (a : List String) : IO UInt32 := do
  let j := a.contains "--json"
  let m :: a := a.filter (· != "--json") | use
  if a matches [] | ["raw"] | ["witness"] then return ← use
  if j && a.head? == some "witness" then return ← use
  let l := (← IO.appPath).toString
  let f ← IO.FS.realPath f
  let h := (← IO.getEnv "HOME").getD "" ++ "/.cache"
  let h := ((← IO.getEnv "XDG_CACHE_HOME").filter (· != "")).getD h
  let d := (h : System.FilePath) / "vacuity" / Lean.githash
  let o := d / "Vacuity.olean"
  IO.FS.createDirAll d
  let t ← try some <$> o.metadata catch _ => pure none
  let s ← f.metadata
  unless t.any (s.modified < ·.modified) do
    let r := (f.parent.getD "/").toString
    let c ← IO.Process.spawn { cmd := l, args := #["-R", r, "-o", o.toString, f.toString], env := #[("LEAN_PATH", none)] }
    if (← c.wait) != 0 then return 1
  let (k, a) := if a.head? == some "witness" then ("#vacuity_witness", a.drop 1) else (if j then "#vacuity json" else "#vacuity", a)
  let is := ((m.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (· != "")
  let p := s!"{d}:{(← IO.getEnv "LEAN_PATH").getD ""}"
  let c ← IO.Process.spawn { cmd := l, args := #["--stdin"], stdin := .piped, env := #[("LEAN_PATH", some p)] }
  let (i, c) ← c.takeStdin
  i.putStr <| "\n".intercalate <| ("Vacuity" :: is).map ("import " ++ ·) ++
    ["", "set_option stderrAsMessages false", "set_option maxHeartbeats 2000000", s!"{k} {" ".intercalate a}", ""]
  i.flush
  c.wait

-- HACK: `lean --run` ends here, before it elaborates the rest of the file. A `main` would also clash with
-- the one of a scanned project once it is in the olean.
section
set_option stderrAsMessages false
run_cmd
  let s ← try IO.FS.readFile "/proc/self/cmdline" catch _ => pure ""
  if let _ :: f :: a := (s.splitOn "\x00").dropLast.dropWhile (· != "--run") then
    let c ← try go f a catch e => IO.eprintln (← e.toMessageData.toString); pure 1
    IO.Process.exit c.toUInt8
end

syntax (name := vhammer) "vhammer" : tactic
macro_rules | `(tactic| vhammer) => `(tactic| fail "no hammer")

def hbA : Nat := 40000
def hbB : Nat := 20000
def nB : Nat := 64
def dA : Nat := 2
def dB : Nat := 2
def dC : Nat := 8

register_label_attr vacuity_pre
register_label_attr vacuity_grind

initialize sx : SimplePersistentEnvExtension String (Array String) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }

elab "vacuity_skip " s:str : command => modifyEnv (sx.addEntry · s.getString)

structure R where
  j : Bool := false
  sc : Nat := 0
  sk : Std.HashMap String Nat := {}
  to : Nat := 0
  rj : Nat := 0
  hit : Array String := #[]
  hn : Std.HashSet Name := {}
  c : Std.HashMap Expr (Option (String × Array Name) × Array (String × String)) := {}

def R.skip (r : R) (w : String) : R := { r with sk := r.sk.insert w (r.sk.getD w 0 + 1) }

initialize so : IO.FS.Stream ← IO.getStdout

def out (l : String) (o : Option IO.FS.Stream := none) : IO Unit := do
  let o ← o.getDM IO.getStderr
  o.putStrLn l
  o.flush

def modOf (n : Name) : CoreM (Option Name) := do
  let e ← getEnv
  match e.getModuleIdxFor? n with
  | some i => return e.header.moduleNames[i.toNat]?
  | none => return none

def has (s p : String) : Bool := (s.splitOn p).length > 1

def skipped (ps : List Name) (m : Name) : CoreM Bool :=
  return (sx.getState (← getEnv)).any fun x => has m.toString x && !ps.any (has ·.toString x)

def inScope (ps : List Name) (m : Name) : Bool := ps.any (·.isPrefixOf m)

def sco (ps : List Name) : CoreM (List Name) := do
  let e ← getEnv
  let ns := ps.filter fun p => !e.header.moduleNames.any (p.isPrefixOf ·)
  if let some p := ns.find? (!e.contains ·) then throwError "no imported module starts with {p}"
  if ns.length == ps.length then throwError "no module prefix, only declaration names: {ns}"
  for n in ns do
    unless (← modOf n).any (inScope ps) do throwError "{n} is in none of the modules of the scope"
  return ns

partial def u8 : Expr → Nat
  | e@(.app f a) => if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``UInt8 then 1 else u8 f + u8 a
  | .lam _ t b _ | .forallE _ t b _ => u8 t + u8 b
  | .letE _ t v b _ => u8 t + u8 v + u8 b
  | .mdata _ b | .proj _ _ b => u8 b
  | _ => 0

partial def mb : Expr → Nat
  | e@(.app f a) => if e.isAppOfArity ``ByteArray.mk 1 then u8 e else max (mb f) (mb a)
  | .lam _ t b _ | .forallE _ t b _ => max (mb t) (mb b)
  | .letE _ t v b _ => max (mb t) (max (mb v) (mb b))
  | .mdata _ b | .proj _ _ b => mb b
  | _ => 0

def big (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  let some v := ci.value? | return false
  return mb v > nB

def unf (ps : List Name) (d : Nat) (e : Expr) (o : Bool := false) : MetaM Expr := do
  let mut e := e
  for _ in [0:d] do
    e ← Core.transform e (pre := fun x => do
      let .const n _ := x.getAppFn | return .continue
      let some m ← modOf n | return .continue
      unless inScope ps m do return .continue
      let some ci := (← getEnv).find? n | return .continue
      unless ci.isDefinition do return .continue
      if o && (← big n) then return .continue
      match ← delta? x (· == n) with
      | some y => return .done y.headBeta
      | none => return .continue)
  return e

partial def conj (e : Expr) : Array Expr :=
  match e.and? with
  | some (a, b) => conj a ++ conj b
  | none => #[e]

def goal (xs hs : Array Expr) : MetaM Expr := do
  let mut t := mkConst ``False
  for h in hs.reverse do t := mkForall `h .default h t
  mkForallFVars xs t

initialize xd : IO.Ref (Array Name) ← IO.mkRef #[]

def tacs : CoreM (Array (String × Syntax)) := do
  let e ← getEnv
  let ps ← labelled `vacuity_grind
  let g := if ps.isEmpty then "grind" else s!"grind [{", ".intercalate (ps.toList.map toString)}]"
  let mut ts := [("omega", "omega"), ("simp_all", "simp_all"), ("simp_omega", "simp_all <;> omega"),
    ("bv_omega", "bv_omega"), ("grind", g), ("grind+", s!"{g} +splitImp +splitIndPred (splits := 16)"),
    ("aesop", "aesop"), ("hammer", "vhammer")]
  let ds ← xd.get
  unless ds.isEmpty do
    let l := ", ".intercalate (ds.toList.map toString)
    ts := ts ++ [("simp_defs", s!"simp_all [{l}]"), ("grind_defs", s!"grind [{l}]"),
      ("simp_grind_defs", s!"simp_all [{l}] <;> grind [{l}]")]
  ts.toArray.filterMapM fun (n, t) => do
    match Parser.runParserCategory e `tactic s!"(intros; {t})" with
    | .ok s => return some (n, s)
    | .error _ => return none

inductive V where
  | hit (a : Array Name)
  | miss
  | to
  | rej (w : String)

def axs (p : Expr) : MetaM (Array Name) := do
  let mut r := #[]
  for c in p.getUsedConstants do
    for a in ← collectAxioms c do
      unless r.contains a || [``propext, ``Classical.choice, ``Quot.sound].contains a do r := r.push a
  return r

def msg (s : String) : String := ((s.replace "\n" " ").take 160).toString

partial def news (e0 e : Environment) (c : Name) (s : Array Name) : Array Name :=
  if e0.contains c || s.contains c then s else
  match e.find? c with
  | none => s
  | some ci =>
    let s := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).foldl
      (fun s x => if x == c then s else news e0 e x s) s
    s.push c

def kx (o : Options) (x : Kernel.Exception) : IO String := do
  let s ← (x.toMessageData ((o.set `pp.maxSteps (400 : Nat)).setBool `pp.deepTerms false)).toString
  let s := " ".intercalate ((s.replace "\n" " ").splitOn " " |>.filter (· != ""))
  return if s.length > 240 then (s.take 237).toString ++ "..." else s

def replay (e0 : Environment) (p : Expr) (d : Declaration) : MetaM (Option String) := do
  let e ← getEnv
  let o ← getOptions
  let mut k := e0.toKernelEnv
  for c in p.getUsedConstants.foldl (fun s x => news e0 e x s) #[] do
    let some ci := e.find? c | return some s!"aux {c} missing"
    if ci matches .axiomInfo _ then return some s!"adds axiom {c}"
    let x : Option Declaration := match ci with
      | .thmInfo v => some (.thmDecl v)
      | .defnInfo v => some (.defnDecl v)
      | .opaqueInfo v => some (.opaqueDecl v)
      | _ => none
    let some x := x | return some s!"aux {c} cannot be replayed"
    match Kernel.Environment.addDecl k o x with
    | .ok k' => k := k'
    | .error x => return some s!"kernel rejected aux {c}: {← kx o x}"
  match Kernel.Environment.addDecl k o d with
  | .ok _ => return none
  | .error x => return some s!"kernel rejected the proof: {← kx o x}"

def run1 (t : Expr) (ls : List Name) (hb : Nat) (s : Syntax) : MetaM V :=
  withoutModifyingState do
    Core.resetMessageLog
    tryCatchRuntimeEx
      (do
       let e0 ← getEnv
       let p? ← withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) do
        let g ← withLCtx {} {} (mkFreshExprMVar t)
        let rs ← Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.withoutRecover (evalTactic s))
        unless rs.isEmpty do return none
        let p ← instantiateMVars g
        if p.hasMVar then return none
        return some p
       let some p := p? | return .miss
       if let some e := (← Core.getMessageLog).toList.find? (·.severity == .error) then
         return .rej s!"error: {msg (← e.data.toString)}"
       if p.hasSorry then return .rej "sorry in proof"
       let a ← axs p
       if a.contains ``sorryAx then return .rej "depends on sorryAx"
       let d := Declaration.thmDecl { name := `_vacuity_check, levelParams := ls, type := t, value := p }
       match ← replay e0 p d with
       | none => return .hit a
       | some w => return .rej w)
      (fun x => do
        unless x.isRuntime do return .miss
        if x.isMaxRecDepth then out s!"DEPTH {(((s.reprint.getD "?").replace "\n" " ").trimAscii).take 40}"
        return .to)

def prove (xs hs : Array Expr) (ls : List Name) (hb : Nat) :
    MetaM (Option (String × Array Nat × Array Name) × Bool × Array (String × String)) := do
  let mut out := false
  let mut rj := #[]
  for (n, s) in ← tacs do
    match ← run1 (← goal xs hs) ls hb s with
    | .hit a =>
      let mut k := (List.range hs.size).toArray
      for i in List.range hs.size do
        let k' := k.filter (· != i)
        if let .hit _ ← run1 (← goal xs (k'.map (hs[·]!))) ls hb s then k := k'
      return (some (n, k, a), out, rj)
    | .to => out := true
    | .rej w =>
      rj := rj.push (n, w)
      let mut k := (List.range hs.size).toArray
      let mut b : Option (Array Name) := none
      for i in List.range hs.size do
        let k' := k.filter (· != i)
        if let .hit a ← run1 (← goal xs (k'.map (hs[·]!))) ls hb s then
          k := k'
          b := some a
      if let some a := b then return (some (n, k, a), out, rj)
    | .miss => pure ()
  return (none, out, rj)

def pp (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  let s := " ".intercalate ((s.replace "\n" " ").splitOn " " |>.filter (· != ""))
  return if s.length > 200 then (s.take 197).toString ++ "..." else s

def deps (xs : Array Expr) (e : Expr) : MetaM (Array Expr) := do
  let mut s := xs.filter (e.containsFVar ·.fvarId!)
  let mut ch := true
  while ch do
    ch := false
    for x in xs do
      unless s.contains x do
        for u in s do
          if (← inferType u).containsFVar x.fvarId! then
            s := xs.filter fun y => s.contains y || y == x
            ch := true
            break
  return s

def axn (a : Array Name) : String := if a.isEmpty then "" else s!" [{a.size} extra axioms: {a.toList.take 3}]"

def dS : Nat := 3

def rs (w : Array (String × String)) : String := "; ".intercalate (w.toList.map fun (t, x) => s!"{t}: {x}")

def rsj (w : Array (String × String)) (h : List (String × Json) := []) : Array Json :=
  w.map fun (t, x) => .mkObj ([("tactic", toJson t), ("reason", toJson x)] ++ h)

def hj (i : Nat) (h : String) (o : Bool) : Json := .mkObj [("i", i), ("text", h), ("alone", o)]

def src (m : Name) : IO String := do
  let d ← IO.FS.realPath (← IO.currentDir)
  for r in ((← IO.getEnv "LEAN_SRC_PATH").getD "").splitOn ":" do
    if r == "" || !(← System.FilePath.pathExists r) then continue
    let f := modToFilePath (← IO.FS.realPath r) m "lean"
    if ← f.pathExists then
      let c := f.components
      return (System.mkFilePath (if d.components.isPrefixOf c then c.drop d.components.length else c)).toString
  return m.toString.replace "." "/" ++ ".lean"

def emit (j : Bool) (g k : String) (n m : Name) (ms : Nat) (l : String) (b a h w : Json := .null) : MetaM Unit := do
  unless j do return ← out l
  let p := (← findDeclarationRanges? n).map (·.range.pos.line)
  -- HACK: a command's own `IO.getStdout` is a buffer that ends up in a message
  out (Json.mkObj [("file", toJson (← src m)), ("line", toJson p), ("def", toJson (privateToUserName n).toString),
    ("kind", toJson g), ("tier", toJson k), ("by", b), ("axioms", a), ("hyps", h), ("reasons", w), ("ms", toJson ms)]).compress so

partial def spl {α} (hs : List (Expr × Nat)) (vs acc : Array Expr) (k : Array Expr → Array Expr → MetaM α) : MetaM α := do
  match hs with
  | [] => k vs acc
  | (h, d) :: hs =>
    if d == 0 then return ← spl hs vs (acc.push h) k
    let t ← whnfR h
    if let some (a, b) := t.and? then return ← spl ((a, d) :: (b, d) :: hs) vs acc k
    if t.isAppOfArity ``Exists 2 then
      return ← withLocalDeclD `w (t.getArg! 0) fun x => spl ((t.appArg!.beta #[x], d) :: hs) (vs.push x) acc k
    let .const c us := t.getAppFn | return ← spl hs vs (acc.push h) k
    let some (.inductInfo v) := (← getEnv).find? c | return ← spl hs vs (acc.push h) k
    unless v.numIndices == 0 && v.ctors.length == 1 && !v.isRec && (← isProp t) do return ← spl hs vs (acc.push h) k
    let some ci := (← getEnv).find? v.ctors[0]! | return ← spl hs vs (acc.push h) k
    let ct ← instantiateForall (← instantiateTypeLevelParams ci.toConstantVal us) (t.getAppArgs.extract 0 v.numParams)
    forallTelescope ct fun fs _ => do
      let mut vs := vs
      let mut ns := #[]
      for i in [0:fs.size] do
        let f := fs[i]!
        let ft ← inferType f
        let dp ← (fs.extract (i + 1) fs.size).anyM fun y => return (← inferType y).containsFVar f.fvarId!
        if (← isProp ft) && !dp then ns := ns.push (ft, d - 1) else vs := vs.push f
      spl (ns.toList ++ hs) vs acc k

def check (r : R) (k : String) (n m : Name) (xs hs : Array Expr) (ls : List Name) (hb : Nat) :
    MetaM R := spl (hs.toList.map (·, dS)) xs #[] fun xs hs => check0 r k n m xs hs ls hb
where check0 (r : R) (k : String) (n m : Name) (xs hs : Array Expr) (ls : List Name) (hb : Nat) : MetaM R := do
  let mut r := { r with sc := r.sc + 1 }
  let u := privateToUserName n
  let t0 ← IO.monoMsNow
  let mut ar := #[]
  if hs.size > 1 then
    for i in [0:hs.size] do
      let h := hs[i]!
      let us ← deps xs h
      let key ← mkForallFVars us (mkForall `h .default h (mkConst ``False))
      let (v, w) ← match r.c[key]? with
        | some v => pure v
        | none => do
          let (p, _, w) ← prove us #[h] ls hb
          let v := (p.map fun (t, _, a) => (t, a), w)
          r := { r with c := r.c.insert key v }
          pure v
      unless w.isEmpty do ar := ar.push (i + 1, ← pp h, w)
      if let some (t, a) := v then
        let ms := (← IO.monoMsNow) - t0
        let x ← pp h
        let l := s!"HIT {k} {u} [{m}] by {t}{axn a} {ms} ms: #{i + 1} {x} (alone)"
        emit r.j "HIT" k n m ms l t (toJson a) (.arr #[hj (i + 1) x true])
        return { r with hit := r.hit.push l, hn := r.hn.insert n }
  let v ← prove xs hs ls hb
  let ms := (← IO.monoMsNow) - t0
  match v with
  | (some (t, ks, a), _, rj) =>
    let hs ← ks.mapM fun i => do return (i + 1, ← pp hs[i]!)
    let l := s!"HIT {k} {u} [{m}] by {t}{axn a} {ms} ms: " ++ "; ".intercalate (hs.toList.map fun (i, h) => s!"#{i} {h}") ++
      (if rj.isEmpty then "" else s!" (full set rejected: {rs rj})")
    emit r.j "HIT" k n m ms l t (toJson a) (.arr (hs.map fun (i, h) => hj i h false))
      (if rj.isEmpty then .null else .arr (rsj rj))
    return { r with hit := r.hit.push l, hn := r.hn.insert n }
  | (none, o, rj) =>
    if !rj.isEmpty || !ar.isEmpty then
      let l := "; ".intercalate ((rj.map fun x => rs #[x]) ++ ar.map fun x => s!"#{x.1} {x.2.1} alone: {rs x.2.2}").toList
      emit r.j "REJECT" k n m ms s!"REJECT {k} {u} [{m}] {ms} ms: {l}"
        (w := .arr (rsj rj ++ ar.flatMap fun x => rsj x.2.2 [("i", x.1), ("text", x.2.1)]))
      return { r with rj := r.rj + 1 }
    if o then
      emit r.j "TIMEOUT" k n m ms s!"TIMEOUT {k} {u} {ms} ms"
      return { r with to := r.to + 1 }
    emit r.j "MISS" k n m ms s!"MISS {k} {u} {ms} ms"
    return r

def tierA (ps : List Name) (ts : Array Expr) (r : R) (n m : Name) (ci : ConstantInfo) : MetaM R := do
  let .defnInfo _ := ci | return r
  let t ← whnfR ci.type
  unless ts.contains t do return r
  forallTelescope t fun xs _ => do
    let b ← unf ps dA (mkAppN (mkConst n (ci.levelParams.map mkLevelParam)) xs)
    check r "A" n m xs (conj (← whnfR b)) ci.levelParams hbA

def tierP (ps : List Name) (ts : Array Expr) (r : R) (n m : Name) (ci : ConstantInfo) : MetaM R := do
  match ci with
  | .defnInfo _ => if ts.contains (← whnfR ci.type) then return r
  | .inductInfo v => unless v.ctors.length == 1 && v.numIndices == 0 do return r
  | _ => return r
  forallTelescope ci.type fun xs b => do
    unless b.isProp do return r
    let e := mkAppN (mkConst n (ci.levelParams.map mkLevelParam)) xs
    let e ← if ci.isDefinition then unf ps dA e else pure e
    check r "P" n m xs #[e] ci.levelParams hbA

def part (xs : Array Expr) : MetaM (Array Expr × Array Expr) := do
  let mut vs := #[]
  let mut hs := #[]
  for i in [0:xs.size] do
    let x := xs[i]!
    let d ← (xs.extract (i + 1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
    if (← isProp (← inferType x)) && !d then hs := hs.push x else vs := vs.push x
  return (vs, hs)

def und (a b : R) : Bool := a.to > b.to || a.rj > b.rj

def tierB (ps : List Name) (w : Bool) (r : R) (n m : Name) (ci : ConstantInfo) : MetaM R := do
  let .thmInfo _ := ci | return r
  if ← skipped ps m then return r.skip "skipped module"
  forallTelescope ci.type fun xs b => do
    if b.isConstOf ``False then return r.skip "False conclusion"
    let (ys, hs) ← part xs
    if hs.isEmpty then return r.skip "no Prop binder"
    let mut ts := #[]
    let mut us := #[]
    let mut os := #[]
    for h in hs do
      let t ← inferType h
      if mb t > nB then return r.skip "byte literal"
      ts := ts.push (← unf ps dB t)
      us := us.push (← unf ps dB t true)
      os := os.push t
    if w then return ← check r "B3" n m ys os ci.levelParams hbB
    let r' ← check r "B" n m ys ts ci.levelParams hbB
    if !und r' r then return r'
    let r2 ← if us == ts then pure r' else check { r' with to := r.to, rj := r.rj, sc := r.sc } "B2" n m ys us ci.levelParams hbB
    if !und r2 r || os == us then return r2
    check { r2 with to := r.to, rj := r.rj, sc := r.sc } "B3" n m ys os ci.levelParams hbB

partial def walk (ps ls : List Name) (w : Bool) (n m : Name) (d : Nat) (p : String) (vs hs us os : Array Expr) (h0 : Nat) (b : Expr) (r : R) :
    MetaM R := do
  let b ← whnfCore b
  if b.isForall then
    return ← forallTelescope b fun ys c => do
      let (ws, gs) ← part ys
      let mut hs' := hs
      let mut us' := us
      let mut os' := os
      for g in gs do
        let t ← inferType g
        if mb t > nB then return r.skip "byte literal"
        hs' := hs'.push (← unf ps dB t)
        us' := us'.push (← unf ps dB t true)
        os' := os'.push t
      let vs' := vs ++ ws
      let mut r := r
      if hs'.size > hs.size && hs'.size > h0 && !(← whnfCore c).isConstOf ``False then
        let k := r.hit.size
        let r0 := r
        if w then
          r ← check r s!"C3{p}" n m vs' os' ls hbB
        else
          r ← check r s!"C{p}" n m vs' hs' ls hbB
          if und r r0 && us' != hs' then r ← check { r with to := r0.to, rj := r0.rj, sc := r0.sc } s!"C2{p}" n m vs' us' ls hbB
          if und r r0 && os' != us' then r ← check { r with to := r0.to, rj := r0.rj, sc := r0.sc } s!"C3{p}" n m vs' os' ls hbB
        if r.hit.size > k then return r
      walk ps ls w n m d p vs' hs' us' os' h0 c r
  if let some (a, q) := b.and? then
    return ← walk ps ls w n m d p vs hs us os h0 q (← walk ps ls w n m d p vs hs us os h0 a r)
  if b.isAppOfArity ``Exists 2 then
    let f := b.appArg!
    return ← withLocalDeclD `w (b.getArg! 0) fun x => walk ps ls w n m d p (vs.push x) hs us os h0 (f.beta #[x]) r
  if d == 0 then return r
  let .const c us0 := b.getAppFn | return r
  match (← getEnv).find? c with
  | some (.inductInfo v) =>
    unless c != ``Iff && v.numIndices == 0 && v.ctors.length == 1 && (← isProp b) do return r
    let some ci := (← getEnv).find? v.ctors[0]! | return r
    let t ← instantiateForall (← instantiateTypeLevelParams ci.toConstantVal us0) (b.getAppArgs.extract 0 v.numParams)
    forallTelescope t fun fs _ => do
      let mut r := r
      let mut vs' := vs
      for f in fs do
        let ft ← inferType f
        if ← isProp ft then r ← walk ps ls w n m (d - 1) s!"{p}>{c}" vs' hs us os h0 ft r
        vs' := vs'.push f
      return r
  | some (.defnInfo _) =>
    match ← unfoldDefinition? b with
    | some b' => walk ps ls w n m (d - 1) s!"{p}>{c}" vs hs us os h0 b' r
    | none => return r
  | _ => return r

def tierC (ps : List Name) (w : Bool) (r : R) (n m : Name) (ci : ConstantInfo) : MetaM R := do
  let .thmInfo _ := ci | return r
  if r.hn.contains n || (← skipped ps m) then return r
  forallTelescope ci.type fun xs b => do
    if b.isConstOf ``False then return r
    let (ys, hs) ← part xs
    let mut ts := #[]
    let mut us := #[]
    let mut os := #[]
    for h in hs do
      let t ← inferType h
      if mb t > nB then return r
      ts := ts.push (← unf ps dB t)
      us := us.push (← unf ps dB t true)
      os := os.push t
    walk ps ci.levelParams w n m dC "" ys ts us os ts.size b r

def nU : Nat := 32
def hbU : Nat := 4000

def prf (t : Expr) : MetaM (Option Expr) := do
  let .ok s := Parser.runParserCategory (← getEnv) `tactic "first | rfl | trivial | (simp; done) | omega | (dsimp only; omega)" | return none
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hbU * 1000 }) do
      let g ← mkFreshExprMVar t
      let rs ← Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.withoutRecover (evalTactic s))
      unless rs.isEmpty do return none
      let p ← instantiateMVars g
      if p.hasMVar || p.hasSorry then return none
      return some p)
    fun _ => pure none

def dflt? (t : Expr) : MetaM (Option Expr) := do
  try return some (← mkDefault t) catch _ => return none

def ctx (ys : Array Expr) (t : Expr) : MetaM (Array Expr) :=
  ys.filterM fun y => withNewMCtxDepth do isDefEq (← inferType y) t

def flds (t : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let .const c us := t.getAppFn | return none
  let some (.inductInfo v) := (← getEnv).find? c | return none
  unless v.numIndices == 0 && !v.isRec do return none
  for k in v.ctors do
    let some ci := (← getEnv).find? k | return none
    let ct ← instantiateForall (← instantiateTypeLevelParams ci.toConstantVal us) (t.getAppArgs.extract 0 v.numParams)
    let ts ← forallTelescope ct fun xs _ => do
      let mut ts := #[]
      for x in xs do
        let ft ← inferType x
        if ft.hasAnyFVar (xs.contains <| .fvar ·) then return none
        ts := ts.push ft
      return some ts
    let some ts := ts | continue
    if v.ctors.length == 1 || ts.isEmpty then
      return some (mkAppN (mkConst k us) (t.getAppArgs.extract 0 v.numParams), ts)
  return none

partial def neu (ys : Array Expr) (t : Expr) (d : Nat := 3) : MetaM (Option Expr) := do
  let t ← whnfR (← instantiateMVars t)
  if let some y := (← ctx ys t)[0]? then return some y
  if let some e ← dflt? t then return some e
  if d == 0 || (← isProp t) then return none
  let some (k, ts) ← flds t | return none
  let mut ns := #[]
  for ft in ts do
    let some e ← neu ys ft (d - 1) | return none
    ns := ns.push e
  return some (mkAppN k ns)

def bigT (t : Expr) : Bool :=
  t.isConstOf ``Nat || t.isConstOf ``ByteArray || t.isAppOfArity ``Array 1 || t.isAppOfArity ``List 1

def sz (g : Expr) : MetaM Expr := do
  let t ← whnfR (← inferType g)
  if t.isConstOf ``Nat then return g
  if t.isConstOf ``ByteArray then return ← mkAppM ``ByteArray.size #[g]
  if t.isAppOfArity ``Array 1 then return ← mkAppM ``Array.size #[g]
  mkAppM ``List.length #[g]

partial def bigs (t : Expr) (d : Nat := 3) : MetaM (Array Expr) := do
  let t ← whnfR (← instantiateMVars t)
  if t.hasLooseBVars || t.hasMVar then return #[]
  if bigT t then return #[t]
  if d == 0 || (← isProp t) then return #[]
  let some (_, ts) ← flds t | return #[]
  let mut r := #[]
  for ft in ts do
    for x in ← bigs ft (d - 1) do
      unless ← r.anyM (isDefEq x) do r := r.push x
  return r

def base (t : Expr) : MetaM (Array Expr) := do
  let t ← whnfR t
  if t.isConstOf ``Nat then return #[mkNatLit 0]
  if t.isConstOf ``Bool then return #[mkConst ``true, mkConst ``false]
  if t.isAppOfArity ``Array 1 || t.isAppOfArity ``List 1 then
    let some d ← dflt? t | return #[]
    return #[d]
  return #[]

def adv (ys gs : Array Expr) (t : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← instantiateMVars t)
  let mut r ← ctx ys t
  r := r ++ (← ctx gs t) ++ (← base t)
  if ← isProp t then return r
  let .const c _ := t.getAppFn | return r
  let some (.inductInfo v) := (← getEnv).find? c | return r
  unless v.ctors.length == 1 do
    if let some d ← neu ys t then r := r.push d
    return r
  let some (k, ts) ← flds t | return r
  let mut ns := #[]
  for ft in ts do
    let some e ← neu ys ft | return r
    ns := ns.push e
  r := r.push (mkAppN k ns)
  for j in [0:ts.size] do
    for b in (← base ts[j]!) ++ (← ctx gs ts[j]!) do
      r := r.push (mkAppN k (ns.set! j b))
  return r

def rch (ps : List Name) (e : Expr) : MetaM (Array (Name × ConstantInfo)) := do
  let mut r := #[]
  let mut s : Array Name := #[]
  let mut q := e.getUsedConstants.toList
  let mut k := 0
  while k < 256 do
    let c :: t := q | break
    q := t
    k := k + 1
    if s.contains c then continue
    s := s.push c
    let some m ← modOf c | continue
    unless inScope ps m do continue
    let some ci := (← getEnv).find? c | continue
    unless ci.isDefinition do continue
    if (← getEnv).isProjectionFn c then continue
    r := r.push (c, ci)
    q := q ++ ((ci.value? true).map (·.getUsedConstants.toList)).getD []
  return r

def dcl (ps : List Name) (e : Expr) : MetaM (Array Name) :=
  return (← rch ps e).filterMap fun (c, _) => if c.isInternalDetail || isPrivateName c then none else some c

def op : Name → Option (Nat → Nat → Option Nat)
  | ``HAdd.hAdd | ``Nat.add => some fun x y => some (x + y)
  | ``HSub.hSub | ``Nat.sub => some fun x y => some (x - y)
  | ``HMul.hMul | ``Nat.mul => some fun x y => some (x * y)
  | ``HDiv.hDiv | ``Nat.div => some fun x y => some (x / y)
  | ``HMod.hMod | ``Nat.mod => some fun x y => some (x % y)
  | ``HPow.hPow | ``Nat.pow => some fun x y => if y * (x.log2 + 1) ≤ 65536 then some (x ^ y) else none
  | ``HShiftLeft.hShiftLeft | ``Nat.shiftLeft => some fun x y => if y ≤ 65536 then some (x <<< y) else none
  | ``HShiftRight.hShiftRight | ``Nat.shiftRight => some fun x y => some (x >>> y)
  | _ => none

partial def ev (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .mdata _ x => ev x
  | .const ``Nat.zero _ => some 0
  | _ => do
    let a := e.getAppArgs
    let c ← e.getAppFn.constName?
    if c == ``OfNat.ofNat && a.size == 3 && a[0]!.isConstOf ``Nat then return ← ev a[1]!
    if c == ``Nat.succ && a.size == 1 then return (← ev a[0]!) + 1
    let f ← op c
    unless (a.size == 2 && c.getPrefix == `Nat) || (a.size == 6 && a[0]!.isConstOf ``Nat && a[1]!.isConstOf ``Nat) do none
    f (← ev a[a.size - 2]!) (← ev a[a.size - 1]!)

def top (e : Expr) : MetaM Nat := do
  let r ← IO.mkRef 0
  e.forEach fun x => do
    if x.hasLooseBVars || x.hasFVar || x.hasMVar then return
    if let some v := ev x then r.modify (max · v)
  r.get

def lim (ps : List Name) (e : Expr) : MetaM Nat := do
  let mut b ← top e
  for (_, ci) in ← rch ps e do
    if let some v := ci.value? true then b := max b (← top v)
  return b + 1

partial def inst (ys gs : Array Expr) (h t : Expr) : MetaM (Array Expr) := do
  let (ms, _, _) ← forallMetaTelescopeReducing t
  let rec go (i : Nat) (acc : Array Expr) : MetaM (Array Expr) := do
    if acc.size ≥ nU then return acc
    if i == ms.size then
      let s ← saveState
      for m in ms do
        if ← m.mvarId!.isAssigned then continue
        let ty ← instantiateMVars (← inferType m)
        unless (← isProp ty) && !ty.hasMVar do s.restore; return acc
        let some p ← prf ty | s.restore; return acc
        m.mvarId!.assign p
      let e ← instantiateMVars (mkAppN h ms)
      let ok ← if e.hasMVar then pure false else
        tryCatchRuntimeEx (do Meta.check e; pure true) fun _ => pure false
      s.restore
      return if ok then acc.push e else acc
    let m := ms[i]!
    let ty ← instantiateMVars (← inferType m)
    if (← m.mvarId!.isAssigned) || (← isProp ty) then return ← go (i + 1) acc
    let mut acc := acc
    for c in ← adv ys gs ty do
      let s ← saveState
      if ← isDefEq m c then acc ← go (i + 1) acc
      s.restore
    return acc
  go 0 #[]

def giant {α} (B : Nat) : List Expr → Array Expr → Array Expr → (Array Expr → Array Expr → MetaM α) → MetaM α
  | [], gs, hg, k => k gs hg
  | t :: ts, gs, hg, k =>
    withLocalDeclD `G t fun g => do
      let c ← mkAppM ``LE.le #[mkNatLit B, ← sz g]
      withLocalDeclD `hG c fun h => giant B ts (gs.push g) (hg.push h) k

def tierU (ps : List Name) (r : R) (n m : Name) (ci : ConstantInfo) : MetaM R := do
  let .thmInfo _ := ci | return r
  if r.hn.contains n || (← skipped ps m) then return r
  let qs := ps.map (·.getRoot)
  let B0 ← lim qs ci.type
  forallTelescope ci.type fun xs b => do
    if b.isConstOf ``False then return r
    let (ys, hs) ← part xs
    let mut r := r
    for i in [0:hs.size] do
      let h := hs[i]!
      let t ← whnfR (← inferType h)
      unless t.isForall do continue
      let ts ← forallTelescopeReducing t fun zs _ => do
        let mut ts := #[]
        for z in zs do
          let zt ← inferType z
          if (← isProp zt) || zt.hasAnyFVar (zs.contains <| .fvar ·) then continue
          for x in ← bigs zt do
            unless ← ts.anyM (isDefEq x) do ts := ts.push x
        return ts
      let B := max B0 (← lim qs t)
      r ← giant B ts.toList #[] #[] fun gs hg => do
        let mut r := r
        for e in ← inst ys gs h t do
          let b ← inferType e
          if mb b > nB then continue
          let k := r.hit.size
          xd.set (← dcl qs b)
          r ← check r s!"U#{i + 1}" n m (ys ++ gs) ((← hg.mapM inferType).push b) ci.levelParams hbB
          xd.set #[]
          if r.hit.size > k then
            out s!"INST U#{i + 1} {privateToUserName n}: {← pp e}"
            return r
        return r
      if r.hn.contains n then return r
    return r

def internal (e : Environment) (n : Name) : Bool :=
  (declFromEqLikeName e n).isSome || (privateToUserName n).components.any (·.isInternalDetail)

def safe (r : R) (n : Name) (x : MetaM R) : MetaM R :=
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) x) fun ex => do
    out s!"ERROR {privateToUserName n}: {((← ex.toMessageData.toString).replace "\n" " ").take 200}"
    return r.skip "error"

def scan (ps : List Name) (w j : Bool) : MetaM R := do
  let e ← getEnv
  let ts ← (← labelled `vacuity_pre).mapM fun n => whnfR (mkConst n)
  let ns ← sco ps
  let mut cs : Array (Name × Name × ConstantInfo) := #[]
  for i in [0:e.header.moduleNames.size] do
    let m := e.header.moduleNames[i]!
    unless inScope ps m do continue
    for n in e.header.moduleData[i]!.constNames do
      if internal e n then continue
      if !ns.isEmpty && !ns.contains n then continue
      let some ci := e.find? n | continue
      cs := cs.push (n, m, ci)
  cs := cs.qsort (fun a b => a.1.toString < b.1.toString)
  out s!"SCAN {ps.filter (!ns.contains ·)}: {cs.size} decls{if ns.isEmpty then "" else s!" (only {ns.length} named)"}"
  let mut r : R := { j }
  for (n, m, ci) in cs do r ← safe r n (tierA ps ts r n m ci)
  for (n, m, ci) in cs do r ← safe r n (tierP ps ts r n m ci)
  for (n, m, ci) in cs do r ← safe r n (tierB ps w r n m ci)
  for (n, m, ci) in cs do r ← safe r n (tierC ps w r n m ci)
  for (n, m, ci) in cs do r ← safe r n (tierU ps r n m ci)
  return r

def need (ci : ConstantInfo) : MetaM Nat :=
  forallTelescope ci.type fun xs _ => do
    let mut k := 0
    for i in [0:xs.size] do
      let x := xs[i]!
      let d ← (xs.extract (i + 1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
      if (← isProp (← inferType x)) && !d then k := i + 1
    return k

def hbS : Nat := 4000
def nS : Nat := 96

def aux (e : Environment) (n : Name) : Bool :=
  internal e n || isAuxRecursor e n || isNoConfusion e n || e.isProjectionFn n ||
    [`congr_simp, `brecOn, `binductionOn, `below].any (n.getString! == ·.toString)

def disch (t : Expr) : MetaM Bool :=
  withoutModifyingState do
    tryCatchRuntimeEx
      (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hbS * 1000 }) do
        let g ← mkFreshExprMVar t
        let s ← `(tactic| first | decide | rfl | trivial | (simp_all; done) | omega | (simp_all <;> omega) |
          (repeat' constructor) <;> first | decide | rfl | trivial | omega | (simp_all; done) | (simp_all <;> omega))
        let rs ← Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.withoutRecover (evalTactic s))
        let p ← instantiateMVars g
        return rs.isEmpty && !p.hasSorry && !p.hasMVar)
      fun _ => return false

partial def solve (t : Expr) : MetaM Unit := do
  let t ← tryCatchRuntimeEx (do whnf (← instantiateMVars t)) fun _ => instantiateMVars t
  if let some (_, a, b) := t.eq? then
    if a.hasMVar || b.hasMVar then discard <| try isDefEq a b catch _ => pure false
  else if let some (a, b) := t.and? then
    solve a
    solve b
  else if t.isAppOfArity ``Or 2 then
    let s ← saveState
    solve (t.getArg! 0)
    if (← instantiateMVars (t.getArg! 0)).hasMVar || !(← disch (← instantiateMVars (t.getArg! 0))) then
      s.restore
      solve (t.getArg! 1)

def dflt (o : Nat) (ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  if ty.hasMVar then return none
  if o > 0 then
    let v := [1, 2, 7][o - 1]!
    if ty.isConstOf ``Nat then return some (mkNatLit v)
    if let some x ← (try some <$> mkAppOptM ``OfNat.ofNat #[ty, mkRawNatLit v, none] catch _ => pure none) then return some x
  if (← isClass? ty).isSome then return (← try some <$> synthInstance ty catch _ => pure none)
  try some <$> mkAppOptM ``Inhabited.default #[ty, none] catch _ => pure none

def cands (vs : Array (Name × Expr)) (ty : Expr) : MetaM (Array Expr) := do
  let ty ← instantiateMVars ty
  let some c := ty.getAppFn.constName? | return #[]
  let mut r := #[]
  for (n, t) in vs do
    if r.size ≥ 12 then break
    if t.getAppFn.constName? != some c then continue
    if ← withReducible (isDefEq ty t) then r := r.push (mkConst n)
  return r

def fin (vs : Array (Name × Expr)) (ms : Array Expr) (hs : Array Expr) : MetaM Bool := do
  for o in [0:16] do
    let s ← saveState
    for h in hs do solve (← inferType h)
    let mut any : Bool := o < 4
    if o ≥ 4 then
      for m in ms do
        if hs.contains m || (← m.mvarId!.isAssigned) then continue
        let cs ← cands vs (← inferType m)
        if o - 4 < cs.size then
          if ← isDefEq m cs[o - 4]! then
            any := true
            for h in hs do solve (← inferType h)
    if !any then s.restore; break
    for h in hs do solve (← inferType h)
    let mut ok := true
    for m in ms do
      if hs.contains m || (← m.mvarId!.isAssigned) then continue
      let ty ← inferType m
      if ← isProp ty then ok := false; break
      let some v ← dflt (if o < 4 then o else 0) ty | ok := false; break
      unless ← isDefEq m v do ok := false; break
    if ok then
      for h in hs do solve (← inferType h)
      for h in hs do
        let t ← instantiateMVars (← inferType h)
        if t.hasMVar || !(← disch t) then ok := false; break
    if ok then return true
    s.restore
  return false

partial def dfs (vs : Array (Name × Expr)) (ms : Array Expr) (fs : Array (Name × Name)) (b : IO.Ref Nat) (hs : List Expr) (us : Array Name) (lf : Array Expr) :
    MetaM (Option (Array Name)) := do
  match hs with
  | [] => return if ← fin vs ms lf then some us else none
  | h :: hs =>
    let t ← whnfR (← instantiateMVars (← inferType h))
    if let .const c _ := t.getAppFn then
      for (f, fc) in fs do
        if fc != c || (← b.get) == 0 then continue
        b.modify (· - 1)
        let s ← saveState
        let ok ← tryCatchRuntimeEx (do
          let fci ← getConstInfo f
          let ft ← instantiateTypeLevelParams fci.toConstantVal (← fci.levelParams.mapM fun _ => mkFreshLevelMVar)
          let (_, _, ft) ← forallMetaTelescope ft
          withTheReader Core.Context (fun c => { c with maxHeartbeats := hbS * 1000 }) <| withCurrHeartbeats <| isDefEq t ft)
          fun _ => pure false
        if ok then
          if let some r ← dfs vs ms fs b hs (us.push f) lf then return some r
        s.restore
    dfs vs ms fs b hs us (lf.push h)

def plaus (ci : ConstantInfo) (k : Nat) : MetaM (Option String) := do
  let .ok s := Parser.runParserCategory (← getEnv) `tactic "plausible (config := { numInst := 300, maxSize := 40 })" | return none
  forallBoundedTelescope ci.type k fun xs _ => do
    let (ys, hs) ← part xs
    let t ← goal ys (← hs.mapM inferType)
    withoutModifyingState do
      tryCatchRuntimeEx
        (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 5 * hbS * 1000 }) do
          let g ← mkFreshExprMVar t
          discard <| Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.withoutRecover (evalTactic s))
          return none)
        fun ex => do
          let m ← ex.toMessageData.toString
          return if has m "Found a counter-example!" then some (msg ((m.replace "Found a counter-example!" "").replace "-------------------" "")) else none

def synth (vs : Array (Name × Expr)) (fs : Array (Name × Name)) (ci : ConstantInfo) (k : Nat) : MetaM (Option (Array Name)) :=
  withoutModifyingState do
    let (ms, _, _) ← forallMetaBoundedTelescope ci.type k
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 50 * hbS * 1000 }) <| withCurrHeartbeats do
    let mut hs := #[]
    for i in [0:ms.size] do
      let d ← (ms.extract (i + 1) ms.size).anyM fun y => return ((← inferType y).findMVar? (· == ms[i]!.mvarId!)).isSome
      if (← isProp (← inferType ms[i]!)) && !d then hs := hs.push ms[i]!
    dfs vs ms fs (← IO.mkRef nS) hs.toList #[] #[]

def witness (ps : List Name) : MetaM Unit := do
  discard <| sco ps
  let e ← getEnv
  let mut cs : Array (Name × Name × ConstantInfo) := #[]
  for i in [0:e.header.moduleNames.size] do
    let m := e.header.moduleNames[i]!
    unless inScope ps m do continue
    for n in e.header.moduleData[i]!.constNames do
      let some ci := e.find? n | continue
      cs := cs.push (n, m, ci)
  let mut nd : Std.HashMap Name Nat := {}
  let mut fs : Array (Name × Name) := #[]
  let mut vs : Array (Name × Expr) := #[]
  for (n, _, ci) in cs do
    if ci matches .defnInfo _ && ci.levelParams.isEmpty && !aux e n && !(← isInstance n) && !ci.type.isForall then
      if let some _ := ci.type.getAppFn.constName? then
        unless ← isProp ci.type do vs := vs.push (n, ci.type)
    unless ci matches .thmInfo _ && !aux e n do continue
    let k ← try need ci catch _ => pure 0
    if k > 0 then nd := nd.insert n k
    else
      let h ← try forallTelescope ci.type fun _ b => do
          let .const c _ := (← whnfR b).getAppFn | return none
          return some c
        catch _ => pure none
      if let some c := h then fs := fs.push (n, c)
  let mut us : Std.HashSet Name := {}
  let mut wd : Std.HashMap Name Name := {}
  for (n, _, ci) in cs do
    let some v := ci.value? true | continue
    let (_, (u, w)) ← (v.forEach fun s => do
      let .const c _ := s.getAppFn | return
      let some k := nd[c]? | return
      if c == n then return
      modify fun (u, w) => (u.insert c, if !s.hasLooseBVars && !s.hasFVar && s.getAppNumArgs ≥ k && !w.contains c then w.insert c n else w)
      : StateT (Std.HashSet Name × Std.HashMap Name Name) MetaM Unit).run (us, wd)
    us := u
    wd := w
  let mut nw := 0
  let mut nsat := 0
  let mut nun := 0
  for (n, m, ci) in cs.qsort (fun a b => a.1.toString < b.1.toString) do
    let some k := nd[n]? | continue
    if wd.contains n then nw := nw + 1; continue
    let l := if us.contains n then "used" else "leaf"
    let u := privateToUserName n
    let v ← tryCatchRuntimeEx (withCurrHeartbeats do
        if let some f ← tryCatchRuntimeEx (synth vs fs ci k) fun _ => pure none then
          out s!"SAT {l} {u} [{m}] via {f.toList.map privateToUserName}"
          return 1
        if let some w ← tryCatchRuntimeEx (plaus ci k) fun _ => pure none then
          out s!"SAT {l} {u} [{m}] by test:{w}"
          return 1
        let hs ← forallTelescope ci.type fun xs _ => do
          let (_, hs) ← part (xs.extract 0 k)
          hs.mapM fun h => do pp (← inferType h)
        out s!"NOWITNESS {l} {u} [{m}]: {"; ".intercalate hs.toList}"
        return 0)
      fun ex => do
        out s!"NOWITNESS {l} {u} [{m}]: error {msg (← ex.toMessageData.toString)}"
        return 0
    if v == 1 then nsat := nsat + 1 else nun := nun + 1
  out s!"WITNESS {ps}: {nd.size} theorems with hypotheses, {nw} applied to a closed instance, {nsat} synthesized, {nun} without witness, {fs.size} closed facts, {vs.size} closed values"

syntax (name := vacuityWitness) "#vacuity_witness" ident+ : command

@[command_elab vacuityWitness] def elabWitness : CommandElab := fun s => liftTermElabM do
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <| witness (s[1].getArgs.toList.map (·.getId))

syntax (name := vacuity) "#vacuity" (&"json")? (&"raw")? ident+ : command

@[command_elab vacuity] def elabVacuity : CommandElab := fun s => liftTermElabM do
  let j := !s[1].isNone
  let w := !s[2].isNone
  let ps := s[3].getArgs.toList.map (·.getId)
  let t0 ← IO.monoMsNow
  let r ← scan ps w j
  let sk := ", ".intercalate (r.sk.toList.map fun (k, n) => s!"{k} {n}")
  out s!"DONE {ps}: scanned {r.sc}, hits {r.hit.size}, rejected {r.rj}, timed out {r.to}, skipped [{sk}], {(← IO.monoMsNow) - t0} ms"

end Vacuity
