import Lean
open Lean Meta

def std : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def opt : Options := ({} : Options).setBool `linter.all false

def nm (n : Name) : String := (privateToUserName n).toString

def js (s : NameMap String) (m : Option Name) (l : Option Nat) (d : Option String) (k : String) (a : List (String × Json)) : String :=
  let f := m.map fun m => (s.find? m).getD ((m.toString false).replace "." "/" ++ ".lean")
  (Json.mkObj ([("file", toJson f), ("line", toJson l), ("def", toJson d), ("kind", toJson k)] ++ a)).compress

def mods : IO (Array (Name × System.FilePath × Option System.FilePath)) := do
  let d ← IO.FS.realPath (← IO.currentDir)
  let h (ps : List System.FilePath) : IO (List System.FilePath) := do
    let ps ← (← ps.filterM (·.pathExists)).mapM (IO.FS.realPath ·)
    return (ps.foldl (fun a p => if a.contains p then a else a ++ [p]) []).filter fun p =>
      d.components.isPrefixOf p.components && !(p.components.drop d.components.length).contains "packages"
  let ss ← h ((((← IO.getEnv "LEAN_SRC_PATH").getD "").splitOn ":").map System.FilePath.mk)
  let ss := if ss.isEmpty then [d] else ss
  let os ← h (← searchPathRef.get)
  let w (s p : System.FilePath) : IO Bool := do
    if p == s then return true
    if (p.fileName.getD "").startsWith "." || ss.contains p then return false
    return !(← (p / "lakefile.toml").pathExists) && !(← (p / "lakefile.lean").pathExists)
  let mut r := #[]
  for s in ss do
    for p in ← s.walkDir (w s) do
      if p.extension != some "lean" || p.fileName == some "lakefile.lean" || (← p.isDir) then continue
      let n := ((p.withExtension "").components.drop s.components.length).foldl Name.mkStr .anonymous
      if r.any (·.1 == n) then continue
      r := r.push (n, p, ← (os.map (modToFilePath · n "olean")).findM? (·.pathExists))
  return r.qsort (·.1.toString < ·.1.toString)

-- a largest set of modules that can be imported together: two executables may both define `main`
partial def pick (ms : Array (Name × System.FilePath × System.FilePath)) : IO (Array Name) := do
  let ds ← ms.mapM fun (n, _, p) => return (n, (← readModuleData p).1)
  let dm : NameMap ModuleData := ds.foldl (fun a (n, d) => a.insert n d) {}
  let o ← IO.mkRef ({} : NameMap (Name × ConstantInfo))
  let st ← IO.mkRef ({} : NameMap Bool)
  let rec go (n : Name) : IO Bool := do
    if let some b := (← st.get).find? n then return b
    let some d := dm.find? n | return true
    st.modify (·.insert n true)
    let mut b := true
    for i in d.imports do if !(← go i.module) then b := false
    if b then
      let m ← o.get
      let cs := (d.constNames.zip d.constants).filter fun (n, _) => !isPrivateName n
      let x := cs.findSome? fun (n, i) => (m.find? n).bind fun (k, j) =>
        if (i matches .thmInfo _ | .axiomInfo _) && (j matches .thmInfo _ | .axiomInfo _) && i.type == j.type then none else some (n, k)
      if let some (x, k) := x then
        b := false
        IO.eprintln s!"skipped {n}: {x} is also in {k}"
      else o.set (cs.foldl (fun a (x, i) => a.insert x (n, i)) m)
    st.modify (·.insert n b)
    return b
  ms.filterMapM fun (n, _) => return if ← go n then some n else none

def user (e : Environment) (n : Name) : MetaM Bool := do
  if (privateToUserName n).isInternalDetail || isReservedName e n then return false
  return (← findDeclarationRanges? n).isSome

def bfs (g : Array (Array Nat)) (s : Array Nat) : Std.HashSet Nat := Id.run do
  let mut r := {}
  let mut q := s
  while !q.isEmpty do
    let i := q.back!
    q := q.pop
    if r.contains i then continue
    r := r.insert i
    for j in g[i]! do if !r.contains j then q := q.push j
  return r

def rev (g : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let mut r := Array.replicate g.size #[]
  for (a, i) in g.zipIdx do for j in a do r := r.modify j (·.push i)
  return r

def cst (e : Option Expr) : Array Name := (e.map (·.getUsedConstants)).getD #[]

def val (i : ConstantInfo) : Array Name := cst (i.value? (allowOpaque := true))

def ctr (e : Environment) (i : ConstantInfo) : Array Name := match i with
  | .inductInfo v => v.ctors.toArray.flatMap fun c => cst ((e.find? c).map (·.type))
  | _ => #[]

-- axioms behind the constants of dependencies: a whole mutual inductive block is one node, so nothing is cyclic
def deep (e : Environment) (rs : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let rp (n : Name) : Name := match e.find? n with
    | some (.ctorInfo v) => (e.find? v.induct).elim n fun i => i.inductiveVal!.all.headD n
    | some (.recInfo v) => v.all.headD n
    | some (.inductInfo v) => v.all.headD n
    | _ => n
  let mut z : Std.HashSet Name := {}
  let mut m : Std.HashMap Name (Array Name) := {}
  for r in rs do
    let mut s : Array (Name × Option (Array Name)) := #[(rp r, none)]
    while !s.isEmpty do
      let (n, o) := s.back!
      s := s.pop
      if let some ds := o then
        if m.isEmpty then continue
        let a := ds.foldl (fun a d => (m.getD d #[]).foldl (fun a x => if a.contains x then a else a.push x) a) (m.getD n #[])
        if !a.isEmpty then m := m.insert n a
        continue
      if z.contains n then continue
      z := z.insert n
      let some i := e.find? n | continue
      if i.isAxiom && !std.contains n then m := m.insert n #[n]
      let bs := match i with
        | .inductInfo v => v.all.toArray.filterMap (e.find? ·)
        | _ => #[i]
      let ds := bs.flatMap fun i => (cst i.type ++ val i ++ ctr e i).map rp
      s := s.push (n, some ds)
      for d in ds do if !z.contains d then s := s.push (d, none)
  return rs.foldl (fun a r => (m[rp r]?).elim a (a.insert r ·)) {}

def knd (e : Environment) (n : Name) (i : ConstantInfo) (u : Bool) : MetaM (Bool × Bool × Bool) := do
  let p := e.isProjectionFn n || isAuxRecursor e n || isNoConfusion e n
  if i matches .thmInfo _ then return (u && !p, false, false)
  if i matches .ctorInfo _ | .recInfo _ | .axiomInfo _ | .quotInfo _ then return (false, false, false)
  let aux := isMatcherCore e n || p || isInstanceCore e n || isInstanceCore e n.getPrefix || isClass e n
  tryCatchRuntimeEx (do
    if ← isProp i.type then return (u && !p, false, false)
    withReducible <| forallTelescopeReducing i.type fun xs b => do
      let w ← withDefault <| whnf b
      let a ← xs.anyM fun x => do
        let d ← x.fvarId!.getDecl
        return !d.binderInfo.isInstImplicit && !(← isProp d.type) && !(← withDefault <| whnf d.type).isSort
      return (false, u && !aux && a && (w.isProp || !w.isSort && !i.isInductive), !w.isSort && !i.isInductive)) fun _ =>
        return (false, u && !aux && !i.isInductive, !i.isInductive)

def roots (ms : Array (Name × System.FilePath × Option System.FilePath)) : IO (Array (Name × Nat)) := do
  let x : Std.HashMap Name Nat := ms.zipIdx.foldl (fun a ((n, _), i) => a.insert n i) {}
  let g ← ms.mapM fun (n, f, _) => do
    try return (← parseImports' (← IO.FS.readFile f) f.toString).imports.filterMap (x[·.module]?)
    catch _ =>
      IO.eprintln s!"no imports read from {n}"
      return #[]
  let h := rev g
  let rs := (Array.range ms.size).filter fun i => h[i]!.all (· == i)
  let ts := rs.map fun r => bfs g #[r]
  let c := (Array.range ms.size).map fun i => ts.countP (·.contains i)
  return (rs.zip ts).map fun (r, t) => (ms[r]!.1, (Array.range ms.size).countP fun i => t.contains i && c[i]! == 1)

def walk (s : NameMap String) (e : Environment) (is : NameSet) (v : Name → Bool) : MetaM (Array (String × String)) := do
  let mut cs : Array (Name × ConstantInfo × Bool) := #[]
  let mut x : Std.HashMap Name Nat := {}
  for (d, m) in e.header.moduleData.zip e.header.moduleNames do
    if !is.contains m then continue
    for (n, i) in d.constNames.zip d.constants do
      if x.contains n then continue
      x := x.insert n cs.size
      cs := cs.push (n, i, v m)
  let us ← cs.mapM fun (n, _) => user e n
  let k ← (cs.zip us).mapM fun ((n, i, _), u) => knd e n i u
  let l (a : Array Name) : Array Nat := a.filterMap (x[·]?)
  let ts := cs.map fun (_, i, _) => cst i.type ++ ctr e i
  let vs := cs.map fun (_, i, _) => val i
  let lb := (ts.zip vs).map fun (a, b) => (a ++ b).filter (!x.contains ·)
  let dp := deep e (lb.foldl (fun a b => b.foldl (·.insert ·) a) ({} : Std.HashSet Name)).toArray
  let ax := (dp.fold (fun a _ b => b.foldl (·.insert ·) a) ({} : NameSet)).toArray.qsort (·.toString < ·.toString)
  let g := (Array.range cs.size).map fun i => l (ts[i]! ++ vs[i]!) ++
    (Array.range ax.size).filterMap fun j => if lb[i]!.any fun n => (dp.getD n #[]).contains ax[j]! then some (cs.size + j) else none
  let h := rev (g ++ ax.map fun _ => #[])
  let sm := Compiler.CSimp.ext.getState e
  let st := bfs ((Array.range cs.size).map fun i =>
    if cs[i]!.2.1 matches .thmInfo _ then #[] else if k[i]!.1 then #[] else
    l (ts[i]! ++ if cs[i]!.2.1 matches .opaqueInfo _ then #[] else vs[i]!))
    (l ((Array.range cs.size).flatMap fun i => if k[i]!.1 then cst cs[i]!.2.1.type else #[]))
  let rn := bfs ((Array.range cs.size).map fun i =>
    let n := cs[i]!.1
    let r := Compiler.mkUnsafeRecName n
    l <| if !k[i]!.2.2 then #[] else if let some c := sm.map.find? n then #[c.toDeclName, c.thmName]
      else if let some m := Compiler.getImplementedBy? e n then #[m]
      else if isExtern e n then #[] else (x[r]?.elim vs[i]! (vs[·]!)).map fun m => (Compiler.isUnsafeRecName? m).getD m)
    (l #[`main] ++ (Array.range cs.size).filter fun i => (getExportNameFor? e cs[i]!.1).isSome)
  let mk (i : Nat) : List String :=
    let (n, c, _) := cs[i]!
    let o := c matches .opaqueInfo _
    let p := o && x.contains (Compiler.mkUnsafeRecName n)
    if !c.isAxiom && !us[i]! then [] else
    [(c.isAxiom, "axiom"), (p, "partial"), (o && !p, "opaque"), (c.isUnsafe && !c.isInductive && !c.isCtor, "unsafe"), (isExtern e n, "extern"),
      ((Compiler.getImplementedBy? e n).isSome, "implemented_by")].filterMap fun (b, s) => if b then some s else none
  let so (a : Array Nat) : Array Nat :=
    ((a.map fun i => (nm cs[i]!.1, cs[i]!.1.toString, i)).qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1).map (·.2.2)
  let al := so (Array.range cs.size)
  let tr := al.filterMap fun i => if (mk i).isEmpty then none else some (i, ",".intercalate (mk i))
  let run (i : Nat) := if rn.contains i then " runs" else ""
  let rc (i : Nat) (k : String) (a : List (String × Json)) : MetaM String := do
    let n := cs[i]!.1
    let m := (e.getModuleIdxFor? n).map (e.header.moduleNames[·.toNat]!)
    return js s m ((← findDeclarationRanges? n).map (·.range.pos.line)) (some (nm n)) k a
  let mut r := #[]
  let mut nt := 0
  let mut ta := cs.map fun _ => (#[] : Array String)
  let mut tt := ta
  let th (i : Nat) : Array Nat := (bfs h #[i]).toArray.filter fun j => j != i && j < cs.size && k[j]!.1
  for (n, j) in ax.zipIdx cs.size do for t in th j do ta := ta.modify t (·.push n.toString)
  for (i, m) in tr do
    let s := nm cs[i]!.1
    let u := th i
    for t in u do
      tt := tt.modify t (·.push s)
      if cs[i]!.2.1.isAxiom then ta := ta.modify t (·.push s)
    if cs[i]!.2.2 then
      nt := nt + 1
      let j ← rc i "TRUST" [("markers", toJson (mk i)), ("runs", toJson (rn.contains i)), ("theorems", toJson u.size)]
      r := r.push (s!"TRUST {s} {m}{run i} theorems={u.size}", j)
  let ur := al.filter fun i => cs[i]!.2.2 && k[i]!.2.1 && !st.contains i
  let (ra, rb) := ur.partition (rn.contains ·)
  for i in ra ++ rb do r := r.push (s!"UNREACHED {nm cs[i]!.1}{run i}", ← rc i "UNREACHED" [("runs", toJson (rn.contains i))])
  let used (i : Nat) : Bool := Id.run do
    let mut z : Std.HashSet Nat := {i}
    let mut q := h[i]!
    while !q.isEmpty do
      let j := q.back!
      q := q.pop
      if z.contains j then continue
      if us[j]! then return true
      z := z.insert j
      q := q ++ h[j]!
    return false
  let tp := al.filter fun i => cs[i]!.2.2 && k[i]!.1 && !used i
  let mut nc := 0
  for i in tp do
    let (a, t) := (ta[i]!, tt[i]!)
    let w (a : Array String) := ", ".intercalate a.toList
    if a.isEmpty && t.isEmpty then nc := nc + 1
    let s := s!"TOP {nm cs[i]!.1} " ++ if a.isEmpty && t.isEmpty then "clean" else s!"axioms=[{w a}] trust=[{w t}]"
    r := r.push (s, ← rc i "TOP" [("axioms", toJson a), ("trust", toJson t)])
  return r.push (s!"trust {nt}, unreached {ur.size} ({ra.size} runs), top {tp.size} ({nc} clean)", "")

unsafe def main (as : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let ms ← mods
  let d ← IO.FS.realPath (← IO.currentDir)
  let src : NameMap String := ms.foldl (fun a (n, f, _) => a.insert n (System.mkFilePath (f.components.drop d.components.length)).toString) {}
  let o := as.contains "--json"
  let ps := (as.filter (· != "--json")).map String.toName
  let v (n : Name) := ps.isEmpty || ps.any (·.isPrefixOf n)
  for p in ps do if !ms.any fun m => p.isPrefixOf m.1 then throw <| IO.userError s!"no module of the project starts with {p}"
  let bs := ms.filterMap fun (n, f, o) => o.map (n, f, ·)
  if bs.isEmpty then throw <| IO.userError s!"{← IO.currentDir} has no built modules: run `lake build`"
  let old ← bs.filterM fun (_, s, o) => return (← s.metadata).modified > (← o.metadata).modified
  let is ← pick bs
  let l (s : String) (a : Array Name) := if a.isEmpty then pure () else IO.eprintln s!"{s} {a.size}: {" ".intercalate (a.map toString).toList}"
  let ub := ms.filterMap fun (n, _, o) => if o.isNone then some n else none
  l "not built" ub
  l "older than the source" (old.map (·.1))
  l "not loaded" ((bs.map (·.1)).filter (!is.contains ·))
  let rs := (← roots ms).filter (v ·.1)
  enableInitializersExecution
  let e ← importModules (is.map ({ module := · })) opt (trustLevel := 1024) (leakEnv := true) (loadExts := true)
  let (r, _) ← ((walk src e (is.foldl (·.insert ·) {}) v).run' {} {}).toIO { fileName := "", fileMap := default, options := opt, maxHeartbeats := 0, maxRecDepth := 1000 } { env := e }
  let ub := ub.filter v
  let pr (s j : String) := IO.println (if o then j else s)
  for (s, j) in r.pop do pr s j
  for (n, c) in rs do pr s!"ROOT {n} only={c}" (js src n none none "ROOT" [("module", toJson n.toString), ("only", toJson c)])
  for n in ub do pr s!"UNBUILT {n}" (js src n none none "UNBUILT" [("module", toJson n.toString)])
  (if o then IO.eprintln else IO.println) s!"{r.back!.1}, roots {rs.size}, unbuilt {ub.size}"
