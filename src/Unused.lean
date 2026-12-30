import Lean
open Lean Meta Elab

def sz : Nat := 2000
def lz : Nat := 400
def dl : Nat := 8
def hb : Nat := 300000
def nt : Nat := 40
def nw : Nat := 8

def lim (x : MetaM α) : MetaM (Except Exception α) := do
  let s ← saveState
  let n ← IO.getNumHeartbeats
  let r ← tryCatchRuntimeEx
    (.ok <$> withTheReader Core.Context ({ · with maxHeartbeats := hb, initHeartbeats := n }) x) fun e => return .error e
  s.restore
  return r

def cap (x : MetaM Bool) : MetaM Bool := return (← lim x) matches .ok true

def fin (g v : Expr) : MetaM Bool := do
  let v ← instantiateMVars v
  if v.hasMVar || v.hasSorry then return false
  let ls := (collectLevelParams (collectLevelParams {} g) v).params.toList
  let u ← mkAuxDeclName
  addDecl (.thmDecl { name := u, levelParams := ls, type := g, value := v })
  return !(← collectAxioms u).contains ``sorryAx

abbrev T := MVarId → MetaM (List MVarId)

def tac (t : Syntax) : T := fun m => return (← runTactic m t).1

def grd : T := fun m => do
  let p ← Grind.mkDefaultParams {}
  Grind.withProtectedMCtx p.config m fun m => do
    if (← Grind.main m p).hasFailed then failure
    return []
def omg : T := fun m => do tac (← `(tactic| omega)) m
def smp : T := fun m => do (← tac (← `(tactic| simp_all)) m).flatMapM omg
-- smart unfolding walks an unfolded body as a tree and checks no heartbeats: a tactic that evaluates runs without it
def ev (t : T) : T := fun m => withOptions (smartUnfolding.set · false) (t m)
def dcd : T := ev fun m => do tac (← `(tactic| decide)) m
def rf : T := ev fun m => do m.refl; return []

def alt (ts : List T) : T := fun m => do
  for t in ts do
    let s ← saveState
    let r ← observing? do
      let l ← t m
      if !l.isEmpty then failure
    if r.isSome then return []
    s.restore
  return [m]

-- `grind` normalizes `x * x` to `x ^ 2` but has no fact about its sign
def sqr : T := fun m => m.withContext do
  let r ← IO.mkRef (#[] : Array Expr)
  (← m.getType).forEach fun e => do
    if e.isAppOfArity ``HMul.hMul 6 && e.getArg! 0 == mkConst ``Int && e.appArg! == e.appFn!.appArg! &&
        !e.hasLooseBVars then
      r.modify fun a => if a.contains e.appArg! then a else a.push e.appArg!
  let a ← r.get
  if a.isEmpty then failure
  let hs ← a.mapM fun x => do
    let v := mkApp (mkConst ``Int.sq_nonneg) x
    return ({ userName := `q, type := ← inferType v, value := v } : Hypothesis)
  let (_, m) ← m.assertHypotheses hs
  grd m

-- closed terms of a small type that a goal is about: variables, and projections of variables
partial def few (m : Expr) : MetaM (Array (Expr × Nat)) := do
  let r ← IO.mkRef #[]
  let e ← getEnv
  let rec atm : Expr → Bool
    | .fvar _ => true
    | .proj _ _ x => atm x
    | .app f x => f.getAppFn.constName?.any e.isProjectionFn && atm x
    | _ => false
  m.forEach' fun x => do
    if x.hasLooseBVars || !atm x || (← r.get).any (·.1 == x) then return true
    let t ← whnfR (← inferType x)
    let some (.inductInfo v) := t.getAppFn.constName?.bind e.find? | return true
    if v.isRec || v.numIndices != 0 || v.ctors.length < 2 || (← isProp t) || isClass e v.name then return true
    let k ← v.ctors.mapM getConstInfoCtor
    if k.all (·.numFields == 0) && k.length ≤ 8 || [``Option, ``Except, ``Sum].contains v.name then r.modify (·.push (x, k.length))
    return true
  r.get

def csp : T := fun m => m.withContext do
  let mut b := 16
  let mut l := [m]
  for (x, n) in ← few (← m.getType) do
    if n > b then break
    b := b / n
    l := (← l.mapM fun m => m.withContext do
      let (a, m) ← m.generalize #[{ expr := x }]
      return (← m.cases a[0]!).toList.map (·.mvarId)).flatten
  if b == 16 then failure
  for m in l do if !(← alt [smp, omg, grd] m).isEmpty then failure
  return []

def pv (g : Expr) (ts : List T := [omg, smp, grd, sqr, csp, rf, dcd]) : MetaM Bool := withLCtx {} {} do
  let go (t : T) (b : Bool) : MetaM Bool := cap do
    let m ← mkFreshExprSyntheticOpaqueMVar g
    let i ← if b then (·.2) <$> m.mvarId!.intros else pure m.mvarId!
    if (← t i).isEmpty then fin g m else return false
  return (← ts.anyM (go · true)) || (← go dcd false)

def chk (g : Expr) : MetaM Bool := cap do check g; return true

def ment (e : Expr) (xs : Array Expr) : Bool := e.hasAnyFVar fun v => xs.contains (.fvar v)

-- fuel left after counting the nodes without sharing: a nested unfolding is a small DAG that no tactic can walk
partial def fuel : Nat → Expr → Nat
  | 0, _ => 0
  | n + 1, .app f a => fuel (fuel n f) a
  | n + 1, .lam _ d b _ | n + 1, .forallE _ d b _ => fuel (fuel n d) b
  | n + 1, .letE _ t v b _ => fuel (fuel (fuel n t) v) b
  | n + 1, .mdata _ b | n + 1, .proj _ _ b => fuel n b
  | n + 1, _ => n

structure S where
  p : Bool
  a : Nat
  k : Array (Nat × Name × Bool)
  f : Array (Nat × Name)
  deriving Inhabited

inductive K where
  | fn | pr | ind | bad
  deriving BEq, Inhabited

structure F where
  n : Name
  o : Nat × Nat
  k : K
  s : S
  deriving Inhabited

-- `i`: definitions to unfold, `p`: the predicates among them, `g`: structures of propositions, `u`: reverse edges
-- between constants, `h`: theorems with their clauses, filled on demand, `x`: the theorems that mention a constant,
-- also through a predicate
structure W where
  l : Name → Bool
  i : NameSet
  p : NameSet
  g : NameSet
  u : NameMap (List Name)
  h : Array (Name × Expr × IO.Ref (Option (Array Expr)))
  x : NameMap (List Nat)

-- a structure of propositions is the conjunction of its fields
def conj (w : W) (e : Expr) : MetaM Expr := do
  let v ← getEnv
  let .const n us := e.getAppFn | return e
  if !w.g.contains n then return e
  let c := getStructureCtor v n
  if e.getAppNumArgs != c.numParams then return e
  let t ← instantiateForall (c.type.instantiateLevelParams c.levelParams us) e.getAppArgs
  forallTelescope t fun xs _ => do
    let ts ← xs.mapM inferType
    if ts.isEmpty || ts.any (ment · xs) then return e
    return ts.pop.foldr mkAnd ts.back!

-- an operator on a local instance hides the function behind it: `a + b` is `P.add a b`
def red (w : W) (q : Name → Bool) (e : Expr) : MetaM Expr := do
  let v ← getEnv
  match e with
  | .const n us => if q n then instantiateValueLevelParams (← getConstInfo n) us else conj w e
  | .mdata _ b => return b
  | .app .. =>
    if let some i := e.getAppFn.constName?.bind v.getProjectionFnInfo? then
      if i.fromClass && (e.getAppArgs[i.numParams]?.any fun a => a.getUsedConstants.any fun n => w.l n && isInstanceCore v n) then
        return (← unfoldProjInst? e).getD e
    conj w e.headBeta
  | _ => return e

def zet (e : Expr) : MetaM Expr := if (e.find? (·.isLet)).isSome then zetaReduce e else return e

def unf (w : W) (q : Name → Bool) (z : Nat) (e : Expr) : MetaM Expr := do
  let v ← getEnv
  let h (e : Expr) := e.getUsedConstants.any fun n => q n || w.g.contains n || w.l n && isInstanceCore v n
  let mut e ← zet e
  for _ in [0:dl] do
    if !h e then break
    let r ← Meta.transform (← zet e) (post := fun e => return .done (← red w q e))
    if r == e || fuel z r == 0 then break
    e := r
  return e

def sg (t : Expr) : MetaM (Option S) := withReducible <| forallTelescopeReducing t fun xs b => do
  let w ← withDefault <| whnf b
  if w.isSort && !w.isProp || (← isProp b) then return none
  let k ← (Array.range xs.size).filterMapM fun i => do
    let d ← xs[i]!.fvarId!.getDecl
    let t := d.type
    if d.binderInfo.isInstImplicit || (← isProp t) || (← withDefault <| whnf t).isSort then return none
    if (← observing? do synthInstance (← mkAppM ``Subsingleton #[t])).isSome then return none
    return some (i, d.userName, d.binderInfo.isExplicit)
  let e ← getEnv
  let f ← match w.getAppFn.constName? with
    | some r =>
      if !isStructure e r then pure #[] else withLocalDeclD `o w fun o =>
        (getStructureFields e r).zipIdx.filterMapM fun (n, i) => do
          return if ← isProp (← inferType (← mkProjection o n)) then none else some (i, n)
    | none => pure #[]
  return some { p := w.isProp, a := xs.size, k, f }

partial def cls (e : Expr) : MetaM (Array Expr) := forallTelescope e fun xs b => do
  if let some (p, q) := b.and? then
    return (← cls (← mkForallFVars xs p)) ++ (← cls (← mkForallFVars xs q))
  for i in [0:xs.size] do
    if let some (p, q) := (← inferType xs[i]!).and? then
      let r := xs.extract (i + 1) xs.size
      if !ment (← mkForallFVars r b) #[xs[i]!] then
        return ← withLocalDeclsDND #[(`h, p), (`h, q)] fun hs => do
          cls (← mkForallFVars (xs.extract 0 i ++ hs ++ r) b)
  return #[e]

def W.at (w : W) (j : Nat) : MetaM (Name × Array Expr) := do
  let some (n, t, r) := w.h[j]? | return (.anonymous, #[])
  if let some a := ← r.get then return (n, a)
  let a ← tryCatchRuntimeEx (do cls (← unf w w.p.contains sz t)) fun _ => return #[t]
  r.set (some a)
  return (n, a)

-- a clause of a theorem about one function: binders of the precondition, outputs, the applications they
-- stand for with their arguments, the rest of the statement. An application under a binder is a function
-- of the bound variables
structure C where
  t : Name
  l : LocalContext
  i : LocalInstances
  z : Array Expr
  o : Array Expr
  g : Array Expr
  a : Array (Array Expr)
  m : Array Nat
  p : Expr
  v : Option (IO.Ref (Array (Expr × Bool))) := none
  deriving Inhabited

def C.run (c : C) (x : MetaM α) : MetaM α := withLCtx c.l c.i x

-- a lemma about a clause is tried once
def C.try (c : C) (g : Expr) (x : MetaM Bool) : MetaM Bool := do
  let some v := c.v | x
  if let some (_, b) := (← v.get).find? (·.1 == g) then return b
  let b ← x
  v.modify (·.push (g, b))
  return b

def strp : Nat → Expr → Expr
  | n + 1, .lam _ _ b _ => strp n b
  | _, e => e

-- proofs inside a clause become lemmas: a `by decide` is evaluated by every tactic, and unfolded it fills the size cap.
-- A proof about a constant `q` stays
def lft (q : Name → Bool) (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
  if !(← AbstractNestedProofs.isNonTrivialProof e) || e.getUsedConstants.any q then return .continue
  tryCatchRuntimeEx (do
    let r ← abstractProof e
    let i ← getConstInfo r.getAppFn.constName!
    return if i.type.getUsedConstants.any q then .continue else .done r) fun _ => return .continue)

def mkC (t f : Name) (a : Nat) (e : Expr) : MetaM C := forallTelescope e fun xs b => do
  let mut z := #[]
  let mut y := #[]
  for x in xs do
    let t ← inferType x
    if t.getUsedConstants.contains f || ment t y then y := y.push x else z := z.push x
  let n := (← getLCtx).numIndices
  let r ← IO.mkRef (#[] : Array (Expr × Array Expr × Nat))
  let v (i : Nat) := Expr.fvar ⟨.num `o i⟩
  let q ← Meta.transform (← mkForallFVars y b) (pre := fun e => do
    if !e.getAppFn.isConstOf f then return .continue
    if e.getAppNumArgs < a then return .visit (← etaExpand e)
    let u := e.getAppArgs
    let g := mkAppN e.getAppFn (u.extract 0 a)
    let s ← (collectFVars {} g).addDependencies
    let xs ← (← sortFVarIds s.fvarIds).filterM fun x => return (← x.getDecl).index ≥ n
    let xs := xs.map Expr.fvar
    let h ← mkLambdaFVars xs g
    let k ← match (← r.get).findIdx? (·.1 == h) with
      | some k => pure k
      | none => do
        let w ← (u.extract 0 a).mapM (mkLambdaFVars xs ·)
        r.modify (·.push (h, w, xs.size))
        pure ((← r.get).size - 1)
    return .visit (mkAppN (mkAppN (v k) xs) (u.extract a u.size)))
  let r ← r.get
  let g := r.map (·.1)
  if g.any (·.hasAnyFVar fun x => x.name matches .num `o _) then throwError "a bound variable depends on the output"
  let ts ← g.mapM fun g => return (← inferType g).headBeta
  if ts.any (·.getUsedConstants.contains f) then throwError "a type depends on the output"
  withLocalDeclsDND (ts.map (`o, ·)) fun o => do
    let p := q.replaceFVars ((Array.range o.size).map v) o
    if let .error x := ← lim (check (← mkForallFVars (z ++ o) p)) then
      if x.isRuntime then throw x else throwError "a type or a proof depends on the output"
    let v ← IO.mkRef #[]
    return { t, l := ← getLCtx, i := ← getLocalInstances, z, o, g, a := r.map (·.2.1), m := r.map (·.2.2), p, v := some v }

def dat (x : Expr) : MetaM Bool := do
  let t ← inferType x
  return !(← isProp t) && !(← whnf t).isSort && (← isClass? t).isNone

def dep (c : C) (x : Array Expr) : MetaM (Array Expr) := do
  let u ← c.z.filterM fun v => return !c.g.any (ment · #[v]) && !(← isProof v)
  let mut d := x
  repeat
    let mut n := d
    for y in c.z ++ c.o do
      let t ← inferType y
      if !n.contains y && ment t n then
        n := n.push y
        if ← isProp t then n := n ++ u.filter fun v => ment t #[v] && !n.contains v
    if n.size == d.size then break
    d := n
  return (c.z ++ c.o).filter d.contains

-- `f x = t` alone in a clause: a failed lemma about it leaves nothing for the other searches
def iso (c : C) : Option Expr := do
  let (_, a, b) ← c.p.eq?
  if c.o.size != 1 then none
  else if a == c.o[0]! && !ment b c.o then some b
  else if b == c.o[0]! && !ment a c.o then some a
  else none

-- a constructor term with one of the variables `d` at a leaf changes with it
partial def stuck (t : Expr) (d : Array Expr) : MetaM Bool := do
  let t ← whnfR t
  if d.contains t then return ← dat t
  let some (.ctorInfo c) := t.getAppFn.constName?.bind (← getEnv).find? | return false
  (t.getAppArgs.extract c.numParams t.getAppNumArgs).anyM (stuck · d)

-- `a = b` or `a ↔ b` with the outputs in `a` and the variables `d` in `b`
def sep (c : C) (d : Array Expr) : Option (Expr × Bool) := do
  let (a, b, q) ← (c.p.eq?.map fun (_, a, b) => (a, b, true)) <|> c.p.iff?.map fun (a, b) => (a, b, false)
  if !ment a d && !ment b c.o then some (b, q) else if !ment b d && !ment a c.o then some (a, q) else none

def irr (c : C) (d : Array Expr) : MetaM Bool := withLocalDeclD `h c.p fun h => do
  let g ← mkForallFVars (c.z ++ c.o ++ #[h]) (← mkForallFVars d c.p)
  c.try g do
    if !ment c.p d then return ← cap do fin g (← mkLambdaFVars (c.z ++ c.o ++ #[h]) (← mkLambdaFVars d h))
    if let some (b, true) := sep c d then if !(← d.anyM (isProof ·)) then
      return !(← stuck b d) && (← pv g [omg, smp])
    pv g

def fld (c : C) (k : Nat) (l : Bool) : MetaM Bool := c.o.zipIdx.allM fun (o, j) => do
  let f (g : Expr) := g.getAppArgs.any (·.getUsedConstants.contains g.getAppFn.constName!)
  if (iso c).isSome || c.g.any (fun g => f g.getLambdaBody) then return false
  let n ← getEnv
  forallBoundedTelescope (← inferType o) c.m[j]! fun b r => do
    let t ← whnf r
    let .const s us := t.getAppFn | return false
    if !isStructure n s || ment t b then return false
    let u ← (getStructureFields n s).mapM (mkProjection (mkAppN o b) ·)
    withLocalDeclD `v (← mkForallFVars b (← inferType u[k]!)) fun v => do
      let is (e : Expr) := e.getAppFn == o && e.getAppNumArgs == b.size
      let p := c.p.replace fun e =>
        if is e then
          let w := (u.map (·.replaceFVars b e.getAppArgs)).set! k (mkAppN v e.getAppArgs)
          some (mkAppN (.const (getStructureCtor n s).name us) (t.getAppArgs ++ w))
        else match e with
          | .proj _ i x => if is x then some (if i == k then mkAppN v x.getAppArgs else e) else none
          | .app f x => if !is x then none else
              (u.findIdx? (·.getAppFn == f.getAppFn)).map fun i => if i == k then mkAppN v x.getAppArgs else e
          | _ => none
      withLocalDeclD `h c.p fun h => do
        let xs := c.z ++ c.o ++ #[h]
        let g ← mkForallFVars xs (← mkForallFVars #[v] p)
        if p == c.p then return ← c.try g do cap do fin g (← mkLambdaFVars xs (← mkLambdaFVars #[v] h))
        if l then return false
        if let some (_, a, b) := p.eq? then if (a == v && !ment b #[v]) || (b == v && !ment a #[v]) then return false
        c.try g do return (← chk g) && (← pv g)

-- several outputs in one clause: does it hold for a function that ignores the inputs `ks`? Applications
-- that differ only there return the same value then
def col (c : C) (ks : Array Nat) : MetaM Bool := do
  if c.o.size < 2 then return false
  let y ← c.a.mapM fun a => a.zipIdx.filterM fun (a, i) => return !ks.contains i && !(← isProof a)
  let ts ← c.o.mapM fun o => inferType o
  let y := y.zip (ts.zip c.m)
  let o := y.map fun a => c.o[y.idxOf a]!
  if o == c.o then return false
  let g ← mkForallFVars (c.z ++ c.o) (c.p.replaceFVars c.o o)
  c.try g do return (← chk g) && (← pv g)

def ins (c : C) (ks : Array Nat) : MetaM (Array Expr) :=
  c.z.filterM fun v => return ks.any (fun k => ment c.a[0]![k]! #[v]) && (← dat v)

-- the arguments `ks` are not the same terms in every application, or are bound, or hide another application
def mis (f : Name) (c : C) (ks : Array Nat) (n : Nat) : Bool :=
  c.a.zipIdx.any fun (a, j) =>
    ks.any (fun k => (strp c.m[j]! a[k]!).hasLooseBVars || a[k]! != c.a[0]![k]!) ||
      ks.size < n && a.any (·.getUsedConstants.contains f)

-- the inputs a clause covers: their shape and the preconditions on them
def reg (c : C) (ks : Array Nat) (d : Array Expr) : MetaM Expr := do
  let hs ← d.filterMapM fun h => do
    let t ← inferType h
    return if ← isProp t then some t else none
  mkForallFVars c.z (usedOnly := true) (mkAppN (.sort 0) (hs ++ ks.map (c.a[0]![·]!)))

inductive V | free | dead | ever | gap
  deriving BEq

-- the clause holds whatever the function returns
def un (c : C) : MetaM Bool := c.run do c.o.allM fun o => irr c #[o]

-- do the clauses hold for a function that ignores the inputs `ks`? Or a lemma failed, for good when no constant
-- could pass either, or the applications and the regions do not compare
def tied (f : F) (cs : Array C) (ks : Array Nat) : MetaM V := do
  let mut r := #[]
  let mut l := #[]
  for c in cs.filter (iso · |>.isSome) ++ cs.filter (iso · |>.isNone) do
    if mis f.n c ks f.s.k.size then l := l.push c; continue
    let (v, g) : V × Expr ← c.run do
      let d ← dep c (← ins c ks)
      if d.any c.o.contains then return (V.gap, c.p)
      if ← irr c d then return (V.free, ← reg c ks d)
      return (if (sep c d).isSome && !(← d.anyM (isProof ·)) then V.ever else V.dead, c.p)
    match v with
    | .gap => l := l.push c
    | .free => r := r.push (g, c)
    | _ => return v
  for c in l do if !(← c.run (col c ks)) && !(← un c) then return .gap
  if r.any (·.1 != r[0]!.1) then
    let mut g := none
    for (h, c) in r do
      if g == some h || (← un c) then continue
      if g.isSome then return .gap
      g := some h
  return .free

partial def gen (n : Nat) (t : Expr) : MetaM (Array (String × Expr)) := do
  let t ← whnf t
  if t.isConstOf ``Nat then return #[("0", mkNatLit 0), ("1", mkNatLit 1)]
  if t.isConstOf ``Int then return #[("0", mkIntLit 0), ("1", mkIntLit 1)]
  if t.isConstOf ``String then return #[("\"\"", mkStrLit "")]
  let .const c us := t.getAppFn | return #[]
  let some (.inductInfo v) := (← getEnv).find? c | return #[]
  if n == 0 || v.numIndices != 0 || (← isProp t) then return #[]
  let mut r := #[]
  for k in v.ctors do
    let mut e := mkAppN (.const k us) t.getAppArgs
    let mut s := k.getString!
    let mut b := true
    repeat
      let .forallE _ d _ _ ← whnf (← inferType e) | break
      let some (w, x) := (← gen (n - 1) d)[0]? | b := false; break
      e := .app e x
      s := s ++ " " ++ (if w.contains ' ' then s!"({w})" else w)
    if b then r := r.push (s, e)
  if r.isEmpty then
    if let some x ← observing? (mkDefault t) then if !x.hasFVar then r := r.push ("default", x)
  return r

-- closed terms of the output type that the clauses mention
def lits (t : Expr) (cs : Array C) : MetaM (Array (String × Expr)) := do
  let r ← IO.mkRef #[]
  for c in cs do c.p.forEach' fun e => do
    if e.hasLooseBVars || e.hasFVar then return true
    if (← r.get).size < 4 && (e.isApp || e.isConst) && !(← r.get).contains e then
      if (← observing? do isDefEq (← inferType e) t).getD false then
        r.modify (·.push e)
        return false
    return true
  (← r.get).mapM fun e => return ((← ppExpr e).pretty, e)

-- a constant that satisfies every clause, none of them by refuting a precondition on the output
def wit (cs : Array C) : MetaM (Option String) := do
  let ts ← cs.mapM fun c => c.run do c.o.zipIdx.mapM fun (o, j) => do
    forallBoundedTelescope (← inferType o) c.m[j]! fun b t => do
      if ment t b || (← c.z.anyM fun v => return ment t #[v] && (← dat v)) then return none
      return some t
  let ts := ts.flatten
  if ts.isEmpty || ts.any (·.isNone) then return none
  let ts := ts.map (·.get!)
  let t := ts[0]!
  let l ← if t.hasFVar || ts.any (· != t) then pure #[] else lits t cs
  let some c := cs[0]? | return none
  let ks := ((← c.run (gen 3 t)) ++ l).map (·.1)
  let mut cs := cs
  for k in ks do
    let mut ok := true
    for (c, j) in cs.zipIdx do
      let b ← c.run do
        let w ← c.o.zipIdx.mapM fun (o, j) => do
          forallBoundedTelescope (← inferType o) c.m[j]! fun b t => do
            let g ← gen 3 t
            if let some x := g.find? (·.1 == k) then return some (← mkLambdaFVars b x.2)
            let some x := l.find? (·.1 == k) | return none
            return some (← mkLambdaFVars b x.2)
        if w.any (·.isNone) then return false
        let w := w.map (·.get!)
        let p ← Core.betaReduce (c.p.replaceFVars c.o w)
        let g ← mkForallFVars c.z p
        if !(← c.try g do return (← chk g) && (← pv g [omg, smp, rf, dcd])) then return false
        let some g ← forallTelescope c.p fun ys _ => do
            if !(← ys.anyM fun y => return ment (← inferType y) c.o) then return none
            return some (← mkForallFVars ys (mkConst ``False)) | return true
        let g ← Core.betaReduce (g.replaceFVars c.o w)
        let hs ← c.z.filterM (isProof ·)
        let s ← (← hs.mapM (inferType ·)).foldl collectFVars (collectFVars {} g) |>.addDependencies
        let g ← mkForallFVars (c.z.filter fun v => hs.contains v || s.fvarSet.contains v.fvarId!) g
        return !(← c.try g (pv g))
      if !b then
        cs := #[c] ++ cs.eraseIdx! j
        ok := false
        break
    if ok then return some k
  return none

-- the clauses fix the output, and to the same value whatever the inputs `ks` are
def det (c : C) (ks : Array Nat) : MetaM Bool := c.run do
  if c.o.size != 1 || c.m[0]! != 0 then return false
  let o := c.o[0]!
  let d ← dep c (← ins c ks)
  if d.contains o then return false
  let t ← inferType o
  withLocalDeclD `h c.p fun h => withLocalDeclD `o t fun u => do
    let g ← mkForallFVars (d.push u) (← mkArrow (c.p.replaceFVar o u) (← mkEq o u))
    let g ← mkForallFVars (c.z ++ #[o, h]) g
    c.try g (pv g)

def tot (c : C) (ks : Array Nat) : MetaM Bool := c.run do
  let a := ks.map (c.a[0]![·]!)
  return a.all (·.isFVar) && a.toList.eraseDups.length == a.size &&
    !(← c.z.anyM fun v => return !c.a[0]!.contains v && (← isProof v))

def full (cs : Array C) (ks : Array Nat) : MetaM Bool :=
  cs.anyM fun c => return (← tot c ks) && (← det c ks)

-- the preconditions fix the argument `k` from the other inputs
def frc (c : C) (k : Nat) : MetaM Bool := c.run do
  let x := c.a[0]![k]!
  if !x.isFVar || !c.z.contains x then return false
  let d ← dep c #[x]
  if !(← d.anyM (isProof ·)) then return false
  withLocalDeclD `x (← inferType x) fun y => do
    let g ← mkForallFVars d (← mkEq y x)
    let g ← mkForallFVars c.z (g.replaceFVar y x)
    c.try g (pv g)

-- a step counter: running out of it is a failure value
def gas (f : F) (k : Nat) : MetaM Bool := do
  let i ← getConstInfo f.n
  forallBoundedTelescope i.type f.s.a fun xs r => do
    if !(← whnf (← inferType xs[k]!)).isConstOf ``Nat then return false
    let n := (← xs[k]!.fvarId!.getUserName).toString
    if n == "fuel" || n == "gas" then return true
    if !(← isRecursiveDefinition f.n) || !(← whnf r).getAppFn.constName?.any [``Option, ``Except].contains then
      return false
    let e ← whnf (mkAppN (.const f.n (i.levelParams.map .param)) (xs.set! k (mkNatLit 0)))
    return e.isAppOf ``Option.none || e.isAppOf ``Except.error

abbrev H := String × String

def arg (n : Name) (k : Nat) : String :=
  if n.hasMacroScopes || n.isAnonymous then s!"#{k + 1}" else n.toString

-- the second result: more clauses can bring a finding that is suppressed now
def judge (f : F) (cs : Array C) : MetaM (Array H × Bool) := do
  let s := f.s
  let ks := s.k.map (·.1)
  let v ← tied f cs ks
  let q ← if v == .free then cs.allM un else pure false
  let mut r := #[]
  let mut m := false
  if q then r := r.push ("HIGH", "output unconstrained")
  else if v == .free then
    if !(← full cs ks) then r := r.push ("HIGH", "output not tied to input")
  else if let some k ← if v == .ever then pure none else wit cs then
    r := r.push ("HIGH", s!"output not tied to input: `{k}` satisfies every theorem")
  else
    let x := s.k.filter (·.2.2)
    if x.size > 1 then
      let mut u := #[]
      for a in x do if (← tied f cs ((u.push a).map (·.1))) == .free then u := u.push a
      for (k, a, _) in u do
        if (← gas f k) || (← full cs #[k]) then continue
        if u.size == x.size || (← cs.allM (det · #[k])) || (← cs.allM (frc · k)) then m := true
        else r := r.push ("LOW", s!"argument {arg a k} unused")
  let u ← s.f.filterM fun (k, _) => cs.allM fun c => c.run (fld c k q)
  if u.size == s.f.size then m := m || !u.isEmpty
  else for (_, a) in u do r := r.push ("MED", s!"field {a} unconstrained")
  return (r, m)

inductive R where
  | hit (h : Array H) (t : Array Name)
  | ok
  | unk (k w : String)
  | non

def nm (n : Name) : String := (privateToUserName n).toString

def up (w : W) (f : Name) : Array Name × NameSet := Id.run do
  let mut s : NameSet := NameSet.empty.insert f
  let mut q := #[f]
  let mut i := 0
  while i < q.size do
    for m in (w.u.find? q[i]!).getD [] do
      if !s.contains m then
        s := s.insert m
        q := q.push m
    i := i + 1
  return (q, s)

def why (w : W) (m : Name) : MetaM String := do
  let e ← getEnv
  if let some (.inductInfo _) := e.find? m then return "inductive type"
  if ← isRecursiveDefinition m then return "recursive caller"
  if isInstanceCore e m then return "instance"
  return if w.i.contains m then "size cap" else "opaque caller"

def func (w : W) (f : F) : MetaM R := do
  let (q, r) := up w f.n
  let v ← getEnv
  let at' (m : Name) := ((w.x.find? m).getD []).toArray.reverse
  let d := at' f.n
  if d.isEmpty then
    for m in q do if let some j := (at' m)[0]? then
      return .unk "indirect" s!"{nm ((w.h[j]?.map (·.1)).getD m)} through {nm m}"
    return .non
  let es ← IO.mkRef (#[] : Array Expr)
  let on (j : Nat) : MetaM (Array C × Option H) := do
    let mut cs := #[]
    let mut b := none
    let (t, a) ← w.at j
    for e in a do
      if !e.getUsedConstants.any r.contains then continue
      let e ← lft r.contains e
      let e ← unf w (fun m => m != f.n && r.contains m && (w.i.contains m || isInstanceCore v m)) sz e
      let e ← unf w (fun m => w.i.contains m && !r.contains m) lz e
      for e in ← cls e do
        if (← es.get).contains e then continue
        es.modify (·.push e)
        let u := e.getUsedConstants
        if let some m := u.find? fun m => m != f.n && r.contains m then
          b := b <|> some (← why w m, s!"{nm t} through {nm m}")
        if u.contains f.n then
          match ← (tryCatchRuntimeEx (.ok <$> mkC t f.n f.s.a e) fun x => return .error x : MetaM (Except Exception C)) with
          | .ok c => cs := cs.push c
          | .error x =>
            let s := ((← x.toMessageData.toString).takeWhile (· != '\n')).toString
            b := b <|> some (if x.isRuntime then "check budget" else "dependent type", s!"{nm t}: {s}")
    return (cs, b)
  let g (h : Array H) := " and ".intercalate (h.map fun (a, b) => s!"{a} {b}").toList
  let z (j : Nat) := (w.h[j]?.map fun (_, t, _) =>
    let b := t.getForallBody
    sz - fuel sz t + if !b.getUsedConstants.contains f.n then sz else if b.isEq then 0 else 100).getD 0
  let d := ((d.map fun j => (z j, j)).qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 < b.2).map (·.2)
  let mut cs := #[]
  let mut b := none
  let mut h := #[]
  let mut n := 4
  for (j, i) in d.zipIdx do
    let (l, x) ← on j
    cs := cs ++ l
    b := b <|> x
    if cs.isEmpty || cs.size < n && i + 1 < d.size then continue
    let (x, m) ← judge f cs
    if x.isEmpty && !m then return .ok
    h := x
    n := 2 * cs.size
  if let some (k, x) := b then
    return .unk k (if h.isEmpty then x else s!"{x}; the other clauses: {g h}")
  let mut js := #[]
  for m in q.extract 1 q.size do for j in at' m do
    if !d.contains j && !js.contains j then js := js.push j
  if !js.isEmpty then
    for j in js.extract 0 nt do
      let (l, x) ← on j
      if let some (k, x) := x then return .unk k s!"{x}; the direct theorems: {g h}"
      cs := cs ++ l
    if js.size > nt then return .unk "size cap" s!"{js.size} indirect theorems; the direct theorems: {g h}"
    h := (← judge f cs).1
  if cs.isEmpty then return .non
  if h.isEmpty then return .ok
  return .hit h (cs.foldl (fun a c => if a.contains c.t then a else a.push c.t) #[])

-- `irr` for a recursive or an inductive predicate `n` applied to `z`
def ind (n : Name) (g : Expr) (z : Nat) : MetaM Bool := do
  let i := mkCIdent n
  let a := (List.range z).map fun i => Name.mkSimple s!"x{i}"
  let h := mkIdent `h
  let go (b : Bool) (t : Syntax) : MetaM Bool := cap <| withLCtx {} {} do
    let m ← mkFreshExprSyntheticOpaqueMVar g
    let (_, l) ← m.mvarId!.introN z a
    let l ← if b then (·.2) <$> l.intro `h else pure l
    if (← tac t l).isEmpty then fin g m else return false
  if (← getConstInfo n).isInductive then
    if ← go true (← `(tactic| (induction $h:ident <;> grind [$i:ident]))) then return true
    return ← go true (← `(tactic| (induction $h:ident <;> intros <;> constructor <;> simp_all)))
  let us := (a.map mkIdent).toArray
  if ← go false (← `(tactic| (fun_induction $i:ident $us* <;> simp_all [$i:ident]))) then return true
  if ← go false (← `(tactic| (fun_induction $i:ident $us* <;> grind [$i:ident]))) then return true
  us.anyM fun x => do go false (← `(tactic| (induction $x:ident <;> simp_all [$i:ident])))

def pred (w : W) (f : F) : MetaM R := do
  let i ← getConstInfo f.n
  forallBoundedTelescope (← unf w w.i.contains sz i.type) f.s.a fun z _ => do
    let u ← unf w w.p.contains sz (mkAppN (.const f.n (i.levelParams.map .param)) z)
    let p ← unf w (fun m => w.i.contains m && !w.p.contains m) lz u
    let c : C := { t := f.n, l := ← getLCtx, i := ← getLocalInstances, z, o := #[], g := #[], a := #[], m := #[], p }
    let mut r := #[]
    let v ← getEnv
    let n := p.getAppFn.constName?.filter fun n => w.l n && !isMatcherCore v n
    for (k, x, e) in f.s.k do
      if !e then continue
      let d ← dep c #[z[k]!]
      let b ← if n.isSome && ment p d then ind n.get! (← mkForallFVars z (← mkArrow p (← mkForallFVars d p))) z.size
        else irr c d
      if b && (p == u || !ment u d || !(← pv (← mkForallFVars z p))) then r := r.push ("ARG", s!"argument {arg x k} ignored")
    if !r.isEmpty then return .hit r #[]
    if n.isNone && p.getUsedConstants.any w.p.contains then return .unk "size cap" "the body does not unfold"
    return .ok

def user (e : Environment) (n : Name) : MetaM (Option Nat) := do
  if (privateToUserName n).isInternalDetail || isReservedName e n then return none
  return (← findDeclarationRanges? n).map (·.range.pos.line)

-- `addDecl` waits for tasks of the shared pool: workers that fill the pool would starve it
def sub (a : Array α) (f : α → MetaM β) : MetaM (Array (Task (Option β))) := do
  let c ← readThe Core.Context
  let e ← getEnv
  let r ← IO.mkRef 0
  let ps ← a.mapM fun _ => (IO.Promise.new : BaseIO (IO.Promise (Option β)))
  let q := a.zip ps
  for _ in [0:nw] do
    let _ ← IO.asTask (prio := .dedicated) do
      repeat
        let i ← r.modifyGet fun i => (i, i + 1)
        let some (x, p) := q[i]? | break
        let y ← try some <$> (·.1) <$> (f x).toIO c { env := e } catch _ => pure none
        p.resolve y
  return ps.map fun p => p.result!

def all (a : Array α) (f : α → MetaM β) : MetaM (Array β) := do
  (← sub a f).mapM fun t => do (← IO.wait t).getDM (throwError "a constant cannot be analyzed")

def scan (l : Name → Bool) (cs : Array (Name × ConstantInfo)) : MetaM (W × Array F) := do
  let e ← getEnv
  let sc (n : Name) (i : ConstantInfo) : Array Name := (match i with
    | .thmInfo _ => #[]
    | .inductInfo v => v.ctors.toArray.filterMap fun c => (e.find? c).map ConstantInfo.type
    | _ => (i.value? (allowOpaque := true)).toArray).flatMap (fun (t : Expr) => t.getUsedConstants) ++
      (match i with | .defnInfo v => v.all.toArray | _ => #[]) |>.filter fun m => l m && m != n
  let r ← all cs fun (n, i) => do
    let ds := sc n i
    let aux := isMatcherCore e n || e.isProjectionFn n || isAuxRecursor e n || isNoConfusion e n || isInstanceCore e n
    let il ← if aux || !(i matches .defnInfo _) then pure false else pure !(← isRecursiveDefinition n)
    let some p ← user e n | return (n, ds, il, none, none)
    let o := (((e.getModuleIdxFor? n).map (·.toNat)).getD e.header.moduleNames.size, p)
    if e.isProjectionFn n then return (n, ds, il, none, none)
    if i matches .thmInfo _ then return (n, ds, il, some (o, n, i.type), none)
    if aux || i matches .ctorInfo _ | .recInfo _ | .axiomInfo _ | .quotInfo _ then return (n, ds, il, none, none)
    if isInstanceCore e n.getPrefix || isClass e n || i.isUnsafe then return (n, ds, il, none, none)
    tryCatchRuntimeEx (do
      if ← isProp i.type then return (n, ds, il, some (o, n, i.type), none)
      let some s ← sg i.type | return (n, ds, il, none, none)
      if s.k.isEmpty || i.isInductive && !s.p then return (n, ds, il, none, none)
      let k := if i.isInductive then .ind else if s.p then .pr else .fn
      return (n, ds, il, none, some { n, o, s, k })) fun _ =>
        return (n, ds, il, none, some { n, o, s := default, k := .bad })
  let mut u : NameMap (List Name) := {}
  let mut d : NameMap (Array Name) := {}
  let mut i := NameSet.empty
  for (n, ds, b, _) in r do
    if !ds.isEmpty then d := d.insert n ds
    if b then i := i.insert n
    for m in ds do u := u.insert m (n :: (u.find? m).getD [])
  let lt (a b : (Nat × Nat) × Name) := a.1.1 < b.1.1 || a.1.1 == b.1.1 && (a.1.2 < b.1.2 || a.1.2 == b.1.2 && a.2.lt b.2)
  let fs := (r.filterMap (·.2.2.2.2)).qsort fun a b => lt (a.o, a.n) (b.o, b.n)
  let p := fs.foldl (fun a f => if f.k == .pr && i.contains f.n then a.insert f.n else a) NameSet.empty
  let g := fs.foldl (fun a f => if f.k == .ind && isStructure e f.n then a.insert f.n else a) NameSet.empty
  let hs := (r.filterMap (·.2.2.2.1)).qsort fun a b => lt (a.1, a.2.1) (b.1, b.2.1)
  let h ← hs.mapM fun (_, n, t) => return (n, t, ← IO.mkRef none)
  let v ← all hs fun (_, _, t) => do
    let mut s := NameSet.empty
    let mut q := t.getUsedConstants.toList
    repeat
      let n :: q' := q | break
      q := q'
      if l n && !s.contains n then
        s := s.insert n
        if p.contains n || g.contains n || isInstanceCore e n then q := ((d.find? n).getD #[]).toList ++ q
    return s
  let mut x : NameMap (List Nat) := {}
  for (s, j) in v.zipIdx do for m in s do x := x.insert m (j :: (x.find? m).getD [])
  return ({ l, i, p, g, u, h, x }, fs)

abbrev J := Option (Name → Option String)

def say (s : J) (f : F) (k w : String) (ts : Array Name) : IO Unit := do
  if let some s := s then
    IO.println (Json.mkObj [("file", toJson (s f.n)), ("line", toJson f.o.2), ("def", toJson (nm f.n)),
      ("level", toJson k), ("what", toJson w), ("theorems", toJson (ts.map nm))]).compress
  else
    let t := ", ".intercalate ((ts.extract 0 5).map nm).toList ++ if ts.size > 5 then s!", +{ts.size - 5}" else ""
    IO.println s!"  {nm f.n}  {k}  {w}  {t}".trimAsciiEnd
  (← IO.getStdout).flush

def lint (s : J) (l : Name → Bool) (cs : Array (Name × ConstantInfo)) (tg : Name → Bool) : MetaM Unit := do
  let (w, fs) ← scan l cs
  let fs := fs.filter (tg ·.n)
  let ts ← sub fs fun f => do
    let a := match f.k with
      | .fn => func w f
      | .bad => throwError "the type cannot be analyzed"
      | _ => pred w f
    tryCatchRuntimeEx a fun x => return .unk "exception" ((← x.toMessageData.toString).takeWhile (· != '\n')).toString
  let mut a : Array String := #[]
  let mut b : Array (Bool × String) := #[]
  let mut us : Array String := #[]
  for (f, t) in fs.zip ts do
    let r := (← IO.wait t).getD (.unk "exception" "the analysis was aborted")
    let p := f.k == .fn || f.k == .bad
    match r with
    | .ok => b := b.push (p, "fine")
    | .non => b := b.push (p, "none")
    | .unk k x => do
      b := b.push (p, "unknown")
      us := us.push k
      say s f "UNK" s!"{k}: {x}" #[]
    | .hit h t => do
      b := b.push (p, "finding")
      for (k, x) in h do
        a := a.push k
        say s f k x t
  let n (a : Array String) (ks : List String) := "  ".intercalate (ks.map fun k => s!"{k}={a.count k}")
  let ks := ["finding", "fine", "unknown", "none"]
  let g (p : Bool) := (b.filter (·.1 == p)).map (·.2)
  let o : String → IO Unit := if s.isSome then IO.eprintln else IO.println
  o s!"\n{n a ["HIGH", "MED", "LOW", "ARG"]}"
  o s!"functions {(g true).size}: {n (g true) ks}"
  o s!"predicates {(g false).size}: {n (g false) (ks.take 3)}"
  if !us.isEmpty then o s!"unknown: {n us (us.toList.eraseDups)}"

def opt : Options := ({} : Options).setBool `linter.all false

def run (p : String) (m : FileMap) (e : Environment) (x : MetaM Unit) : IO Unit := do
  let _ ← x.toIO { fileName := p, fileMap := m, options := opt, maxHeartbeats := 0, maxRecDepth := 1000 } { env := e }

unsafe def file (j : Bool) (p : String) : IO Unit := do
  enableInitializersExecution
  let c := Parser.mkInputContext (← IO.FS.readFile p).crlfToLf p
  let (h, s, m) ← Parser.parseHeader c
  let (e, m) ← processHeader h {} m c
  let r := if m.hasErrors then m else {}
  let (e, r) ← if m.hasErrors then pure (e, r) else do
    let s ← IO.processCommands c s (Command.mkState e m opt)
    pure (s.commandState.env, s.commandState.messages)
  if r.hasErrors then
    for m in r.toList do if m.severity == .error then IO.eprintln (← m.toString)
    throw <| IO.userError s!"{p} does not elaborate"
  let cs := e.constants.map₂.toList.toArray
  run p c.fileMap e (lint (if j then some fun _ => some p else none) (fun n => (e.getModuleIdxFor? n).isNone && e.contains n) cs
    fun _ => true)

-- built modules of this package: name, source, olean
def mods : IO (Array (Name × System.FilePath × System.FilePath) × Array Name) := do
  let d ← IO.FS.realPath (← IO.currentDir)
  let h (ps : List System.FilePath) : IO (List System.FilePath) := do
    let ps ← (← ps.filterM (·.pathExists)).mapM (IO.FS.realPath ·)
    return (ps.foldl (fun a p => if a.contains p then a else a ++ [p]) []).filter fun p =>
      d.components.isPrefixOf p.components && !(p.components.drop d.components.length).contains "packages"
  let ss ← h ((((← IO.getEnv "LEAN_SRC_PATH").getD "").splitOn ":").map System.FilePath.mk)
  let ss := if ss.isEmpty then [d] else ss
  let nam (r p : System.FilePath) := ((p.withExtension "").components.drop r.components.length).foldl Name.mkStr .anonymous
  let mut r := #[]
  let mut a := #[]
  for o in ← h (← searchPathRef.get) do
    for p in ← o.walkDir do
      if p.extension != some "olean" then continue
      let n := nam o p
      for s in ss do
        let f := modToFilePath s n "lean"
        if ← f.pathExists then
          r := r.push (n, f, p)
          break
  let rs := r.foldl (fun a (n, _) => if a.contains n.getRoot then a else a.push n.getRoot) #[]
  for s in ss do for q in rs do
    let f := modToFilePath s q "lean"
    let l ← if ← (f.withExtension "").isDir then (f.withExtension "").walkDir else pure #[]
    for p in l.push f do
      if p.extension == some "lean" && (← p.pathExists) then
        let n := nam s p
        if !r.any (·.1 == n) && !a.contains n then a := a.push n
  return (r.qsort (·.1.toString < ·.1.toString), a)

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

unsafe def main (as : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let j := as.contains "--json"
  let as := as.filter (· != "--json")
  let (ms, no) ← mods
  let d ← IO.FS.realPath (← IO.currentDir)
  let ts ← as.toArray.mapM fun (a : String) => do
    if !(← System.FilePath.pathExists a) then throw <| IO.userError s!"{a} does not exist"
    let p ← IO.FS.realPath a
    let mut r := none
    for (n, f, _) in ms do if (← IO.FS.realPath f) == p then r := some n
    return (a, r)
  let ns := ts.filterMap (·.2)
  if ns.isEmpty then for (a, _) in ts do file j a
  if ns.isEmpty && !as.isEmpty then return
  if ms.isEmpty then throw <| IO.userError s!"{d} has no built modules: run `lake build`, or pass a file"
  let old ← ms.filterM fun (_, s, o) => return (← s.metadata).modified > (← o.metadata).modified
  let is ← pick ms
  let l (s : String) (a : Array Name) := if a.isEmpty then pure () else IO.eprintln s!"{s} {a.size}: {" ".intercalate (a.map toString).toList}"
  l "not built" no
  l "older than the source" (old.map (·.1))
  l "not loaded" ((ms.map (·.1)).filter (!is.contains ·))
  let fs ← (ts.filter (·.2.isNone)).mapM fun (a, _) => do
    let c := Parser.mkInputContext (← IO.FS.readFile a).crlfToLf a
    let (h, s, m) ← Parser.parseHeader c
    if m.hasErrors then file j a
    return (a, c, s, headerToImports h)
  let alone (a x : String) : IO Unit := do
    file j a
    IO.eprintln s!"{a} does not elaborate with the project and is judged alone: {(x.takeWhile (· != '\n')).toString}"
  let imp (hs : Array Import) := EIO.toBaseIO (ε := IO.Error) do
    enableInitializersExecution
    importModules (is.map ({ module := · }) ++ hs) opt (trustLevel := 1024) (leakEnv := true) (loadExts := true)
  let mut g := fs
  let mut r ← imp (g.flatMap (·.2.2.2))
  if !fs.isEmpty && r matches .error _ then
    g := #[]
    for f in fs do
      match ← imp ((g.push f).flatMap (·.2.2.2)) with
      | .ok _ => g := g.push f
      | .error x => alone f.1 (toString x)
    r ← imp (g.flatMap (·.2.2.2))
  let mut e ← IO.ofExcept r
  -- a file runs one frame above the bottom one of every scoped extension: nothing `local` or opened in it stays
  let xs ← scopedEnvExtensionsRef.get
  let mut h := #[]
  for (a, c, s, _) in g do
    let t := (← IO.processCommands c s (Command.mkState (xs.foldl (fun e x => x.pushScope e) e) {} opt)).commandState
    if t.messages.hasErrors then
      alone a ((← (t.messages.toList.filter (·.severity == .error)).mapM (·.toString)).headD "")
    else
      e := xs.foldl (fun e x => t.scopes.foldl (fun e _ => x.popScope e) e) t.env
      h := h.push (a, e)
  let mut b := e.header.moduleNames.map fun _ => false
  let q := is.foldl (fun a n => a.insert n) NameSet.empty
  b := e.header.moduleNames.map q.contains
  let m := e.constants.map₂
  let l (n : Name) := ((e.getModuleIdxFor? n).map (b[·.toNat]!)).getD (m.contains n)
  let mut cs := #[]
  for (d, k) in e.header.moduleData.zip b do if k then cs := cs ++ d.constNames.zip d.constants
  cs := cs ++ m.toList.toArray
  let src (n : Name) := match e.getModuleIdxFor? n with
    | some i =>
      let m := e.header.moduleNames[i.toNat]!
      some <| (ms.find? (·.1 == m)).elim ((toString m).replace "." "/" ++ ".lean") fun (_, f, _) =>
        (System.mkFilePath (f.components.drop d.components.length)).toString
    | none => (h.find? (·.2.contains n)).map (·.1)
  run d.toString default e (lint (if j then some src else none) l cs fun n => ns.isEmpty || (e.getModuleIdxFor? n).all fun i => ns.contains e.header.moduleNames[i.toNat]!)
