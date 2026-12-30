import Lean
open Lean Elab Parser Command Meta

def opTags : List String := ["hyp","ins","cnj","dsj","c2d","d2c","iff","imp","cmp","lit","gol"]

-- the fresh proposition of `gol`: the space keeps it apart from every name written without `«»`
def gN : Name := `«any prop»

def ext (src : String) (x : Syntax) : String :=
  match x.getPos?, x.getTailPos? with
  | some p, some q => String.Pos.Raw.extract src p q
  | _, _ => ""

def oneLine (s : String) : String := Id.run do
  let f (w : String) := if w.any (fun c => c == '\n' || c == '\r') then " " else w
  let mut o := ""
  let mut w := ""
  for c in s.toList do
    if c.isWhitespace then w := w.push c
    else
      o := (o ++ f w).push c
      w := ""
  return o ++ f w

structure Edit where
  o : String
  p : String.Pos.Raw
  q : String.Pos.Raw
  r : String
  deriving Inhabited, BEq

abbrev Ix := Std.HashMap (Nat × Nat) (Array (ContextInfo × TermInfo))

def index (ts : PersistentArray InfoTree) : Ix :=
  ts.foldl (init := {}) fun m t => t.foldInfo (init := m) fun c i m =>
    match i with
    | .ofTermInfo i => match i.stx.getPos?, i.stx.getTailPos? with
      | some p, some q => m.alter (p.byteIdx, q.byteIdx) fun a => some ((a.getD #[]).push (c, i))
      | _, _ => m
    | _ => m

partial def unp (x : Syntax) : Syntax :=
  if x.isOfKind ``Lean.Parser.Term.paren then unp (x.getArg 1) else x

-- `f` on the elaborated forms of `x`, outermost first, until one gives a value
def ask {α : Type} (ix : Ix) (x : Syntax) (f : Expr → MetaM (Option α)) : IO (Option α) := do
  let (some p, some q) := (x.getPos?, x.getTailPos?) | return none
  for (c, i) in ix.getD (p.byteIdx, q.byteIdx) #[] do
    if let .ok (some v) ← (c.runMetaM i.lctx do f (← instantiateMVars i.expr).consumeMData).toBaseIO then return some v
  return none

-- a `Bool` where a type is expected is coerced to a proposition
def prop (ix : Ix) (x : Syntax) : IO Bool :=
  return (← ask ix (unp x) fun e => return some ((← isProp e) || (← whnfR (← inferType e)).isConstOf ``Bool)).getD false

def headed (ix : Ix) (x : Syntax) (n : Name) : IO Bool :=
  return (← ask ix x fun e => return if e.isAppOf n then some () else none).isSome

def dec (p : Expr) : MetaM (Option Bool) := do
  let some i ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
  let v ← withAtLeastTransparency .default <| whnf (mkApp2 (mkConst ``Decidable.decide) p i)
  return if v.isConstOf ``true then some true else if v.isConstOf ``false then some false else none

-- the comparison edits are sound only where `<` and `≤` are those of a preorder
def ordered (t : Expr) : MetaM Bool := do
  let a ← mkAppOptM ``Std.IsPreorder #[t, none]
  let b ← mkAppOptM ``Std.LawfulOrderLT #[t, none, none]
  return (← synthInstance? a).isSome && (← synthInstance? b).isSome

-- a literal wraps around in `Fin n` or `BitVec n`: moving it is sound only if it moves the value
def le (t : Expr) (a b : Nat) : MetaM Bool := do
  return (← dec (← mkAppM ``LE.le #[← mkNumeral t a, ← mkNumeral t b])) == some true

def mn (us : Array Name) (x : Syntax) : Bool :=
  !us.isEmpty && (x.find? fun t => t.isIdent && us.any fun u => !u.isAnonymous && u.isPrefixOf t.getId).isSome

def rels : List (Name × Name × String × Name) :=
  [(`«term_<_»,``Lean.«binderPred<_»,"<",``LT.lt),(`«term_≤_»,``Lean.«binderPred≤_»,"≤",``LE.le),
   (`«term_>_»,``Lean.«binderPred>_»,">",``GT.gt),(`«term_≥_»,``Lean.«binderPred≥_»,"≥",``GE.ge),
   (`«term_=_»,.anonymous,"=",``Eq),(`«term_≠_»,``Lean.«binderPred≠_»,"≠",``Ne)]

def moves (b : Bool) : String → List String
  | "<" => if b then [] else ["≤","≠"]
  | ">" => if b then [] else ["≥","≠"]
  | "≤" => if b then ["<","="] else []
  | "≥" => if b then [">","="] else []
  | "≠" => if b then ["<",">"] else []
  | "=" => if b then [] else ["≤","≥"]
  | _ => []

-- what `moves` gives next to a 0 in `Nat` and is equivalent to the original or to `True`; `l`: 0 is on the left
def idle (b l : Bool) (o n : String) : Bool :=
  if b then (o, n) == (if l then "≥" else "≤", "=") || (o, n) == ("≠", if l then "<" else ">")
  else o == "=" || o == (if l then "<" else ">")

def bare (x : Syntax) : Bool :=
  x.isIdent || [``Lean.Parser.Term.paren, ``Lean.Parser.Term.app, `«term¬_»].contains x.getKind || rels.any (·.1 == x.getKind)

def wr (src : String) (x : Syntax) : String := if bare x then ext src x else s!"({ext src x})"

structure Ctx where
  src : String
  ix : Ix

-- `x` made trivial with `t` (`True` through `∨`, `False` through `∧`). A variable bound without a
-- type may get it from `x`, which then has to stay, on the right: `Decidable` evaluates the left side first
def Ctx.triv (c : Ctx) (us : Array Name) (x : Syntax) (b : Bool) : String :=
  let (o, t) := if b then ("∨", "True") else ("∧", "False")
  if mn us x then s!"({t} {o} {wr c.src x})" else t

def Ctx.sub (c : Ctx) (o : String) (x : Syntax) (r : String) : Array Edit :=
  match x.getPos?, x.getTailPos? with
  | some p, some q => if ext c.src x == r then #[] else #[⟨o, p, q, r⟩]
  | _, _ => #[]

-- `a R d` without an `a` is the binder predicate `R d` of `∀ x < d,`; `b`: in positive position
def Ctx.rel (c : Ctx) (b : Bool) (s : Syntax) (o : String) (h : Name) (a : Option Syntax) (d : Syntax) : IO (Array Edit) := do
  let zs := (a.map (·, true)).toArray.push (d, false)
  if (moves b o).isEmpty && !zs.any (·.1.isNatLit?.isSome) then return #[]
  let some t ← (if a.isSome then ask c.ix s fun e => return if e.isAppOf h then e.getAppArgs[0]? else none
    else ask c.ix (unp d) fun e => return some (← inferType e)) | return #[]
  -- next to a literal of `Bool` a comparison is the original, `True` or `False`
  if (o == "=" || o == "≠") && (← ask c.ix s fun e => do
      if !e.isAppOf h || !(← whnfR t).isConstOf ``Bool then return none
      return if ← e.getAppArgs.anyM fun x => return [``true, ``false].any (← whnfR x).isConstOf then some () else none).isSome then
    return #[]
  let ty {α : Type} (f : MetaM α) : IO (Option α) :=
    if a.isSome then ask c.ix s fun e => if e.isAppOf h then some <$> f else return none
    else ask c.ix (unp d) fun _ => return some (← f)
  if (← ty (ordered t)) != some true then return #[]
  let n := (← ty (return (← whnfR t).isConstOf ``Nat)) == some true
  let ta := (a.map (ext c.src)).getD ""
  let td := ext c.src d
  let mk (a o d : String) := if a == "" then s!"{o} {d}" else s!"{a} {o} {d}"
  let zl := n && a.any (·.isNatLit? == some 0)
  let zr := n && d.isNatLit? == some 0
  let mut r := #[]
  for m in moves b o do
    if !(zl && idle b true o m || zr && idle b false o m) then r := r ++ c.sub "cmp" s (mk ta m td)
  if o != "=" && o != "≠" then
    for (x, l) in zs do
      if let some k := x.isNatLit? then
        let up := (l == (o == "<" || o == "≤")) == b
        if up || k > 0 then
          let k' := if up then k + 1 else k - 1
          if (← ty (le t (min k k') (max k k'))) == some true then
            r := r ++ c.sub "lit" s (if l then mk (toString k') o td else mk ta o (toString k'))
  return r

mutual

partial def Ctx.bnd (c : Ctx) (b : Bool) (us : Array Name) (s : Syntax) (g : Bool) : IO (Array Edit × Array Name) := do
  if s.isIdent then return (#[], #[s.getId])
  let k := s.getKind
  if k == ``Lean.Parser.Term.instBinder then
    if g && b && (← prop c.ix (s.getArg 2)) then return (c.sub "ins" s "", #[])
  if ![``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
      ``Lean.Parser.Term.strictImplicitBinder].contains k then return (#[], #[])
  let t := (s.getArg 2).getArg 1
  if t.isMissing || t.isOfKind ``Lean.Parser.Term.hole then return (#[], (s.getArg 1).getArgs.map (·.getId))
  if !(← prop c.ix t) then return (#[], #[])
  let mut r := #[]
  if b then
    if let (some p, some q, some x, some y) := (s.getPos?, s.getTailPos?, t.getPos?, t.getTailPos?) then
      let n := c.triv us t true
      if ext c.src t != n then
        r := r.push ⟨"hyp", p, q, String.Pos.Raw.extract c.src p x ++ n ++ String.Pos.Raw.extract c.src y q⟩
  return (r ++ (← c.go (!b) us t), #[])

-- the edits of the proposition `s` that make the theorem stronger or keep it as it is; `b`: the theorem
-- claims `s`, else it assumes it; `us`: variables bound without a type
partial def Ctx.go (c : Ctx) (b : Bool) (us : Array Name) (s : Syntax) : IO (Array Edit) := do
  let k := s.getKind
  let e := ext c.src
  if k == ``Lean.Parser.Term.paren then return ← c.go b us (s.getArg 1)
  if k == ``Lean.Parser.Term.typeAscription then
    return ← if ((s.getArg 3).getArg 0).isOfKind ``Lean.Parser.Term.prop then c.go b us (s.getArg 1) else return #[]
  if let some (_, _, o, h) := rels.find? (·.1 == k) then
    return ← c.rel b s o h (some (s.getArg 0)) (s.getArg 2)
  if k == `«term_∧_» || k == `«term_∨_» then
    let a := k == `«term_∧_»
    if !(← headed c.ix s (if a then ``And else ``Or)) then return #[]
    let x := s.getArg 0
    let y := s.getArg 2
    let mut r := #[]
    if a != b then
      let o := if a then "cnj" else "dsj"
      r := c.sub o x (c.triv us x a) ++ c.sub o y (c.triv us y a) ++
        c.sub (if a then "c2d" else "d2c") s s!"({wr c.src x} {if a then "∨" else "∧"} {wr c.src y})"
    return r ++ (← c.go b us x) ++ (← c.go b us y)
  if k == `«term¬_» then
    return ← if ← headed c.ix s ``Not then c.go (!b) us (s.getArg 1) else return #[]
  if k == `«term_↔_» then
    if b || !(← headed c.ix s ``Iff) then return #[]
    let x := wr c.src (s.getArg 0)
    let y := wr c.src (s.getArg 2)
    return c.sub "iff" s s!"({x} → {y})" ++ c.sub "iff" s s!"({y} → {x})"
  if k == ``Lean.Parser.Term.arrow then
    let x := s.getArg 0
    let y := s.getArg 2
    if !(← prop c.ix x) then return ← c.go b us y
    let r := if b then c.sub "hyp" x (c.triv us x true) ++ c.sub "imp" s s!"({wr c.src x} ↔ {wr c.src y})" else #[]
    return r ++ (← c.go (!b) us x) ++ (← c.go b us y)
  if k == ``Lean.Parser.Term.depArrow then
    let (r, vs) ← c.bnd b us (s.getArg 0) false
    return r ++ (← c.go b (us ++ vs) (s.getArg 2))
  if k == ``Lean.Parser.Term.forall then
    let t := ((s.getArg 2).getArg 0).getArg 1
    let mut r := #[]
    let mut us := us
    if t.isMissing then
      for x in (s.getArg 1).getArgs do
        let (r', vs) ← c.bnd b us x false
        r := r ++ r'
        us := us ++ vs
    else if ← prop c.ix t then
      r := (if b then c.sub "hyp" t (c.triv us t true) else #[]) ++ (← c.go (!b) us t)
    return r ++ (← c.go b us (s.getArg 4))
  if k == ``Lean.Parser.Term.let then return ← c.go b us (s.getArg 4)
  if k == `«term∃_,_» then
    let x := (s.getArg 1).getArg 0
    let vs := if x.isOfKind ``Lean.unbracketedExplicitBinders && (x.getArg 1).getNumArgs == 0 then
      (x.getArg 0).getArgs.map fun x => (x.getArg 0).getId else #[]
    return ← c.go b (us ++ vs) (s.getArg 3)
  if k == ``Lean.«term∀__,_» || k == ``Lean.«term∃__,_» then
    let x := (s.getArg 1).getArg 0
    let t := s.getArg 2
    let y := s.getArg 4
    let a := k == ``Lean.«term∀__,_»
    let mut r := #[]
    if let (true, some p, some q) := (x.isIdent && a == b, x.getPos?, y.getTailPos?) then
      if a then r := r.push ⟨"hyp", p, q, s!"{e x}, True ∨ {e x} {e t} → {wr c.src y}"⟩
      else r := r.push ⟨"cnj", p, q, s!"{e x}, (True ∨ {e x} {e t}) ∧ ({e y})"⟩ ++ c.sub "cnj" y (c.triv us y true)
    if let some (_, _, o, h) := rels.find? (·.2.1 == t.getKind) then
      let d := t.getArg 1
      for z in ← c.rel (if a then !b else b) t o h none d do
        -- `=` is no binder predicate: it is written out. Without a name for the variable it says nothing new
        if !z.r.startsWith "=" then r := r.push z
        else if let (true, some p, some q) := (x.isIdent, x.getPos?, y.getTailPos?) then
          let d := if d.isIdent || d.isNatLit?.isSome then e d else s!"({e d})"
          r := r.push { z with p, q, r := s!"{e x}, {e x} = {d} {if a then "→" else "∧"} {wr c.src y}" }
    return r ++ (← c.go b us y)
  return #[]

end

partial def con (s : Syntax) : Syntax :=
  let k := s.getKind
  if k == ``Lean.Parser.Term.paren then con (s.getArg 1)
  else if k == ``Lean.Parser.Term.typeAscription && ((s.getArg 3).getArg 0).isOfKind ``Lean.Parser.Term.prop then con (s.getArg 1)
  else if k == ``Lean.Parser.Term.arrow || k == ``Lean.Parser.Term.depArrow then con (s.getArg 2)
  else if [``Lean.Parser.Term.forall, ``Lean.Parser.Term.let, ``Lean.«term∀__,_»].contains k then con (s.getArg 4)
  else s

def sorryV : Syntax :=
  mkNode ``Lean.Parser.Command.declValSimple #[mkAtom ":=", mkNode ``Lean.Parser.Term.sorry #[mkAtom "sorry"],
    mkNode ``Lean.Parser.Termination.suffix #[mkNullNode, mkNullNode], mkNullNode]

-- `lemma` is Mathlib's `theorem`
def isThm (m : Syntax) : Bool :=
  m.isOfKind ``Lean.Parser.Command.declaration && (m.getArg 1).isOfKind ``Lean.Parser.Command.theorem ||
    (match m.getKind with | .str _ "lemma" => true | _ => false)

partial def thms (c : Syntax) : Array Syntax :=
  if c.isOfKind ``Lean.Parser.Command.in then thms (c.getArg 2)
  else if c.isOfKind ``Lean.Parser.Command.mutual then (c.getArg 1).getArgs.filter isThm
  else if isThm c then #[c] else #[]

def dId (m : Syntax) : Name := ((m.find? (·.isOfKind ``Lean.Parser.Command.declId)).getD .missing).getArg 0 |>.getId

def isVal (s : Syntax) : Bool :=
  [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns, ``Lean.Parser.Command.whereStructInst].contains s.getKind

-- without attributes: `@[simp]` can reject a mutant that is proved, and would offer it to the automatic
-- proofs as a lemma. With `z` the proofs are `sorry`, a warning that must not become an error
partial def strip (z : Bool) (s : Syntax) : Syntax :=
  if isVal s then (if z then sorryV else s)
  else if s.isOfKind ``Lean.Parser.Command.in && ((s.getArg 0).getArg 1).getId == `warningAsError then strip z (s.getArg 2)
  else if s.isOfKind ``Lean.Parser.Command.declModifiers then s.setArg 1 mkNullNode
  else match s with
    | .node i k a => .node i k (a.map (strip z))
    | s => s

def resolve (env : Environment) (n : Name) : Option ConstantInfo :=
  env.find? (mkPrivateName env n) <|> env.find? n

def fullN (st : Command.State) (n : Name) : Name :=
  if (`_root_).isPrefixOf n then n.replacePrefix `_root_ .anonymous else st.scopes.head!.currNamespace ++ n

inductive K where
  | killed | survived | stillborn | refuted | crashed
  deriving BEq, Inhabited

def K.all : List K := [.killed, .survived, .stillborn, .refuted, .crashed]

def K.str : K → String
  | .killed => "killed"
  | .survived => "survived"
  | .stillborn => "stillborn"
  | .refuted => "refuted"
  | .crashed => "crashed"

def K.ix (k : K) : Nat := K.all.idxOf k

def K.of (n : Nat) : K := K.all.getD n .crashed

-- `l`: line of the first error, `b`: what proved a survivor, `w`: the counterexample
structure V where
  k : K
  l : Option Nat := none
  b : Option String := none
  w : Option String := none

structure T where
  a : Array Nat := K.all.toArray.map fun _ => 0

def T.add (t : T) (k : K) : T := { a := t.a.modify k.ix (· + 1) }

def T.sum (t u : T) : T := { a := t.a.zipWith (· + ·) u.a }

def T.n (t : T) : Nat := t.a.foldl (· + ·) 0

def T.str (t : T) (sep : String) : String :=
  sep.intercalate ((K.all.filter fun k => k != .crashed || t.a.getD k.ix 0 > 0).map fun k =>
    s!"{k.str}={t.a.getD k.ix 0}")

-- past this many ms in flight a mutant is taken for an endless loop; `b` is the baseline of its command
def lim (b : Nat) : Nat := 10 * b + 30000

def unshift (p q : String.Pos.Raw) (r : String) (e : String.Pos.Raw) : String.Pos.Raw :=
  if e.byteIdx < p.byteIdx then e
  else if e.byteIdx < p.byteIdx + r.utf8ByteSize then p
  else ⟨e.byteIdx + q.byteIdx - p.byteIdx - r.utf8ByteSize⟩

def modOf (p : String) : String :=
  ((p.replace "./" "").replace ".lean" "").replace "/" "."

def modPath (m : String) : String :=
  m.replace "." "/" ++ ".lean"

def srcRoots : IO (List String) := do
  let d ← IO.FS.realPath (← IO.currentDir)
  let mut r := []
  for s in ((← IO.getEnv "LEAN_SRC_PATH").getD "").splitOn ":" do
    if s == "" || !(← System.FilePath.pathExists s) then continue
    let c := (← IO.FS.realPath s).components
    let t := c.drop d.components.length
    if d.components.isPrefixOf c && !t.contains "packages" then r := r ++ [String.join (t.map (· ++ "/"))]
  return r ++ [""]

def modName (rs : List String) (p : String) : IO String := do
  let p := p.replace "./" ""
  let d := s!"{← IO.currentDir}/"
  let p := if p.startsWith d then (p.drop d.length).toString else p
  return modOf (p.drop (rs.foldl (fun n r => if p.startsWith r then max n r.length else n) 0)).toString

def readSrc (p : String) : IO String := return (← IO.FS.readFile p).crlfToLf

def splitPats (s : String) : List String := (s.splitOn ",").filter (· != "")

def hasSub (pat nm : String) : Bool := pat != "" && (nm.splitOn pat).length > 1

structure Opts where
  verbose : Bool := false
  incl : List String := []
  excl : List String := []
  ops : List String := []
  noOps : List String := []
  sample : Nat := 0
  seed : Nat := 0
  shardI : Nat := 0
  shardN : Nat := 0
  json : Bool := false
  files : List String := []

def nat (k v : String) : Except String Nat :=
  match v.toNat? with
  | some n => pure n
  | none => throw s!"bad {k} {v}: a number is expected"

def pats (k v : String) : Except String (List String) :=
  match splitPats v with
  | [] => throw s!"{k} needs a value"
  | l => pure l

def shard (v : String) : Except String (Nat × Nat) :=
  match (v.splitOn "/").map (·.toNat?) with
  | [some i, some n] =>
    if i < n then pure (i, n) else throw s!"bad --shard {v}: shard index must be < shard count"
  | _ => throw s!"bad --shard {v}: I/N is expected"

def setOpt (o : Opts) (k : String) : Option (String → Except String Opts) :=
  match k with
  | "--include-def" => some fun v => return { o with incl := o.incl ++ (← pats k v) }
  | "--exclude-def" => some fun v => return { o with excl := o.excl ++ (← pats k v) }
  | "--ops" => some fun v => return { o with ops := o.ops ++ (← pats k v) }
  | "--no-ops" => some fun v => return { o with noOps := o.noOps ++ (← pats k v) }
  | "--sample" => some fun v => return { o with sample := ← nat k v }
  | "--seed" => some fun v => return { o with seed := ← nat k v }
  | "--shard" => some fun v => do
    let (i, n) ← shard v
    return { o with shardI := i, shardN := n }
  | _ => none

partial def parseArgs (as : List String) (o : Opts) : Except String Opts :=
  match as with
  | [] => pure o
  | a :: t =>
    if a == "-v" || a == "--verbose" then parseArgs t { o with verbose := true }
    else if a == "--json" then parseArgs t { o with json := true }
    else if !a.startsWith "-" then
      let f := modPath (modOf a)
      parseArgs t (if o.files.contains f then o else { o with files := o.files ++ [f] })
    else
      let (k, v, t) := match a.splitOn "=", t with
        | k :: v :: vs, t => (k, some ("=".intercalate (v :: vs)), t)
        | _, v :: t => (a, some v, t)
        | _, [] => (a, none, [])
      match setOpt o k, v with
      | none, _ => throw s!"unknown option {a}"
      | some _, none => throw s!"{k} needs a value"
      | some f, some v => do parseArgs t (← f v)

def keepDef (o : Opts) (nm : String) : Bool :=
  (o.incl.isEmpty || o.incl.any (hasSub · nm)) && !o.excl.any (hasSub · nm)

def keepOp (o : Opts) (tag : String) : Bool :=
  (o.ops.isEmpty || o.ops.contains tag) && !o.noOps.contains tag

def sampleSites {α : Type} (n seed : Nat) (a : Array α) : Array α := Id.run do
  if n == 0 || n >= a.size then return a
  let mut arr := a
  let mut st := seed * 2654435761 + 12345
  for i in [0:n] do
    st := (st * 1103515245 + 12345) % 2147483648
    let j := i + st % (arr.size - i)
    arr := arr.swapIfInBounds i j
  return arr.take n

-- the sites to run out of `n`, numbered over all files
def pick (o : Opts) (n : Nat) : Array Nat :=
  let a := sampleSites o.sample o.seed (Array.range n)
  if o.shardN == 0 then a else (Array.range a.size).filterMap fun i => if i % o.shardN == o.shardI then a[i]? else none

def tag (o : Opts) (n : Nat) : String :=
  let s := o.sample > 0 && o.sample < n
  (if s then s!" (sample of {n}, seed {o.seed})" else "") ++
    (if o.shardN > 0 then s!" (shard {o.shardI}/{o.shardN} of {if s then o.sample else n})" else "")

def jobs : Nat := 4

-- heartbeats, in thousands, for one automatic proof and for the whole search of a counterexample
def autoH : Nat := 5000
def refH : Nat := 5000
def tries : Nat := 64

structure Site extends Edit where
  d : Name
  n : Name
  c : Nat
  deriving Inhabited

-- a file: the state before every command, the cost of each in ms and whether it failed, the commands
structure B where
  f : String
  m : String
  ic : Parser.InputContext
  sn : Array Frontend.State
  tm : Array (Nat × Bool)
  cm : Array Syntax

def B.src (b : B) : String := b.ic.fileMap.source

def quiet (cs : Command.State) (i : Bool) (h : Option Nat) : Command.State :=
  { cs with messages := {}, infoState := { enabled := i }, scopes := cs.scopes.modifyHead fun s =>
    { s with opts := h.elim (s.opts.setBool `warningAsError false) fun h => (s.opts.setBool `warningAsError false).set `maxHeartbeats h } }

def elabC (ic : Parser.InputContext) (st : Frontend.State) (c : Syntax) (i : Bool) : IO Command.State := do
  let (_, s) ← ((Frontend.elabCommandAtFrontend c).run { inputCtx := ic }).run
    { st with commandState := quiet st.commandState i none, cmdPos := st.parserState.pos }
  return s.commandState

def parseC (ic : Parser.InputContext) (st : Frontend.State) : Syntax × ModuleParserState × MessageLog :=
  let s := st.commandState.scopes.head!
  Parser.parseCommand ic { env := st.commandState.env, options := s.opts, currNamespace := s.currNamespace, openDecls := s.openDecls }
    st.parserState {}

def term {α : Type} (ic : Parser.InputContext) (cs : Command.State) (h : Nat) (x : TermElabM α) : IO (Option α) := do
  let c : Command.Context := { fileName := ic.fileName, fileMap := ic.fileMap, snap? := none, cancelTk? := none }
  match ← ((liftTermElabM x) c |>.run (quiet cs false h)).toIO' with
  | .ok (a, _) => return some a
  | .error _ => return none

def newC (a b : Environment) : Array ConstantInfo :=
  b.constants.map₂.foldl (fun r n c => if a.constants.map₂.contains n then r else r.push c) #[]

def srr (c : ConstantInfo) : Bool := c.type.hasSorry || (c.value? (allowOpaque := true)).any (·.hasSorry)

-- without a hypothesis two universes it had tied together come apart: they are not compared
def noU (e : Expr) : Expr :=
  e.replace fun
    | .const n (_ :: _) => some (.const n [])
    | .sort l => some (.sort (if l.isZero then l else .succ .zero))
    | _ => none

-- every binder of `u` that is no proposition is one of `t`: a variable whose type changed with the
-- edit would make another theorem, not a stronger one
def same (t u : Expr) : MetaM Bool :=
  forallTelescope t fun xs _ => forallTelescope u fun ys _ => do
    let mut a := #[]
    let mut b := #[]
    let mut s := xs
    for y in ys do
      let d ← y.fvarId!.getDecl
      let v := noU (d.type.replaceFVars a b)
      let some i ← s.findIdxM? fun x => do
          let e ← x.fvarId!.getDecl
          return e.userName.eraseMacroScopes == d.userName.eraseMacroScopes && noU e.type == v
        | if d.userName == gN || (← isProp d.type) then continue else return false
      a := a.push y
      b := b.push s[i]!
      s := s.eraseIdxIfInBounds i
    return true

def auto (ic : Parser.InputContext) (cs : Command.State) (c : ConstantInfo) : IO (Option String) := do
  for i in [0:4] do
    let r ← term ic cs autoH do
      let (n, t) ← match i with
        | 0 => pure ("omega", ← `(tactic| omega))
        | 1 => pure ("decide", ← `(tactic| decide))
        | 2 => pure ("simp_all", ← `(tactic| simp_all))
        | _ => pure ("grind", ← `(tactic| grind))
      let g ← mkFreshExprMVar c.type
      let m ← if n == "decide" then pure g.mvarId! else Prod.snd <$> g.mvarId!.intros
      if !(← Lean.Elab.Tactic.run m (Lean.Elab.Tactic.evalTactic t)).isEmpty then return none
      let v ← instantiateMVars g
      if v.hasExprMVar || v.hasSorry || v.getUsedConstants.contains c.name then return none
      addDecl (.thmDecl { name := `_mutant, levelParams := c.levelParams, type := c.type, value := v })
      return some n
    if let some (some n) := r then return some n
  return none

-- `ks`: the numbers written in the statement
partial def vals (ks : List Nat) (t : Expr) : MetaM (Array Expr) := do
  let t ← whnfR t
  let a := t.getAppArgs
  let lits (ns : List Nat) := ns.toArray.mapM (mkNumeral t)
  let two (x : Expr) : MetaM (Array Expr) := return (← vals ks x).extract 0 2
  match t with
  | .sort .zero => return #[mkConst ``True, mkConst ``False]
  | .sort _ => return if t.sortLevel! == .succ .zero then #[mkConst ``Nat, mkConst ``Bool] else #[]
  | .forallE n d b i => if b.hasLooseBVars then return #[] else return (← vals ks b).extract 0 3 |>.map (.lam n d · i)
  | _ => match t.getAppFn.constName? with
    | some ``Nat => lits ([0, 1, 2, 3, 5] ++ ks).eraseDups
    | some ``Int => return (← lits ([0, 1, 2] ++ ks).eraseDups) ++ (← (← lits [1, 2]).mapM fun x => mkAppM ``Neg.neg #[x])
    | some ``Bool => return #[mkConst ``true, mkConst ``false]
    | some ``Fin => match (← whnf a[0]!).nat? <|> (← whnf a[0]!).rawNatLit? with
      | some n => lits (List.range (min n 5))
      | none => return #[]
    | some ``Option => return #[← mkNone a[0]!] ++ (← (← two a[0]!).mapM fun x => mkSome a[0]! x)
    | some ``List =>
      let v ← two a[0]!
      (#[[], v.toList.take 1, v.toList, v.toList.reverse ++ v.toList]).mapM (mkListLit a[0]!)
    | some ``Prod => return (← (← two a[0]!).mapM fun x => do (← two a[1]!).mapM fun y => mkAppM ``Prod.mk #[x, y]).flatten
    | _ => return #[]

partial def nums (e : Expr) (a : Array Nat) : Array Nat :=
  match e with
  | .lit (.natVal n) => if 3 < n && !a.contains n then a.push n else a
  | .app f x => nums x (nums f a)
  | .lam _ d b _ | .forallE _ d b _ => nums b (nums d a)
  | .mdata _ e => nums e a
  | _ => a

def why (p : Expr) (b : Bool) : MetaM Expr := do
  let i ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp3 (mkConst (if b then ``of_decide_eq_true else ``of_decide_eq_false)) p i (← mkEqRefl (mkConst (if b then ``true else ``false)))

-- one instance of `t`, its values taken by `r`: `none` if no other one is worth a try, else the arguments
-- that falsify it, those to print, and the refuted conclusion
partial def inst (ks : List Nat) (t : Expr) (r : Nat) (xs : Array Expr) (ws : Array (Name × Expr)) :
    MetaM (Option (Option (Array Expr × Array (Name × Expr) × Expr))) := do
  let .forallE n d b i := t.consumeMData | match ← dec t with
    | some false => return some (some (xs, ws, t))
    | some true => return some none
    | none => return none
  if ← isProp d then
    match ← dec d with
    | some true => inst ks (b.instantiate1 (← why d true)) r (xs.push (← why d true)) ws
    | some false => return some none
    | none => return none
  else if i.isInstImplicit then
    let some x ← synthInstance? d | return none
    inst ks (b.instantiate1 x) r (xs.push x) ws
  else if n == gN then inst ks (b.instantiate1 (mkConst ``False)) r (xs.push (mkConst ``False)) ws
  else
    let vs ← vals ks d
    if vs.isEmpty then return none
    let x := vs[r % vs.size]!
    inst ks (b.instantiate1 x) ((r / vs.size * 1103515245 + r / 7) % 2147483648) (xs.push x) (ws.push (n, x))

def refute (ic : Parser.InputContext) (cs : Command.State) (c : ConstantInfo) : IO (Option String) :=
  return Option.join <| ← term ic cs refH do
    let t := c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => .zero)
    let chk (f : Expr → MetaM Expr) : MetaM Unit := do
      let v ← withLocalDeclD `h t fun h => do mkLambdaFVars #[h] (← f h)
      if v.hasSorry then throwError "sorry"
      addDecl (.thmDecl { name := `_witness, levelParams := [], type := mkNot t, value := v })
    let ks := (nums t #[]).toList.take 3 |>.flatMap fun k => [k, k + 1, k - 1]
    for j in [0:tries] do
      match ← inst ks t (if j < 8 then j else j * 2654435761 % 2147483648) #[] #[] with
      | none => break
      | some none => pure ()
      | some (some (xs, ws, g)) =>
        chk fun h => return mkApp (← why g false) (mkAppN h xs)
        if ws.isEmpty then return some "decide"
        let l ← ws.mapM fun (n, x) => return s!"{n.eraseMacroScopes} := {oneLine (← ppExpr x).pretty}"
        return some (", ".intercalate l.toList)
    if (← dec t) == some false then
      chk fun h => return mkApp (← why t false) h
      return some "decide"
    return none

def judge (b : B) (s : Site) : IO V := do
  let some st := b.sn[s.c]? | return ⟨.crashed, none, none, none⟩
  -- `gN` is bound nowhere: the elaborator puts `{gN : Prop}` in front of the binders
  let st := if s.o != "gol" then st else { st with commandState.scopes := st.commandState.scopes.modifyHead fun x =>
    { x with opts := (x.opts.setBool `autoImplicit true).setBool `relaxedAutoImplicit true } }
  let msrc := String.Pos.Raw.extract b.src ⟨0⟩ s.p ++ s.r ++ String.Pos.Raw.extract b.src s.q b.src.rawEndPos
  let ic := Parser.mkInputContext msrc b.f
  let at0 (m : MessageLog) : Option Nat :=
    (m.toList.find? (·.severity == .error)).map fun m =>
      (b.ic.fileMap.toPosition (unshift s.p s.q s.r (ic.fileMap.ofPosition m.pos))).line
  let l0 := some (b.ic.fileMap.toPosition s.p).line
  let (c, ps, ms) := parseC ic st
  let e := (b.sn[s.c + 1]?.map (·.parserState.pos)).getD ⟨0⟩
  if ms.hasErrors || ps.pos.byteIdx + s.q.byteIdx != e.byteIdx + s.p.byteIdx + s.r.utf8ByteSize then
    return { k := .stillborn, l := at0 ms <|> l0 }
  let z ← elabC ic st (strip true c) false
  if z.messages.hasErrors then return { k := .stillborn, l := at0 z.messages <|> l0 }
  let some t := resolve z.env s.n | return { k := .stillborn, l := l0 }
  let some t0 := (b.sn[s.c + 1]?).bind fun x => resolve x.commandState.env s.n | return { k := .stillborn, l := l0 }
  if (← term ic z 200000 (same t0.type t.type)) != some true then return { k := .stillborn, l := l0 }
  let r ← elabC ic st (strip false c) false
  if !r.messages.hasErrors && (resolve r.env s.n).any (·.type == t.type) && !(newC st.commandState.env r.env).any srr then
    return { k := .survived, b := some "proof" }
  if let some n ← auto ic z t then return { k := .survived, b := some n }
  if let some w ← refute ic z t then return { k := .refuted, w := some w }
  return { k := .killed, l := at0 r.messages <|> l0 }

-- a variable can get its type from the conclusion alone: the type of the fresh proposition keeps the old
-- conclusion, in its column, for the elaborator and reduces to `Prop`
def judgeG (b : B) (s : Site) : IO V := do
  let v ← judge b s
  if s.o != "gol" || v.k != .stillborn then return v
  let i := "\n".pushn ' ' (b.ic.fileMap.toPosition s.p).column
  judge b { s with r := s!"({s.r} : (fun _ : Prop => Prop) ({i}{String.Pos.Raw.extract b.src s.p s.q}))" }

-- `Frontend.processCommand` loses a parse error: the elaborator starts with an empty log
partial def trail (ic : Parser.InputContext) (st : Frontend.State) (sn : Array Frontend.State) (tm : Array (Nat × Bool)) :
    IO (Array Frontend.State × Array (Nat × Bool)) := do
  let st := { st with commandState.messages := {} }
  let t ← IO.monoMsNow
  let (c, ps, ms) := parseC ic st
  let (_, s) ← ((Frontend.elabCommandAtFrontend c).run { inputCtx := ic }).run
    { st with parserState := ps, cmdPos := st.parserState.pos, commands := st.commands.push c }
  let tm := tm.push ((← IO.monoMsNow) - t, ms.hasErrors || s.commandState.messages.hasErrors)
  if Parser.isTerminalCommand c then return ((sn.push st).push s, tm)
  trail ic s (sn.push st) tm

-- an import switches the execution of initializers off again
unsafe def load (f : String) : IO B := do
  Lean.enableInitializersExecution
  initSearchPath (← findSysroot)
  let m ← modName (← srcRoots) f
  let ic := Parser.mkInputContext (← readSrc f) f
  let (hdr, mpst, ms) ← Parser.parseHeader ic
  let n := (m.splitOn ".").foldl (fun n s => if s == "" then n else .str n s) .anonymous
  let (env, ms) ← processHeader hdr {} ms ic (mainModule := n)
  if ms.hasErrors then
    for m in ms.toList do IO.eprintln (← m.toString)
    throw <| IO.userError s!"refusing to run: the header of {f} does not elaborate"
  let cs := Command.mkState env {} (({} : Options).setBool `linter.all false)
  let (sn, tm) ← trail ic { commandState := { cs with infoState.enabled := false }, parserState := mpst, cmdPos := mpst.pos } #[] #[]
  let some fin := sn.back? | throw <| IO.userError "empty baseline"
  return { f, m, ic, sn, tm, cm := fin.commands }

-- the constants of the file whose proof is `sorry`, directly or through another one of them
def tainted (env : Environment) : NameSet := Id.run do
  let cs := env.constants.map₂.toList.toArray
  let mut r : NameSet := cs.foldl (fun r (n, c) => if srr c then r.insert n else r) {}
  if r.isEmpty then return r
  let us := cs.map fun (n, c) => (n, c.getUsedConstantsAsSet.toArray)
  repeat
    let a := us.filter fun (n, u) => !r.contains n && u.any r.contains
    if a.isEmpty then break
    r := a.foldl (fun r (n, _) => r.insert n) r
  return r

-- the names a signature binds
def bound (g : Syntax) : Array Name := Id.run do
  let mut r := (g.getArg 0).getArgs.map (·.getId)
  for s in g.topDown do
    if [``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder, ``Lean.Parser.Term.strictImplicitBinder,
        ``Lean.Parser.Term.forall].contains s.getKind then r := r ++ (s.getArg 1).getArgs.map (·.getId)
    if s.isOfKind ``Lean.binderIdent then r := r.push (s.getArg 0).getId
  return r

partial def idents (s : Syntax) : Array Name :=
  if s.isIdent then #[s.getId] else s.getArgs.flatMap idents

def B.sites (b : B) (o : Opts) (loud : Bool) : IO (Array Site) := do
  let some fin := b.sn.back? | return #[]
  let bad := tainted fin.commandState.env
  let mut r := #[]
  for i in [0:b.cm.size] do
    let c := b.cm[i]!
    let ts := (thms c).filter fun t => keepDef o (dId t).toString
    if ts.isEmpty then continue
    let (some st, some nx) := (b.sn[i]?, b.sn[i + 1]?) | continue
    let sk (t : Syntax) (y : String) : IO Unit := do
      if loud then
        IO.eprintln s!"skipped {dId t} ({b.m}:{(b.ic.fileMap.toPosition (t.getPos?.getD ⟨0⟩)).line}): {y}"
    if (b.tm.getD i (0, true)).2 then
      for t in ts do sk t "the baseline has an error"
      continue
    let s ← elabC b.ic st (strip true c) true
    let x : Ctx := { src := b.src, ix := index s.infoState.substituteLazy.get.trees }
    for t in ts do
      let n := fullN st.commandState (dId t)
      let some k := resolve nx.commandState.env n | sk t "no such constant after the baseline"; continue
      if bad.contains k.name then
        sk t "the baseline uses sorry"
        continue
      let some g := t.find? (·.isOfKind ``Lean.Parser.Command.declSig) | continue
      let mut es := #[]
      -- an auto-bound variable gets its type from the statement alone
      let vs := bound g ++ st.commandState.scopes.head!.varDecls.flatMap (idents ·.raw)
      let mut us := k.type.getForallBinderNames.toArray.filter fun n => !n.hasMacroScopes && !vs.contains n
      for y in (g.getArg 0).getArgs do
        let (e, v) ← x.bnd true us y true
        es := es ++ e
        us := us ++ v
      let y := (g.getArg 1).getArg 1
      es := es ++ (← x.go true us y)
      if (← term b.ic nx.commandState 200000 do forallTelescope (← zetaReduce k.type) fun xs e => do
          return ![``False, ``Not].any e.isAppOf && (← xs.anyM fun x => do isProp (← inferType x))) == some true then
        es := es ++ x.sub "gol" (con y) s!"({gN} : Prop)"
      for j in [0:es.size] do
        let e := es[j]!
        if keepOp o e.o && !(es.extract 0 j).contains e then r := r.push { toEdit := e, d := dId t, n, c := i }
  return r

def row (b : B) (s : Site) (v : V) : Json :=
  let p := b.ic.fileMap.toPosition s.p
  let q := b.ic.fileMap.toPosition s.q
  let k := if v.k == .killed then .mkObj [("name", .null), ("file", b.f), ("line", toJson v.l)] else .null
  .mkObj [("file", b.f), ("line", p.line), ("col", p.column), ("endLine", q.line), ("endCol", q.column),
    ("def", s.d.toString), ("op", s.o), ("old", String.Pos.Raw.extract b.src s.p s.q), ("new", s.r),
    ("verdict", v.k.str), ("killer", k), ("by", toJson v.b), ("witness", toJson v.w)]

def rend (o : Opts) (b : B) (s : Site) (v : V) : String :=
  if o.json then (row b s v).compress
  else
    let p := b.ic.fileMap.toPosition s.p
    let w := match v.k with
      | .survived => (v.b.filter (· != "proof")).elim "" ("  " ++ ·)
      | .refuted => "  " ++ v.w.getD "?"
      | _ => "  " ++ v.l.elim "?" fun l => s!"{b.m}:{l}"
    let f := if o.files.length > 1 then b.f ++ ":" else ""
    s!"{s.d}  {f}{p.line}:{p.column}  {oneLine (String.Pos.Raw.extract b.src s.p s.q)} -> " ++
      s!"{if s.r.isEmpty then "∅" else oneLine s.r}  {v.k.str}{w}"

-- everything but the verdicts: with `--json` stdout is for records only
def say (o : Opts) (s : String) : IO Unit := do
  let h ← if o.json then IO.getStderr else IO.getStdout
  h.putStr s
  h.flush

def put (h : IO.FS.Handle) (j : Json) : IO Unit := do
  h.putStr (j.compress ++ "\n")
  h.flush

-- what a worker is asked for: file `k`, with `o` sites in the files before it and `a` in all of them if
-- that is known; `c`: only to count its sites
structure Q where
  k : Nat
  o : Nat := 0
  a : Option Nat := none
  c : Bool := false
  deriving ToJson, FromJson

-- the journal a worker writes and its supervisor reads. `m`: the sites of the file, `n`: those to run,
-- `z`: when the run started. `d`: the class (`K.ix`) of every judged site. `f`: the sites in flight, each
-- with the time its start was read, its time limit and its line as `crashed`. `u`: the suspects -- in
-- flight together when the worker died, each is judged again alone.
structure J where
  q : Option Q := none
  m : Nat := 0
  n : Nat := 0
  z : Nat := 0
  d : Std.HashMap Nat K := {}
  u : Std.HashSet Nat := {}
  f : Std.HashMap Nat (Nat × Nat × String) := {}

def J.add (s : J) (now : Nat) (l : String) : J := Id.run do
  let some j := (Json.parse l).toOption | return s
  let g (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
  if let .ok q := j.getObjValAs? Q "q" then return { s with q := some q }
  if let some i := g "s" then
    return { s with f := s.f.insertIfNew i (now, (g "l").getD 0, ((j.getObjValAs? String "c").toOption).getD "") }
  if let some i := g "d" then return { s with d := s.d.insert i (K.of ((g "v").getD 0)), f := s.f.erase i }
  if let some i := g "u" then return { s with u := s.u.insert i }
  if let some m := g "m" then return { s with m, n := (g "n").getD 0, z := (g "z").getD 0 }
  return s

def J.tal (s : J) : T := s.d.fold (init := {}) fun t _ k => t.add k

partial def drain (r : IO.FS.Handle) (s : J) (pe : String) (now : Nat) : IO (J × String) := do
  let l := pe ++ (← r.getLine)
  if l.endsWith "\n" then drain r (s.add now l) "" now else return (s, l)

-- A record starts with a newline: the target's own code prints to our stdout and may stop mid-line.
def emit (o : Opts) (n i : Nat) (t : T) (el : Nat) (c : String) : IO Unit := do
  let d := t.n
  let mut out := if o.json then "" else if o.verbose then s!"[{i + 1}/{n}] {c}\n" else s!"  {c}\n"
  if o.verbose && (d % 25 == 0 || d == n) then
    out := out ++ s!"  -- {d}/{n} ({(100*d)/n}%)  {t.str " "}  elapsed={el/60000}m  eta~{((el / d) * (n - d))/60000}m\n"
  if o.json then
    IO.print ("\n" ++ c ++ "\n")
    (← IO.getStdout).flush
  say o out

-- `jobs` workers pull sites off a shared counter, so lines come out as mutants finish and `[i/n]` is the
-- site, not the arrival order. A supervised worker journals each site before and after it is judged,
-- skips the sites already done and judges the suspects first, one at a time.
def drive (o : Opts) (b : B) (sites : Array Site) (jn : Option (IO.FS.Handle × J)) (tStart : Nat) : IO T := do
  let n := sites.size
  let js := jn.elim {} (·.2)
  let tal ← IO.mkRef js.tal
  let run (w : Nat) (ids : Array Nat) : IO Unit := do
    let next ← IO.mkRef 0
    let work : IO Unit := do
      repeat
        let x ← next.modifyGet fun k => (k, k + 1)
        let some i := ids[x]? | break
        let s := sites[i]!
        jn.forM fun (h, _) => put h (.mkObj [("s", i), ("l", lim (b.tm.getD s.c (0, true)).1), ("c", rend o b s { k := .crashed })])
        let v ← judgeG b s
        let t ← tal.modifyGet fun t => let t := t.add v.k; (t, t)
        emit o n i t ((← IO.monoMsNow) - tStart) (rend o b s v)
        jn.forM fun (h, _) => put h (.mkObj [("d", i), ("v", v.k.ix)])
    let ts ← (List.range w).mapM fun _ => IO.asTask (prio := .dedicated) work
    for t in ts do IO.ofExcept (← IO.wait t)
  let (sus, rest) := ((Array.range n).filter (!js.d.contains ·)).partition js.u.contains
  run 1 sus
  run jobs rest
  tal.get

unsafe def work (o : Opts) (q : Q) (jn : Option (IO.FS.Handle × J)) : IO (Nat × T) := do
  let some f := o.files[q.k]? | throw <| IO.userError "no such file"
  let t0 ← IO.monoMsNow
  let b ← load f
  let ms := (← IO.monoMsNow) - t0
  let old := jn.any (·.2.z != 0)
  let all ← b.sites o (q.o == 0 && q.a.isNone && !old || q.c)
  let m := all.size
  let ps := if q.c then #[] else (pick o (q.a.getD (q.o + m))).filterMap fun i => if q.o ≤ i then all[i - q.o]? else none
  let z ← if old then pure (jn.elim 0 (·.2.z)) else IO.monoMsNow
  jn.forM fun (h, _) => put h (.mkObj [("m", m), ("n", ps.size), ("z", z)])
  if q.c then return (m, {})
  if o.verbose then
    say o s!"{if old then "\n" else ""}{ps.size} AST sites in theorem statements of {b.m}{if ps.size == m then "" else s!" (out of {m})"}\n\n"
    say o s!"baseline elaborates in {ms}ms\n\n"
  return (m, ← drive o b ps (jn.map fun (h, j) => (h, { j with z })) z)

def argv : IO (Option (Array String)) := do
  let .ok true := (← (IO.Process.output { cmd := "sh", args := #["-c", ""] }).toBaseIO).map (·.exitCode == 0)
    | return none
  let some s := ((← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO).toOption).bind String.fromUTF8?
    | return none
  let xs := (s.splitOn "\x00").toArray.pop
  return if xs.size < 2 then none else some (xs.extract 1 xs.size)

-- the elaborator's recursion on a large term nearly fills 8 MB and the interpreted tool on top of it
-- goes over; Lean has no `setrlimit`, so the elaborating process is `exec`ed by a shell that has it
def deep (a : Array String) (p : String) : IO IO.Process.SpawnArgs := do
  let c := "s=$(ulimit -S -s); [ $s = unlimited ] || [ $s -ge 262144 ] || " ++
    "ulimit -S -s 262144 2>/dev/null || ulimit -S -s $(ulimit -H -s) 2>/dev/null; exec \"$0\" \"$@\""
  return { cmd := "sh", args := #["-c", c, (← IO.appPath).toString] ++ a, env := #[("MUTATE_J", some p)] }

partial def sup (o : Opts) (p : String) (r w : IO.FS.Handle) (a : Array String) (s : J) (pe : String) :
    IO (Except UInt32 (Nat × T)) := do
  let ch ← IO.Process.spawn { ← deep a p with stdin := .piped, setsid := true }
  let m := s.d.size + s.u.size
  let rec poll (s : J) (pe : String) : IO (J × String × UInt32 × Array Nat) := do
    IO.sleep 200
    let x ← ch.tryWait
    let (s, pe) ← drain r s pe (← IO.monoMsNow)
    if let some c := x then return (s, pe, c, #[])
    let t ← IO.monoMsNow
    let h := ((s.f.toArray.filter fun (_, b, l, _) => t - b > l).map (·.1)).qsort (· < ·)
    if h.isEmpty then return ← poll s pe
    ch.kill
    let c ← ch.wait
    let (s, pe) ← drain r s pe t
    return (s, pe, c, h)
  let (s, pe, c, h) ← poll s pe
  let fl := s.f.keysArray.qsort (· < ·)
  if h.isEmpty && fl.isEmpty && c != 0 then return .error c
  if pe != "" then
    w.putStr "\n"
    w.flush
  let bad := if !h.isEmpty then h.filter s.f.contains else if fl.size == 1 then fl else #[]
  let mut s := s
  for i in bad do
    let some (_, _, c) := s.f[i]? | continue
    s := { s with d := s.d.insert i .crashed, f := s.f.erase i }
    emit o s.n i s.tal ((← IO.monoMsNow) - s.z) c
    put w (.mkObj [("d", i), ("v", K.crashed.ix)])
  if h.isEmpty && fl.size > 1 then
    for i in fl do
      put w (.mkObj [("u", i)])
      s := { s with u := s.u.insert i }
  if s.z != 0 && s.d.size == s.n then return .ok (s.m, s.tal)
  if s.d.size + s.u.size == m then
    throw <| IO.userError "the worker made no progress"
  sup o p r w a { s with f := {} } pe

def supervise (o : Opts) (a : Array String) (q : Q) : IO (Nat × T) := do
  let (r, p) ← IO.FS.createTempFile
  let w ← IO.FS.Handle.mk p .append
  put w (.mkObj [("q", toJson q)])
  match ← try sup o p.toString r w a {} "" finally discard (IO.FS.removeFile p).toBaseIO with
  | .ok x => return x
  | .error c => IO.Process.exit c.toUInt8

-- A worker holds one file: two environments with different imports do not fit in memory together. To
-- sample over several files their sites are counted first, by a worker each.
def all (o : Opts) (f : Q → IO (Nat × T)) : IO Unit := do
  let ks := Array.range o.files.length
  let ns ← if o.sample > 0 && ks.size > 1 then ks.mapM fun k => return (← f { k, c := true }).1 else pure #[]
  let a := if ns.isEmpty then none else some (ns.foldl (· + ·) 0)
  let ps := a.elim #[] (pick o)
  let mut n := 0
  let mut t : T := {}
  for k in ks do
    let c := ns.getD k 0
    if a.isSome && !ps.any (fun i => n ≤ i && i < n + c) then
      n := n + c
      continue
    let (m, u) ← f { k, o := n, a }
    n := n + m
    t := t.sum u
  if n == 0 && !(o.incl ++ o.excl ++ o.ops ++ o.noOps).isEmpty then
    throw <| IO.userError "no mutation sites -- did --include-def/--exclude-def/--ops/--no-ops filter everything out?"
  say o s!"\n{t.str "  "}{tag o n}\n"

unsafe def main (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseArgs args {})
  if o.files.isEmpty then
    throw <| IO.userError
      "usage: MutateSpec.lean [-v] [--json] [--include-def P,..] [--exclude-def P,..] [--ops O,..] [--no-ops O,..] [--sample N] [--seed S] [--shard I/N] <file> [file...]"
  for f in o.files do
    if !(← System.FilePath.pathExists f) then throw <| IO.userError s!"no such file: {f}"
  for t in o.ops ++ o.noOps do
    if !opTags.contains t then
      throw <| IO.userError s!"unknown op {t}; known: {String.intercalate "," opTags}"
  let some p ← IO.getEnv "MUTATE_J" | match ← argv with
    | some a => all o (supervise o a)
    | none => all o (work o · none)
  -- the supervisor never writes to our stdin: it reads EOF exactly when the supervisor is gone,
  -- even killed, and then nothing may be left running (a mutant can hold every thread forever).
  -- `exit` flushes every stdio stream and would wait for the reader's lock: wake the reader first
  discard <| IO.asTask (prio := .dedicated) do
    if (← (← IO.getStdin).getLine) == "" then
      discard (IO.FS.removeFile p).toBaseIO
      (IO.Process.exit 1 : IO Unit)
  let r ← (do
    let (s, _) ← drain (← IO.FS.Handle.mk p .read) {} "" 0
    let some q := s.q | throw <| IO.userError "empty journal"
    discard <| work o q (some (← IO.FS.Handle.mk p .append, s)) : IO Unit).toBaseIO
  if let .error e := r then discard (IO.eprintln s!"uncaught exception: {e}").toBaseIO
  discard <| (do
    let k ← IO.FS.Handle.mk "/proc/self/fd/0" .write
    k.putStr "\n"
    k.flush : IO Unit).toBaseIO
  IO.Process.exit (if r.toBool then 0 else 1)
