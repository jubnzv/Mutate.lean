import Lean
import Std.Sync.Mutex
import Std.Internal.UV.Signal
open Lean Elab Parser Command

def swaps : List (Name × String × List String) :=
  [(`«term_+_»,"+",["-","*"]),(`«term_-_»,"-",["+","/"]),(`«term_*_»,"*",["+","/"]),
   (`«term_/_»,"/",["%","*"]),(`«term_%_»,"%",["/","+"]),
   (`«term_<_»,"<",["≤","=",">"]),(`«term_≤_»,"≤",["<",">"]),
   (`«term_>_»,">",["≥","=","<"]),(`«term_≥_»,"≥",[">","<"]),
   (`«term_==_»,"==",["!="]),(`«term_!=_»,"!=",["=="]),
   (`«term_=_»,"=",["≠"]),(`«term_≠_»,"≠",["="]),
   (`«term_∧_»,"∧",["∨"]),(`«term_∨_»,"∨",["∧"]),
   (`«term_&&_»,"&&",["||"]),(`«term_||_»,"||",["&&"]),
   (`«term_&&&_»,"&&&",["|||","^^^"]),(`«term_|||_»,"|||",["&&&","^^^"]),(`«term_^^^_»,"^^^",["&&&","|||"]),
   (`«term_<<<_»,"<<<",[">>>"]),(`«term_>>>_»,">>>",["<<<"])]

def nonComm : List Name :=
  [`«term_-_»,`«term_/_»,`«term_%_»,`«term_^_»,`«term_<<<_»,`«term_>>>_»,`«term_++_»,`«term_∘_»]

-- homogeneous only: deleting an operand of `<`/`=` changes the type, every mutant stillborn
def odlK : List Name :=
  [`«term_+_»,`«term_-_»,`«term_*_»,`«term_/_»,`«term_%_»,`«term_^_»,`«term_++_»,
   `«term_&&&_»,`«term_|||_»,`«term_^^^_»,`«term_<<<_»,`«term_>>>_»,
   `«term_∧_»,`«term_∨_»,`«term_&&_»,`«term_||_»]

def unK : List Name := [`«term!_»,`«term¬_»,`«term-_»]

def opTags : List String :=
  (swaps.map (·.2.1)) ++ ["lit","ident","flip","args","operands","body","odl","mnr","cbr","cbe","unary","sdl","fdl","sib","adl","ldl","dif","mca","unw","edl"]

def ext (src : String) (x : Syntax) : Option String :=
  match x.getPos?, x.getTailPos? with
  | some p, some q => some (String.Pos.Raw.extract src p q)
  | _, _ => none

-- parens: a spliced `match`/`fun` would swallow the arms or args that follow it
def wrap (src : String) (x : Syntax) : Option String :=
  (ext src x).map fun t => if x.isOfKind ``Lean.Parser.Term.paren then t else "(" ++ t ++ ")"

-- `rc` tells a namespace call (`List.take n xs`, the whole name is a constant) from a receiver
-- (`xs.take n`, a local or a constant followed by a field)
def recv (src : String) (rc : Name → Bool) (f : Syntax) : Option String :=
  if f.isOfKind ``Lean.Parser.Term.proj then wrap src (f.getArg 0)
  else if f.isIdent && 2 ≤ f.getId.getNumParts && !rc f.getId then
    (ext src f).map fun t => String.intercalate "." (t.splitOn ".").dropLast
  else none

def identSwaps : List (Name × String) :=
  [(`min,"max"),(`max,"min"),(`Nat.min,"Nat.max"),(`Nat.max,"Nat.min"),
   (`true,"false"),(`false,"true"),
   (`sub?,"add?"),(`mod?,"div?"),
   (`Nat.ble,"Nat.blt"),(`Nat.blt,"Nat.ble")]

-- a mutation: `[p, q)` of the source becomes `r`; `o` is its op class
structure Edit where
  o : String
  p : String.Pos.Raw
  q : String.Pos.Raw
  r : String
  deriving Inhabited

def dl (xs : Array Syntax) (i : Nat) : Option (String.Pos.Raw × String.Pos.Raw) := do
  let x ← xs[i]?
  match xs[i + 1]? with
  | some y => return (← x.getPos?, ← y.getPos?)
  | none => guard (i > 0); return (← (← xs[i - 1]?).getTailPos?, ← x.getTailPos?)

partial def pvars (rc : Name → Bool) (t : Syntax) : Array Syntax :=
  if t.getId matches .str .anonymous _ then (if rc t.getId then #[] else #[t])
  else if t.isOfKind ``Lean.Parser.Term.dotIdent then #[]
  else if t.isOfKind ``Lean.Parser.Term.namedArgument then pvars rc (t.getArg 3)
  else if [``Lean.Parser.Term.typeAscription, ``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
      ``Lean.Parser.Term.strictImplicitBinder, ``Lean.Parser.Term.instBinder].contains t.getKind then pvars rc (t.getArg 1)
  else t.getArgs.flatMap (pvars rc)

def mn (vs : Array Name) (x : Syntax) : Bool :=
  !vs.isEmpty && (x.find? fun t => t.isIdent && vs.any (·.isPrefixOf t.getId)).isSome

def col (src : String) (p : String.Pos.Raw) : Nat := Id.run do
  let mut i := p
  let mut n := 0
  while i.byteIdx > 0 && String.Pos.Raw.get src (String.Pos.Raw.prev src i) != '\n' do
    i := String.Pos.Raw.prev src i
    n := n + 1
  return n

def sq (x : Syntax) : Syntax :=
  if x.isOfKind ``Lean.Parser.Term.doSeqBracketed then x.getArg 1 else x.getArg 0

-- a doSeq spliced into a sequence at column `c`: its later lines go there, left deeper they would
-- parse as arguments of the line before. `v`: it is the right-hand side of `←`, which takes one element
def rei (src : String) (c : Nat) (x : Syntax) (v : Bool) : Option String := do
  let x := sq x
  let t ← ext src x
  let b := col src (← x.getPos?)
  let ls := t.splitOn "\n"
  return (if v && x.getArgs.size > 1 then "do\n".pushn ' ' c else "") ++ "\n".intercalate (ls.head! :: ls.tail.map fun l =>
    let s := l.toList
    let n := (s.takeWhile (· == ' ')).length
    if n == s.length then "" else String.ofList (List.replicate (c + n - min n b) ' ' ++ s.drop n))

def ex (src : String) (x : Syntax) : Bool :=
  match (sq x).getArgs.back? with
  | some i =>
    let e := i.getArg 0
    [``Lean.Parser.Term.doReturn, ``Lean.Parser.Term.doBreak, ``Lean.Parser.Term.doContinue].contains e.getKind ||
      e.isOfKind ``Lean.Parser.Term.doExpr && ((ext src e).getD "").startsWith "throw"
  | none => false

def dif (src : String) (rc : Name → Bool) (e : Syntax) (c : Nat) (l v : Bool) : Array Edit := Id.run do
  let (some p, some q) := (e.getPos?, e.getTailPos?) | return #[]
  if e.isOfKind ``Lean.Parser.Term.doUnless then
    if !l && ex src (e.getArg 3) then return #[]
    return (rei src c (e.getArg 3) v).toArray.map fun x => ⟨"dif", p, q, x⟩
  if !e.isOfKind ``Lean.Parser.Term.doIf then return #[]
  let gs := (e.getArg 4).getArgs
  let cs := #[e.getArg 1] ++ gs.map (·.getArg 1)
  let bs := #[e.getArg 3] ++ gs.map (·.getArg 3)
  let z := if (e.getArg 5).getNumArgs > 0 then some ((e.getArg 5).getArg 1) else none
  let hv (x : Syntax) : Array Name :=
    if x.isOfKind ``Lean.Parser.Term.doIfProp && ((x.getArg 0).getArg 0).isIdent then #[((x.getArg 0).getArg 0).getId] else #[]
  let vs (x : Syntax) : Array Name :=
    hv x ++ if x.isOfKind ``Lean.Parser.Term.doIfLet then (pvars rc (x.getArg 1)).map (·.getId) else #[]
  let t (x : Syntax) := ext src (sq x)
  let eq (j : Nat) := z.any fun z => (bs.extract j bs.size).all (t · == t z)
  if eq 0 then return #[]
  let mut r : Array Edit := #[]
  if !mn (vs cs[0]!) bs[0]! && !(z.isNone && !l && ex src bs[0]!) then
    if let some x := rei src c bs[0]! v then r := r.push ⟨"dif", p, q, x⟩
  if let some z := z then
    if !mn (cs.flatMap hv) z then
      if let some x := rei src c z v then r := r.push ⟨"dif", p, q, x⟩
  for j in [1:bs.size] do
    let g := gs[j - 1]!
    if !eq j then
      if !((bs.extract (j + 1) bs.size) ++ z.toArray).any (mn (hv cs[j]!)) then
        let n := (gs[j]?.map (·.getPos?)).getD (z.bind fun _ => (e.getArg 5).getPos?)
        let d := match n with
          | some n => (g.getPos?).map (·, n)
          | none => (bs[j - 1]!.getTailPos?).bind fun a => (g.getTailPos?).map (a, ·)
        if let some (a, b) := d then r := r.push ⟨"dif", a, b, ""⟩
      if !mn (vs cs[j]!) bs[j]! then
        if let (some a, some b, some u) := (g.getPos?, (g.getArg 2).getTailPos?, bs[j]!.getTailPos?) then
          r := r.push ⟨"dif", a, q, "else" ++ String.Pos.Raw.extract src b u⟩
  return r.foldl (fun a x => if a.any fun y => y.p == x.p && y.q == x.q && y.r == x.r then a else a.push x) #[]

def mca (src : String) (rc : Name → Bool) (c : Option Nat) (ds as : Array Syntax) (v : Bool) : Array String := Id.run do
  if as.size < 2 then return #[]
  let f (x : Syntax) := match c with
    | some c => rei src c x v
    | none => wrap src x
  let hs := ds.filterMap fun d => let h := (d.getArg 0).getArg 0; if h.isIdent then some h.getId else none
  let g (x : Syntax) := ext src (if c.isSome then sq x else x)
  let ts := as.map fun a => g (a.getArg 3)
  let mut r := #[]
  for a in as do
    let b := a.getArg 3
    if !ts.all (· == g b) && !mn ((pvars rc (a.getArg 1)).map (·.getId) ++ hs) b then r := r.push (f b)
    if let #[d] := ds then
      let ps := (a.getArg 1).getSepArgs
      if let #[x] := (ps[0]?.map (·.getSepArgs)).getD #[] then
        if ps.size == 1 && x.getId matches .str .anonymous _ && !rc x.getId && mn #[x.getId] b && !mn hs b &&
            ext src (a.getArg 1) != g b then
          r := r.push do
            let e ← ext src (d.getArg 1)
            let n ← ext src x
            match c with
            | some c =>
              let s := s!"let {n} := {e}\n{"".pushn ' ' c}{← rei src c b false}"
              return if v then "do\n".pushn ' ' c ++ s else s
            | none => return s!"(let {n} := {e}; {← ext src b})"
      if (ext src (a.getArg 1)).isSome && ext src (a.getArg 1) == g b then
        r := r.push (if c.isSome then ext src (d.getArg 1) else wrap src (d.getArg 1))
  return r.foldl (fun a x => match x with
    | some x => if a.contains x then a else a.push x
    | none => a) #[]

def unwX : List String :=
  ["id","pure","return","some","Option.some",".some","Except.ok",".ok","Except.error",".error","throw","toString","repr","flip"]

def pk : List Name := [``Lean.Parser.Term.paren, ``Lean.Parser.Term.tuple, ``Lean.Parser.Term.typeAscription]

partial def cd (s : Syntax) : Bool :=
  s.isOfKind ``Lean.Parser.Term.cdot || !pk.contains s.getKind && s.getArgs.any cd

partial def nt (a : Syntax) : Bool :=
  let x := a.getArg 1
  a.isOfKind ``Lean.Parser.Term.fun || a.isOfKind ``Lean.Parser.Term.dotIdent ||
  a.isOfKind ``Lean.Parser.Term.tuple && x.getNumArgs == 0 || pk.contains a.getKind && a.getArgs.any cd ||
  a.isOfKind ``Lean.Parser.Term.paren && nt x || a.isOfKind ``Lean.Parser.Term.typeAscription && x.isOfKind ``Lean.Parser.Term.fun

def unw (src : String) (s : Syntax) : Option String := do
  let f := s.getArg 0
  let a ← (s.getArg 1).getArgs.back?
  guard (f.isIdent || f.isOfKind ``Lean.Parser.Term.dotIdent || f.isOfKind ``Lean.Parser.Term.proj)
  guard !(unwX.contains (← ext src f))
  guard !(nt a || [``Lean.Parser.Term.namedArgument, ``Lean.Parser.Term.ellipsis, ``Lean.Parser.Term.do,
    numLitKind, strLitKind, charLitKind, scientificLitKind, ``Lean.Parser.Term.hole, ``Lean.Parser.Term.syntheticHole,
    ``Lean.Parser.Term.sorry].contains a.getKind)
  let t ← ext src a
  return if a.isIdent || [``Lean.Parser.Term.paren, ``Lean.Parser.Term.tuple, `«term[_]», `«term#[_,]»,
    ``Lean.Parser.Term.structInst, ``Lean.Parser.Term.anonymousCtor].contains a.getKind then t else "(" ++ t ++ ")"

partial def collect (src : String) (rc : Name → Bool) (s : Syntax) : Array Edit := Id.run do
  let mut acc := #[]
  let shd (d : Syntax) : Bool :=
    let a := d.isOfKind ``Lean.Parser.Term.doIdDecl
    let x := if a then d.getArg 0
      else if d.isOfKind ``Lean.Parser.Term.letIdDecl && (d.getArg 1).getNumArgs == 0 then (d.getArg 0).getArg 0
      else .missing
    x.getId matches .str .anonymous _ && ((d.getArg (if a then 3 else 4)).find? (·.getId.getRoot == x.getId)).isSome
  for a in s.getArgs do acc := acc ++ collect src rc a
  if let some (_, tag, rs) := swaps.find? (·.1 == s.getKind) then
    if s.getArgs.size > 1 then
      if let (some p, some q) := (s.getArgs[1]!.getPos?, s.getArgs[1]!.getTailPos?) then
        for r in rs do acc := acc.push ⟨tag, p, q, r⟩
  else if let some n := s.isNatLit? then
    if let (some p, some q) := (s.getPos?, s.getTailPos?) then
      acc := acc.push ⟨"lit", p, q, toString (n + 1)⟩
  else if s.isIdent then
    if let some (_, r) := identSwaps.find? (·.1 == s.getId) then
      if let (some p, some q) := (s.getPos?, s.getTailPos?) then
        acc := acc.push ⟨"ident", p, q, r⟩
  else if s.isOfKind ``Lean.Parser.Term.app then
    let fn := s.getArg 0
    let args := (s.getArg 1).getArgs
    if fn.isIdent && fn.getId == `flip && args.size ≥ 1 then
      if let (some p, some pa, some qa) := (fn.getPos?, args[0]!.getPos?, args[0]!.getTailPos?) then
        acc := acc.push ⟨"flip", p, qa, String.Pos.Raw.extract src pa qa⟩
    if h : args.size ≥ 2 then
      let a := args[args.size - 2]; let b := args[args.size - 1]
      -- named args are position-independent -> swap is a no-op, fakes a survived
      let named (x : Syntax) := x.isOfKind ``Lean.Parser.Term.namedArgument
      if !named a && !named b then
        if let (some pa, some qa, some pb, some qb) :=
            (a.getPos?, a.getTailPos?, b.getPos?, b.getTailPos?) then
          let ta := String.Pos.Raw.extract src pa qa
          let tb := String.Pos.Raw.extract src pb qb
          if ta != tb then  -- f x x, same reason
            acc := acc.push ⟨"args", pa, qb, tb ++ " " ++ ta⟩
  -- parens: `x - y - z` is `(x - y) - z`, a bare swap would print `z - x - y`
  if nonComm.contains s.getKind && s.getArgs.size > 2 then
    let a := s.getArg 0; let o := s.getArg 1; let b := s.getArg 2
    if let (some pa, some qb, some t, some wa, some wb) :=
        (a.getPos?, b.getTailPos?, ext src o, wrap src a, wrap src b) then
      if wa != wb then
        acc := acc.push ⟨"operands", pa, qb, wb ++ " " ++ t ++ " " ++ wa⟩
  let k := s.getKind
  let n := s.getArgs.size
  if let (some p, some q) := (s.getPos?, s.getTailPos?) then
    if odlK.contains k && n > 2 then
      if let (some a, some b) := (wrap src (s.getArg 0), wrap src (s.getArg 2)) then
        acc := acc.push ⟨"odl", p, q, a⟩
        if a != b then acc := acc.push ⟨"odl", p, q, b⟩
    if unK.contains k && n == 2 then
      if let some a := wrap src (s.getArg 1) then acc := acc.push ⟨"unary", p, q, a⟩
    -- `if c then x else x`: both extractions are equivalent mutants, i.e. guaranteed survivors
    if (k == `termIfThenElse || k == `termDepIfThenElse) && n > 5 then
      if let (some a, some b) := (wrap src (s.getArg (n - 3)), wrap src (s.getArg (n - 1))) then
        if a != b then acc := acc.push ⟨"cbe", p, q, a⟩ |>.push ⟨"cbe", p, q, b⟩
    if s.isOfKind ``Lean.Parser.Term.app then
      if let some r := recv src rc (s.getArg 0) then acc := acc.push ⟨"mnr", p, q, r⟩
      if let some r := unw src s then acc := acc.push ⟨"unw", p, q, r⟩
    if s.isOfKind ``Lean.Parser.Term.pipeProj then
      if let some r := wrap src (s.getArg 0) then acc := acc.push ⟨"mnr", p, q, r⟩
    if s.isOfKind ``Lean.Parser.Term.match && (s.getArg 2).getNumArgs == 0 then
      for r in mca src rc none (s.getArg 3).getSepArgs ((s.getArg 5).getArg 0).getArgs false do acc := acc.push ⟨"mca", p, q, r⟩
    if k == `termIfLet && n > 8 then
      if let (some a, some b) := (wrap src (s.getArg 6), wrap src (s.getArg 8)) then
        if a != b then
          acc := acc.push ⟨"mca", p, q, b⟩
          if !mn ((pvars rc (s.getArg 2)).map (·.getId)) (s.getArg 6) then acc := acc.push ⟨"mca", p, q, a⟩
    if (k == `«term[_]» || k == `«term#[_,]») && n > 2 then
      let xs := (s.getArg 1).getSepArgs
      if xs.size == 1 then acc := acc.push ⟨"edl", p, q, (s.getArg 0).getAtomVal ++ "]"⟩
      else if xs.size ≤ 16 then
        let mut ts := #[]
        for i in [0:xs.size] do
          if let some (a, b) := dl xs i then
            let t := String.Pos.Raw.extract src p a ++ String.Pos.Raw.extract src b q
            if !ts.contains t then ts := ts.push t
        for t in ts do acc := acc.push ⟨"edl", p, q, t⟩
  let pt := if k == ``Lean.Parser.Term.matchAlt || k == ``Lean.Parser.Term.doIfLet then s.getArg 1
    else if k == `termIfLet then s.getArg 2
    else if k == ``Lean.Parser.Term.doLetElse then s.getArg 3
    else if k == ``Lean.Parser.Term.letPatDecl || k == ``Lean.Parser.Term.doPatDecl then s.getArg 0
    else .missing
  if let (some a, some b) := (pt.getPos?, pt.getTailPos?) then
    acc := acc.filter fun x => !((x.o == "edl" || x.o == "unw") && a ≤ x.p && x.p < b)
  -- next arm only: all-pairs is quadratic, a 139-arm decoder alone yields 19k mutants
  if s.isOfKind ``Lean.Parser.Term.matchAlts then
    let rs := (s.getArg 0).getArgs.map (·.getArg 3)
    if rs.size > 1 then
      for i in [0:rs.size] do
        let a := rs[i]!; let b := rs[(i + 1) % rs.size]!
        if let (some p, some q, some ta, some tb, some wb) :=
            (a.getPos?, a.getTailPos?, ext src a, ext src b, wrap src b) then
          if ta != tb then acc := acc.push ⟨"cbr", p, q, wb⟩
    let as := (s.getArg 0).getArgs
    let ca (h : Bool) (a : Syntax) := (a.getArg 1).getSepArgs.all (·.getSepArgs.all fun t =>
      t.isOfKind ``Lean.Parser.Term.hole || !h && t.getId matches .str .anonymous _ && !rc t.getId)
    if as.size > 1 && as.any (ca false) then
      for i in [0:as.size] do
        if !ca false as[i]! && !(as[i + 1]?.any (ca true)) then
          if let some (p, q) := dl as i then acc := acc.push ⟨"adl", p, q, ""⟩
        let al := (as[i]!.getArg 1).getSepArgs
        if al.size > 1 then
          for j in [0:al.size] do
            if let some (p, q) := dl al j then acc := acc.push ⟨"adl", p, q, ""⟩
  if s.isOfKind ``Lean.Parser.Term.doSeqIndent || s.isOfKind ``Lean.Parser.Term.doSeqBracketed then
    let is := (s.getArg (if s.isOfKind ``Lean.Parser.Term.doSeqIndent then 0 else 1)).getArgs
    for i in [0:is.size] do
      let e := is[i]!.getArg 0
      let k := e.getKind
      let c := k == ``Lean.Parser.Term.doUnless || k == ``Lean.Parser.Term.doFor ||
        k == ``Lean.Parser.Term.doIf && (e.getArg 4).getNumArgs == 0 && (e.getArg 5).getNumArgs == 0
      let h := if k == ``Lean.Parser.Term.doLetArrow then (e.getArg 3).getArg 3
        else if k == ``Lean.Parser.Term.doReassignArrow then (e.getArg 0).getArg 3
        else .missing
      -- `return`, `break`, `continue` and `throw` elaborate as a right-hand side: no branch is held back there
      for (x, l, v) in [(e, i + 1 == is.size, false), (h, true, true)] do
        let w := col src (((if v then x else is[0]!).getPos?).getD 0)
        acc := acc ++ dif src rc x w l v
        if x.isOfKind ``Lean.Parser.Term.doMatch && (x.getArg 3).getNumArgs == 0 then
          if let (some p, some q) := (x.getPos?, x.getTailPos?) then
            for r in mca src rc (some w) (x.getArg 4).getSepArgs ((x.getArg 6).getArg 0).getArgs v do
              acc := acc.push ⟨"mca", p, q, r⟩
      let o := if c || k == ``Lean.Parser.Term.doIf || k == ``Lean.Parser.Term.doMatch || k == ``Lean.Parser.Term.doExpr ||
          k == ``Lean.Parser.Term.doLetArrow && ((e.getArg 3).getArg 0).isOfKind ``Lean.Parser.Term.hole then "sdl"
        else if (e.getArg 1).getNumArgs == 0 && (k == ``Lean.Parser.Term.doLet && shd ((e.getArg 3).getArg 0) ||
          k == ``Lean.Parser.Term.doLetArrow && shd (e.getArg 3)) then "ldl"
        else ""
      if o != "" && i + 1 < is.size then
        if let some (p, q) := dl is i then acc := acc.push ⟨o, p, q, ""⟩
      else if c then
        if let (some p, some q) := (e.getPos?, e.getTailPos?) then acc := acc.push ⟨"sdl", p, q, "pure ()"⟩
  if s.isOfKind ``Lean.Parser.Term.let && shd ((s.getArg 2).getArg 0) then
    if let (some p, some q, some b) := (s.getPos?, s.getTailPos?, ext src (s.getArg 4)) then
      acc := acc.push ⟨"ldl", p, q, b⟩
  if s.isOfKind ``Lean.Parser.Term.structInst && (s.getArg 1).getNumArgs > 0 then
    let ss := ((s.getArg 1).getArg 0).getSepArgs
    let fs := ((s.getArg 2).getArg 0).getSepArgs
    for i in [0:fs.size] do
      let f := fs[i]!
      let v := ext src (((f.getArg 1).getArg 2).getArg 2)
      if !ss.any fun x => v.isSome && v == (do pure s!"{← ext src x}.{← ext src (f.getArg 0)}") then
        if fs.size > 1 then
          if let some (p, q) := dl fs i then acc := acc.push ⟨"fdl", p, q, ""⟩
        else if ss.size == 1 then
          if let (some p, some q, some w) := (s.getPos?, s.getTailPos?, wrap src ss[0]!) then
            acc := acc.push ⟨"fdl", p, q, w⟩
  return acc

def isDef (c : Syntax) : Bool :=
  (c.find? (fun s => s.isOfKind ``Lean.Parser.Command.definition ||
    s.isOfKind ``Lean.Parser.Command.instance ||
    s.isOfKind ``Lean.Parser.Command.abbrev)).isSome

-- mutate bodies only, never signatures: mutating types is spec mutation and fakes
-- survived when both variants elaborate (e.g. swapping `Coe A B` args with A defeq B)
partial def bodies (s : Syntax) : Array Syntax := Id.run do
  if s.isOfKind ``Lean.Parser.Command.declValSimple ||
     s.isOfKind ``Lean.Parser.Command.declValEqns ||
     s.isOfKind ``Lean.Parser.Command.whereStructInst then
    return #[s]
  let mut acc := #[]
  for a in s.getArgs do acc := acc ++ bodies a
  return acc

-- termination hints and the values of `have`s: a change inside one leaves what the def computes
partial def inert (s : Syntax) : Array Syntax :=
  if s.isOfKind ``Lean.Parser.Termination.suffix then #[s]
  else
    let v := if s.isOfKind ``Lean.Parser.Term.have || s.isOfKind ``Lean.Parser.Term.doHave
      then #[((s.getArg 2).getArg 0).getArgs.back!] else #[]
    v ++ s.getArgs.flatMap inert

def vals : List String := ["default","0","1","true","false"]

-- whole-body -> constant; ill-typed swaps become stillborn, never fatal
def bodyVals (src : String) (b : Syntax) : Array Edit := Id.run do
  let mut acc : Array Edit := #[]
  if b.isOfKind ``Lean.Parser.Command.declValSimple then
    let t := b.getArg 1
    if let (some p, some q) := (t.getPos?, t.getTailPos?) then
      let orig := String.Pos.Raw.extract src p q
      for c in vals do if c != orig then acc := acc.push ⟨"body", p, q, c⟩
  else if b.isOfKind ``Lean.Parser.Command.declValEqns then
    if let (some p, some q) := (b.getPos?, b.getTailPos?) then
      -- the type of an equations body is a function of the matched arguments: one `_` per pattern
      let ps := b[0][0][0][0][1][0].getArgs.size / 2 + 1
      let f := ":= fun" ++ String.join (List.replicate ps " _") ++ " => "
      for c in vals do acc := acc.push ⟨"body", p, q, f ++ c⟩
  return acc

def sib (rc : Name → Bool) (m : Syntax) (bs : Array Syntax) : Array Edit := Id.run do
  let k0 := [``Lean.Parser.Term.letIdDecl, ``Lean.Parser.Term.letEqnsDecl, ``Lean.Parser.Term.letPatDecl,
    ``Lean.Parser.Term.letIdDeclNoBinders, ``Lean.Parser.Term.doIdDecl, ``Lean.Parser.Term.doPatDecl,
    ``Lean.Parser.Term.matchDiscr, ``Lean.Parser.Term.doIfProp, ``Lean.Parser.Term.doForDecl, ``Lean.Parser.Term.basicFun]
  let k1 := [``Lean.Parser.Term.letIdDecl, ``Lean.Parser.Term.letEqnsDecl, ``Lean.Parser.Term.doForDecl,
    ``Lean.Parser.Term.matchAlt, ``Lean.Parser.Term.doIfLet, `termDepIfThenElse]
  let mut d := ((m.find? fun s => s.isOfKind ``Lean.Parser.Command.declSig ||
    s.isOfKind ``Lean.Parser.Command.optDeclSig).map (pvars rc <| ·.getArg 0)).getD #[]
  let mut x : Std.HashSet Nat := {}
  for b in bs do
    for s in b.topDown do
      if k0.contains s.getKind then d := d ++ pvars rc (s.getArg 0)
      if k1.contains s.getKind then d := d ++ pvars rc (s.getArg 1)
      if s.isOfKind ``Lean.Parser.Term.doLetElse then d := d ++ pvars rc (s.getArg 3)
      if s.isOfKind `termIfLet then d := d ++ pvars rc (s.getArg 2)
      if s.isOfKind ``Lean.Parser.Term.namedArgument then x := x.insert ((s.getArg 1).getPos?.getD 0).byteIdx
      if s.isOfKind ``Lean.Parser.Term.structInstLVal || s.isOfKind ``Lean.Parser.Term.dotIdent then
        for t in s.topDown do x := x.insert (t.getPos?.getD 0).byteIdx
  let st (n : String) : String := Id.run do
    let f (t : String) := (t.dropEndWhile fun c => c == '\'' || c.isDigit || ('₀' ≤ c && c ≤ '₉')).toString
    let mut t := f n
    while t.endsWith "Star" do t := (t.dropEnd 4).toString
    return f t
  let ds := d.filterMap fun t => match t.getId, t.getPos? with
    | .str .anonymous n, some p => some (t.getId, st n, p)
    | _, _ => none
  for t in ds do x := x.insert t.2.2.byteIdx
  let mut acc := #[]
  for b in bs do
    for s in b.topDown do
      if let (.str .anonymous n, some p, some q) := (s.getId, s.getPos?, s.getTailPos?) then
        if !x.contains p.byteIdx && ds.any (·.1 == s.getId) then
          let u := st n
          let c := ds.filter fun (y, v, r) => y != s.getId && v == u && u != "" && r < p
          let ys := (c.qsort (·.2.2 > ·.2.2)).foldl (fun a t => if a.contains t.1 || a.size == 2 then a else a.push t.1) #[]
          for y in ys do acc := acc.push ⟨"sib", p, q, y.toString⟩
  return acc

partial def endsProp (t : Syntax) : Bool :=
  if t.isOfKind ``Lean.Parser.Term.prop then true
  else if t.isOfKind ``Lean.Parser.Term.paren then endsProp (t.getArg 1)
  else if t.isOfKind ``Lean.Parser.Term.arrow || t.isOfKind ``Lean.Parser.Term.depArrow ||
      t.isOfKind ``Lean.Parser.Term.forall then endsProp t.getArgs.back!
  else false

def isSpec (d : Syntax) : Bool :=
  match d.find? (fun s => s.isOfKind ``Lean.Parser.Command.declSig || s.isOfKind ``Lean.Parser.Command.optDeclSig) with
  | some g => ((g.getArg 1).find? (·.isOfKind ``Lean.Parser.Term.typeSpec)).any (endsProp <| ·.getArg 1)
  | none => false
def cName (c : Syntax) : Option String :=
  (c.find? (·.isOfKind ``Lean.Parser.Command.declId)).map fun d => (d.getArg 0).getId.toString

def spanAt (cmds : Array Syntax) (x : String.Pos.Raw) : Option Nat :=
  cmds.findIdx? fun c => match c.getPos?, c.getTailPos? with
    | some a, some b => a ≤ x && x ≤ b
    | _, _ => false

partial def mutBlock (c : Syntax) : Option Syntax :=
  if c.isOfKind ``Lean.Parser.Command.in then mutBlock (c.getArg 2)
  else if c.isOfKind ``Lean.Parser.Command.mutual then some c
  else none

-- the declarations a command declares: the members of a `mutual` block, else the command itself
def members (c : Syntax) : Array Syntax :=
  match mutBlock c with
  | some m => (m.getArg 1).getArgs
  | none => #[c]

-- the member containing `x`; a position outside every member stays with the whole command
def memberAt (c : Syntax) (x : String.Pos.Raw) : Syntax :=
  let ms := members c
  (spanAt ms x).elim c fun k => ms[k]!

structure Loc where
  m : String
  p : Position

-- the command that fails: its name, and the module and line of its first error
structure W where
  n : Option String := none
  m : Option String := none
  l : Option Nat := none

inductive K where
  | killed | survived | stillborn | crashed
  deriving BEq, Inhabited

-- the order of the summary, of a tally and of the numbers in the journal
def K.all : List K := [.killed, .survived, .stillborn, .crashed]

def K.str : K → String
  | .killed => "killed"
  | .survived => "survived"
  | .stillborn => "stillborn"
  | .crashed => "crashed"

def K.ix (k : K) : Nat := K.all.idxOf k

def K.of (n : Nat) : K := K.all.getD n .crashed

-- `w` is empty for `survived`
structure V where
  k : K
  w : W := {}

-- how many mutants got each verdict, in the order of `K.all`
structure T where
  a : Array Nat := K.all.toArray.map fun _ => 0

def T.add (t : T) (k : K) : T := { a := t.a.modify k.ix (· + 1) }

def T.n (t : T) : Nat := t.a.foldl (· + ·) 0

-- `crashed` is shown only when there is one
def T.str (t : T) (sep : String) : String :=
  sep.intercalate ((K.all.filter fun k => k != .crashed || t.a.getD k.ix 0 > 0).map fun k =>
    s!"{k.str}={t.a.getD k.ix 0}")

def W.str : W → String
  | { n := some n, .. } => n
  | { m := some m, l := some l, .. } => s!"{m}:{l}"
  | { m := some m, .. } => m
  | _ => "?"

def who (c : Option Syntax) (x : String.Pos.Raw) (loc : Option Loc) : W :=
  { n := c.bind fun c => cName (memberAt c x), m := loc.map (·.m), l := loc.map (·.p.line) }

-- past this many ms in flight a mutant is taken for an endless loop; `b` is the baseline
def lim (b : Nat) : Nat := 10 * b + 30000

-- `p` is the mutation site, `e` the first error, both in the original text
def whoAt (cmds : Array Syntax) (p e : String.Pos.Raw) (loc : Option Loc) : V :=
  let k := spanAt cmds e
  let w := who (k.map (cmds[·]!)) e loc
  ⟨if k.isSome && spanAt cmds p == k then .stillborn else .killed, w⟩

-- where a position of the mutated text sat in the original, `[p, q)` having become `r`
def unshift (p q : String.Pos.Raw) (r : String) (e : String.Pos.Raw) : String.Pos.Raw :=
  if e.byteIdx < p.byteIdx then e
  else if e.byteIdx < p.byteIdx + r.utf8ByteSize then p
  else ⟨e.byteIdx + q.byteIdx - p.byteIdx - r.utf8ByteSize⟩

-- a spliced module: where its body starts in the splice (`s`) and in its own file (`h`), the
-- options its first command starts with (`o`), whether it shares the main module of the splice (`u`),
-- whether it is a `module` (`k`), its bit (`j`), the bits of the modules its imports load (`i`), the
-- tokens those outside the splice give it (`t`) and what it realizes of imported constants (`r`)
structure Lay where
  m : String
  s : String.Pos.Raw
  h : String.Pos.Raw
  f : FileMap
  o : Options := {}
  u : Bool := false
  k : Bool := false
  j : Nat := 0
  i : Nat := 0
  t : Parser.TokenTable := {}
  r : Option (IO.Ref (NameMap NonScalar)) := none

def locate (lay : Array Lay) (o : String.Pos.Raw) : Option Loc :=
  (lay.findRev? (·.s ≤ o)).map fun l => ⟨l.m, l.f.toPosition ⟨l.h.byteIdx + o.byteIdx - l.s.byteIdx⟩⟩

-- the layout of a mutant that replaced `[p, q)` with `r`
def moved (lay : Array Lay) (p q : String.Pos.Raw) (r : String) : Array Lay :=
  lay.map fun l =>
    if q ≤ l.s then { l with s := ⟨l.s.byteIdx + r.utf8ByteSize - (q.byteIdx - p.byteIdx)⟩ } else l

-- `matcherExt` is private to its module in Lean: it is reached by its mangled name
elab "matcherExt%" : term =>
  return mkConst (mkPrivateNameCore `Lean.Meta.Match.Match `Lean.Meta.Match.matcherExt)

-- `e` with `f` in place of its fields that satisfy `p`, private ones included
def upd (p : Name → Bool) (f : Expr → MetaM Expr) (e : Expr) : MetaM Expr := do
  let t ← Meta.whnf (← Meta.inferType e)
  let s := t.getAppFn.constName!
  let v ← getEnv
  let xs ← (getStructureFields v s).mapIdxM fun i n => if p n then f (.proj s i e) else pure (.proj s i e)
  return mkAppN (mkAppN (mkConst (getStructureCtor v s).name t.getAppFn.constLevels!) t.getAppArgs) xs

-- the environment without its index of declared names by user name, which holds a name once, private or
-- not; the constants stay
elab "unindexed%" : term =>
  Meta.withLocalDeclD `e (mkConst ``Environment) fun e => do
    let z := upd (· == `normalizedTrie) fun x => do Meta.mkDefault (← Meta.inferType x)
    Meta.mkLambdaFVars #[e] (← upd (· == `asyncConstsMap) (upd (fun _ => true) z) e)

-- `k e e.x` for a variable `e` of the structure `s`, which may have a private constructor or be private
-- to `Lean.Environment`
def onFld (s x : Name) (k : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let v ← getEnv
  let s := if v.contains s then s else mkPrivateNameCore `Lean.Environment s
  Meta.withLocalDeclD `e (mkConst s) fun e => k e (.proj s ((getStructureFields v s).idxOf x) e)

-- `fun e => e.x`
elab "get%" s:ident x:ident : term => onFld s.getId x.getId fun e y => Meta.mkLambdaFVars #[e] y

-- `fun f e => { e with x := f e.x }`
elab "fld%" s:ident x:ident : term => onFld s.getId x.getId fun e y => do
  let t ← Meta.inferType y
  Meta.withLocalDeclD `f (← mkArrow t t) fun f => do
    Meta.mkLambdaFVars #[f, e] (← upd (· == x.getId) (fun y => pure (mkApp f y)) e)

elab "modChecked%" : term =>
  return mkConst (mkPrivateNameCore `Lean.Environment `Lean.Environment.modifyCheckedAsync)

elab "sized%" : term =>
  return mkConst (mkPrivateNameCore `Lean.Environment `Lean.ensureExtensionsArraySize)

def onHdr (env : Environment) (f : EnvironmentHeader → EnvironmentHeader) : Environment :=
  modChecked% env ((fld% Lean.Kernel.Environment header) f)

-- `env` with fresh realizations, kept in `r`, for the constants of the files before; each is realized in
-- the environment it was declared in, changed by `f`. That environment holds the contexts of the constants
-- before it, for nested realizations: its number of them gives the order in which all are rebuilt.
unsafe def relocal (r : IO.Ref (NameMap NonScalar)) (f : Environment → Environment) (env : Environment) :
    Environment :=
  (fld% Lean.Environment localRealizationCtxMap) (fun m =>
    let xs := m.foldl (fun a c x =>
      let e : Environment := unsafeCast ((get% Lean.RealizationContext env) x)
      a.push (((get% Lean.Environment localRealizationCtxMap) e).size, c, x, e)) #[]
    (xs.qsort (·.1 < ·.1)).foldl (init := {}) fun m (_, c, x, e) =>
      let e := (fld% Lean.Environment localRealizationCtxMap) (fun _ => m) (f e)
      m.insert c ((fld% Lean.RealizationContext env) (fun _ => unsafeCast e)
        ((fld% Lean.RealizationContext realizeMapRef) (fun _ => r) x))) env

-- A state about to elaborate the first command of a spliced module restarts as that module: its
-- own private names, no namespace, open declaration, variable or section, the options it began
-- with, nothing `local` or `scoped` of the modules before it. Every module runs one frame above
-- the bottom one of each scoped extension, which then holds only what is global.
-- Lean gives equal `match`es of a module one matcher and equal auxiliary statements one lemma. Both
-- caches start empty, so that a module gets a `match_1` and a `_proof_1` of its own: proofs tell its
-- matcher from an equal one of another module.
-- The main module is the name `lake` builds the file under: Lean takes `_private.<module>.0` off a
-- private name only when every component of the module is a string. The index of declared names starts
-- empty, so that modules can have private names that differ in the module alone. What Lean realizes of a
-- constant can bring private names of the main module along, so every module has realizations of its own:
-- those of imported constants are in `r` and serve all mutants, those of constants of the files before
-- start empty at every `enter`, as a mutant can have changed them (`relocal`).
-- Under `u` all of this stays as it is: the modules reach each other's private names.
-- Only a `module` hides what it does not make `public` and reaches the private names of its `import all`s.
-- `setMainModule` comes last: it also hands the environment to the realization of imported constants.
-- The token table is `t` and the global tokens of the spliced modules in `i`. A syntax kind that is just
-- the number `j` marks where the entries of a module start.
-- `cmdPos` is where the command before started: from `s` on, that one has already entered the module.
def enter (lay : Array Lay) (st : Frontend.State) : IO Frontend.State := do
  let some l := lay.findRev? (·.s ≤ st.parserState.pos) | return st
  if !st.commands.isEmpty && l.s ≤ st.cmdPos then return st
  let cs := st.commandState
  let k (e : Environment) := onHdr e ((fld% Lean.EnvironmentHeader isModule) fun _ => l.k)
  let r ← IO.mkRef {}
  let env := if l.u then k cs.env else unindexed% ((fld% Lean.Environment importRealizationCtx?)
    (·.map ((fld% Lean.RealizationContext realizeMapRef) l.r.getD))
    (unsafe relocal r (fun e => unindexed% ((k e).setMainModule l.m.toName)) (k cs.env)))
  let env := matcherExt%.modifyState env fun _ => {}
  let env := Meta.auxLemmasExt.modifyState env fun _ => {}
  let env := (← scopedEnvExtensionsRef.get).foldl
    (fun e x => x.pushScope (cs.scopes.foldl (fun e _ => x.popScope e) e)) env
  let (_, tokens) := (parserExtension.ext.getState env).newEntries.foldr (init := (false, l.t)) fun
    | .global (.kind (.num .anonymous j)), (_, t) => (l.i.testBit j, t)
    | .global (.token a), (true, t) => (true, t.insert a a)
    | _, r => r
  let env := parserExtension.addEntry (parserExtension.modifyState env ({ · with tokens })) (.kind (.num .anonymous l.j))
  let env := env.setMainModule (if l.u then env.mainModule else l.m.toName)
  return { st with commandState := { cs with
    env, scopes := [{ header := "", opts := l.o }], maxRecDepth := maxRecDepth.get l.o } }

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

-- a source file of the project: its text (`f`), where its header ends (`h`), whether it is a `module`
-- (`k`), its path (`p`), its imports (`im`) and their names without `Init` (`i`)
structure Src where
  m : String
  p : String
  f : FileMap
  h : String.Pos.Raw
  k : Bool
  im : Array Import
  i : List String

-- the bits of `m` and of what its imports load; `f` gives the bit and the imports of a module. `q` is 0
-- outside the module system: everything below `m`. In it an import of an import counts only when it is
-- `public` (1), or when `import all` leads to it (2, also the file itself)
partial def loads (f : Name → Nat × Array Import) (q : Nat) (m : Name) : StateM (Std.HashMap Name Nat) Nat := do
  if let some r := (← get)[Name.num m q]? then return r
  let (j, s) := f m
  let mut r := 1 <<< j
  for i in s do
    if q != 1 || i.isExported then
      r := r ||| (← loads f (if q == 2 && !i.importAll then 1 else q) i.module)
  modify (·.insert (.num m q) r)
  return r

-- `j`, `i`, `t` and `r` of the layout, per file of `g`
def tables (env : Environment) (g : List Src) :
    IO (Std.HashMap String (Nat × Nat × TokenTable × Option (IO.Ref (NameMap NonScalar)))) := do
  let z := (← parserExtension.descr.mkInitial).tokens
  let n := env.header.moduleNames.size
  let (h, _) := g.foldl (fun (h, j) x => (h.insert x.m.toName (j, x.im), j + 1)) (({} : Std.HashMap Name _), n)
  let f m := h[m]?.getD ((env.getModuleIdx? m).elim (0, #[]) fun i => (i.toNat, env.header.moduleData[i]!.imports))
  let (bs, _) := (g.mapM fun x => loads f (if x.k then 2 else 0) x.m.toName).run {}
  let mut c : Std.HashMap Token Nat := {}
  for i in [0:n] do
    for e in parserExtension.ext.getModuleEntries env i do
      if let .global (.token a) := e then
        let b := c.getD a 0
        if !b.testBit i then c := c.insert a (b ||| 1 <<< i)
  let mut r := {}
  for (x, b) in g.zip bs do
    let mut t := z
    for (a, k) in c do
      if k &&& b != 0 then t := t.insert a a
    r := r.insert x.m (n + r.size, b, t, some (← IO.mkRef {}))
  return r

def Src.b (x : Src) : String := String.Pos.Raw.extract x.f.source x.h x.f.source.rawEndPos

def srcPath (g : List Src) (m : String) : String := (g.find? (·.m == m)).elim (modPath m) (·.p)

partial def gather (rs : List String) (m : String) : List String × List Src → IO (List String × List Src)
  | (seen, g) => do
    if seen.contains m then return (seen, g)
    let path := (← rs.findM? fun r => System.FilePath.pathExists ⟨r ++ modPath m⟩).getD "" ++ modPath m
    if !(← System.FilePath.pathExists path) then return (m :: seen, g)
    let c := Parser.mkInputContext (← readSrc path) path
    let (hdr, _, _) ← Parser.parseHeader c
    let im := headerToImports hdr
    let i := (im.toList.map (·.module.toString)).filter (· != "Init")
    let mut st := (m :: seen,
      { m, p := path, f := c.fileMap, h := hdr.raw.getTailPos?.getD ⟨0⟩, k := !hdr.raw[0].isNone, im, i } :: g)
    for x in i do st ← gather rs x st
    return st

-- sweeps over `g` until one adds nothing; the order a sweep finds modules in is the order of the splice
def reachT (g : List Src) (t : String) : List String := Id.run do
  let mut r := [t]
  let mut h : Std.HashSet String := Std.HashSet.ofList r
  let mut go := true
  while go do
    go := false
    for e in g do
      if !h.contains e.m && e.i.any h.contains then
        r := e.m :: r
        h := h.insert e.m
        go := true
  return r

def topo (g : List Src) (ns : List String) : List String := Id.run do
  let n := Std.HashSet.ofList ns
  let mut out := #[]
  let mut h : Std.HashSet String := {}
  let mut go := true
  while go do
    go := false
    for e in g do
      if n.contains e.m && !h.contains e.m && e.i.all (fun i => !n.contains i || h.contains i) then
        out := out.push e.m
        h := h.insert e.m
        go := true
  return out.toList

def below (g : List Src) (k : String) : Std.HashSet String := Id.run do
  let mut r := Std.HashSet.ofList [k]
  let mut go := true
  while go do
    go := false
    for e in g do
      if r.contains e.m then
        for i in e.i do
          if !r.contains i then
            r := r.insert i
            go := true
  return r

-- killer by killer, shortest path first: a mutant dies at its cheapest killer before the
-- modules only a more expensive one needs are rebuilt
def killerOrd (g : List Src) (t : String) (inSet ks : List String) :
    List String :=
  let ps := ks.map fun k => (topo g (inSet.filter (below g k).contains)).filter (· != t)
  let ps := (ps.toArray.qsort (·.length < ·.length)).toList
  ps.foldl (fun a p => a ++ p.filter (!a.contains ·)) [t]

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
  disk : Bool := false
  json : Bool := false
  files : List String := []
  path : String → String := modPath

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
    else if a == "--disk" then parseArgs t { o with disk := true }
    else if a == "--json" then parseArgs t { o with json := true }
    else if !a.startsWith "-" then parseArgs t { o with files := o.files ++ [a] }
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

def sampleSites {α : Type} (n seed : Nat) (a : Array α) : Array α := Id.run do
  if n == 0 || n >= a.size then return a
  let mut arr := a
  let mut st := seed * 2654435761 + 12345
  for i in [0:n] do
    st := (st * 1103515245 + 12345) % 2147483648
    let j := i + st % (arr.size - i)
    arr := arr.swapIfInBounds i j
  return arr.take n

def keepOp (o : Opts) (tag : String) : Bool :=
  (o.ops.isEmpty || o.ops.contains tag) && !o.noOps.contains tag

def sorried (st : Frontend.State) (b : Bool) : Frontend.State :=
  match st.commandState.scopes with
  | h :: t => { st with commandState.scopes := { h with opts := h.opts.setBool `debug.byAsSorry b } :: t }
  | [] => st

-- one command, elaborated in the module `lay` puts it in; `z` replaces its tactic proofs of
-- propositions with sorry. The elaborator drops the messages it starts with and stays silent about a
-- command that does not parse, so the messages of the parser are put back after it ran
def step (lay : Array Lay) (ic : Parser.InputContext) (st : Frontend.State) (z : Bool) :
    IO (Bool × Frontend.State) := do
  let st ← enter lay st
  let st := if z then sorried st true else st
  let h := st.commandState.scopes.head!
  let (c, ps, ms) := Parser.parseCommand ic
    { env := st.commandState.env, options := h.opts, currNamespace := h.currNamespace, openDecls := h.openDecls }
    st.parserState {}
  let (_, s) ← ((Frontend.elabCommandAtFrontend c).run { inputCtx := ic }).run
    { st with parserState := ps, cmdPos := st.parserState.pos, commands := st.commands.push c }
  let s := { s with commandState.messages := ms ++ s.commandState.messages }
  return (Parser.isTerminalCommand c, if z then sorried s false else s)

-- the state before every command, then the final one, and what each command cost: a mutant forks
-- from the state before its own command, the prefix it shares with the baseline is never
-- elaborated twice. Stops at the first error: the frontend keeps messages per command, the final
-- state alone says nothing about the ones before it. With `c` it runs on to the end of the input, so
-- that every command gets parsed. A state is kept as it was before its command, `step` puts it in the
-- right module when the command runs.
partial def trail (c : Bool) (lay : Array Lay) (ic : Parser.InputContext) (st : Frontend.State)
    (sn : Array Frontend.State) (tm : Array Nat) : IO (Array Frontend.State × Array Nat) := do
  let t ← IO.monoMsNow
  let (done, s) ← step lay ic st false
  let tm := tm.push ((← IO.monoMsNow) - t)
  if done || (!c && s.commandState.messages.hasErrors) then return ((sn.push st).push s, tm)
  trail c lay ic s (sn.push st) tm

-- `s` and what the `import all`s in `im` reach through each other
partial def alls (env : Environment) (s : NameSet) (im : Array Import) : NameSet :=
  im.foldl (fun s i => if !i.importAll || s.contains i.module then s else
    alls env (s.insert i.module) (((env.getModuleIdx? i.module).bind (env.header.moduleData[·]?)).elim #[] (·.imports))) s

-- Files that are no `module` see everything their imports hold and can import each other, a `module`
-- needs to know what is public and what it has under `import all`. So everything is loaded, and the
-- header tells the two apart.
def impMix (im : Array Import) : IO Environment := withImporting do
  let (_, s) ← (importModulesCore im (isExported := true)).run
  let env ← finalizeImport s im {} (leakEnv := false) (loadExts := true) (isModule := true)
  let a := alls env {} im
  return onHdr env fun h =>
    let ms := h.modules.map fun m => { m with importAll := a.contains m.module }
    (fld% Lean.EnvironmentHeader modules) (fun _ => ms)
      ((fld% Lean.EnvironmentHeader importAllModules) (fun _ => ms.filter (·.importAll)) h)

-- `mx`: the header of a splice where only some files are a `module`
unsafe def imp (ic : Parser.InputContext) (mx : Bool := false) :
    IO (TSyntax ``Parser.Module.header × Environment × ModuleParserState) := do
  Lean.enableInitializersExecution
  let (hdr, mpst, ms) ← Parser.parseHeader ic
  let (env, ms) ← if mx then return (hdr, ← impMix (headerToImports hdr), mpst) else processHeader hdr {} ms ic
  if ms.hasErrors then
    for m in ms.toList do IO.eprintln (← m.toString)
    throw <| IO.userError "header import failed"
  return (hdr, env, mpst)

def opts0 (fast : Bool) : Options :=
  if fast then ({} : Options).setBool `linter.all false else {}

def boot (ic : Parser.InputContext) (env : Environment) (mpst : ModuleParserState) (fast : Bool)
    (lay : Array Lay := #[]) (c : Bool := false) : IO (Array Frontend.State × Array Nat) :=
  let cs := Command.mkState env {} (opts0 fast)
  trail c lay ic { commandState := { cs with infoState.enabled := !fast }, parserState := mpst, cmdPos := mpst.pos } #[] #[]

-- the command containing `p`: its index in `sn`, the state before every command
def ixOf (sn : Array Frontend.State) (p : String.Pos.Raw) : Nat :=
  (sn.findIdx? (p < ·.parserState.pos)).getD sn.size - 1

-- command j starts between the state before it and the one after it; `eoi` starts where the input ends
def aligned (sn : Array Frontend.State) (cs : Array Syntax) : Bool :=
  cs.size + 1 == sn.size && (cs.mapIdx fun j c =>
    match c.getPos?, sn[j]?, sn[j + 1]? with
    | some p, some a, some b =>
      a.parserState.pos ≤ p && (p < b.parserState.pos || c.isOfKind ``Lean.Parser.Command.eoi)
    | _, _, _ => true).all id

partial def inPre (c : Syntax) : Array Syntax :=
  if c.isOfKind ``Lean.Parser.Command.in then #[c.getArg 0] ++ inPre (c.getArg 2) else #[]

-- a namespaced declaration is elaborated inside that namespace, a `mutual` block inside the
-- namespace its declarations share (none if they differ)
def declNs (c : Syntax) : Name :=
  let one (d : Syntax) : Name :=
    match d.find? (·.isOfKind ``Lean.Parser.Command.declId) with
    | some i => if (`_root_).isPrefixOf (i.getArg 0).getId then .anonymous else (i.getArg 0).getId.getPrefix
    | none => .anonymous
  match mutBlock c with
  | some m => findCommonPrefix (((m.getArg 1).getArgs.filter (·.isOfKind ``Lean.Parser.Command.declaration)).toList.map one)
  | none => one c

-- `open X in` is no part of the scope before the command: its prefixes are elaborated from that
-- state as a tiny input of their own
def scopeOf (src : String) (st : Frontend.State) (c : Syntax) : IO Command.Scope := do
  let plain := st.commandState.scopes.head!
  let mut s := { st with commandState.messages := {} }
  try
    for x in inPre c do
      let some t := ext src x | return plain
      let (_, s') ← step #[] (Parser.mkInputContext t "<in>") { s with parserState := {}, cmdPos := ⟨0⟩ } false
      if s'.commandState.messages.hasErrors then return plain
      s := s'
    return s.commandState.scopes.head!
  catch _ => return plain

-- per command, whether a name written in it resolves to a constant, field accesses excluded
def resolvers (src : String) (env : Environment) (sn : Array Frontend.State) (cmds : Array Syntax)
    (lay : Array Lay := #[]) : IO (Array (Name → Bool)) :=
  cmds.mapM fun c => do
    let some p := c.getPos? | return fun _ => false
    if !isDef c then return fun _ => false
    let some st := sn[ixOf sn p]? | return fun _ => false
    let st ← enter lay st
    let sc ← scopeOf src st c
    let ns := sc.currNamespace ++ declNs c
    let env := env.setMainModule st.commandState.env.mainModule
    return fun n => (ResolveName.resolveGlobalName env sc.opts ns sc.openDecls n).any (·.2.isEmpty)

-- from command i to the first error, to the end of the input or to the first state at `e` or past it,
-- the flag telling whether the input ended. Commands flagged in `lz` run sorried, and the state
-- before each of them is kept so its proof can be run for real later, alone.
partial def defer (lay : Array Lay) (ic : Parser.InputContext) (lz : Array Bool) (i : Nat)
    (st : Frontend.State) (acc : Array (Nat × Frontend.State)) (e : Option String.Pos.Raw := none) :
    IO (Bool × Frontend.State × Array (Nat × Frontend.State)) := do
  let z := lz.getD i false
  let (done, s) ← step lay ic st z
  let acc := if z then acc.push (i, st) else acc
  if done || s.commandState.messages.hasErrors || e.any (· ≤ s.parserState.pos) then return (done, s, acc)
  defer lay ic lz (i + 1) s acc e

-- the commands that fail when everything in `lz` is sorried
partial def audit (lay : Array Lay) (ic : Parser.InputContext) (lz : Array Bool) (i : Nat)
    (st : Frontend.State) (bad : Array Nat) : IO (Array Nat) := do
  let (done, s) ← step lay ic { st with commandState.messages := {} } (lz.getD i false)
  let bad := if s.commandState.messages.hasErrors then bad.push i else bad
  if done then return bad else audit lay ic lz (i + 1) s bad

partial def wantsFail : Syntax → Bool
  | .atom _ v => v == "fail_if_success" || v == "success_if_fail_with_msg"
  | .node _ _ a => a.any wantsFail
  | _ => false

partial def idents (s : Syntax) : Array Name :=
  if s.isIdent then #[s.getId] else s.getArgs.flatMap idents

-- `lemma` is Mathlib's `theorem`. Only a `by` block can be sorried.
partial def isProof (c : Syntax) : Bool :=
  if c.isOfKind ``Lean.Parser.Command.in then isProof (c.getArg 2)
  else
    ((match c.getKind with | .str _ "lemma" => true | _ => false) ||
     (c.isOfKind ``Lean.Parser.Command.declaration &&
      ((c.getArg 1).isOfKind ``Lean.Parser.Command.theorem ||
       (c.getArg 1).isOfKind ``Lean.Parser.Command.example))) &&
    (c.find? (·.isOfKind ``Lean.Parser.Term.byTactic)).isSome

-- constants the elaborator runs or unfolds instead of referencing: coercion instances are
-- inlined, match patterns expanded, macros and elaborators executed. Their users keep no trace.
def elabTime (env : Environment) (ci : ConstantInfo) : Bool :=
  hasMatchPatternAttribute env ci.name ||
  (ci.type.getForallBody.getAppFn.constName?.map (·.toString.startsWith "Coe")).getD false ||
  ci.type.getUsedConstants.any (`Lean).isPrefixOf

-- `own`: the command that added a constant. `full`: everything local a constant mentions, proof
-- and `implemented_by` target included; `use` is its inverse. `rev`: who depends on a constant's
-- meaning -- a theorem only through its statement, its proof is invisible to whoever uses it,
-- except for the theorems in `tv`: a definition mentions them in its value and may compute
-- through the proof. `et`: see `elabTime`. `wr`: for a name component, the commands writing an
-- identifier that has it -- all that a branch tried and dropped leaves behind. `nf`: the commands
-- that write a tactic passing only when another fails -- what that one tried is written nowhere.
structure Deps where
  own : Std.HashMap Name Nat
  added : Array (Array Name)
  rev : Std.HashMap Name (Array Name)
  full : Std.HashMap Name (Array Name)
  use : Std.HashMap Name (Array Name)
  et : Std.HashSet Name
  tv : Std.HashSet Name
  wr : Std.HashMap Name (Array Nat)
  nf : Array Nat

def deps (sn : Array Frontend.State) (env : Environment) (cm : Array Syntax) : Deps := Id.run do
  let cs := env.constants.map₂.toList
  let mut own : Std.HashMap Name Nat := {}
  let mut thm : Std.HashSet Name := {}
  for (n, ci) in cs do
    let mut lo := 0
    let mut hi := sn.size - 1
    while lo + 1 < hi do
      let m := (lo + hi) / 2
      if (sn[m]?.map (·.commandState.env.constants.map₂.contains n)).getD false then hi := m else lo := m
    own := own.insert n lo
    if ci matches .thmInfo _ then thm := thm.insert n
  let mut added : Array (Array Name) := Array.replicate (sn.size - 1) #[]
  let mut full : Std.HashMap Name (Array Name) := {}
  let mut use : Std.HashMap Name (Array Name) := {}
  let mut et : Std.HashSet Name := {}
  let mut tv : Std.HashSet Name := {}
  for (n, ci) in cs do
    added := added.modify (own.getD n 0) (·.push n)
    let mut f := ci.getUsedConstantsAsSet.toArray.filter own.contains
    if let some m := Compiler.getImplementedBy? env n then
      if own.contains m then f := f.push m
    full := full.insert n f
    for r in f do
      use := use.insert r ((use.getD r #[]).push n)
      if !thm.contains n && thm.contains r then tv := tv.insert r
    if elabTime env ci then et := et.insert n
  let mut rev : Std.HashMap Name (Array Name) := {}
  for (n, ci) in cs do
    let sem := match ci with
      | .thmInfo v => if tv.contains n then full.getD n #[] else v.type.getUsedConstants.filter own.contains
      | _ => full.getD n #[]
    for r in sem do rev := rev.insert r ((rev.getD r #[]).push n)
  let mut wr : Std.HashMap Name (Array Nat) := {}
  for j in [0:cm.size] do
    for x in idents cm[j]! do
      for c in x.components do
        wr := wr.alter c fun
          | some a => some (if a.back? == some j then a else a.push j)
          | none => some #[j]
  return { own, added, rev, full, use, et, tv, wr, nf := (Array.range cm.size).filter (wantsFail cm[·]!) }

def reach (g : Std.HashMap Name (Array Name)) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  for n in roots do seen := seen.insert n
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    for m in g.getD n #[] do
      if !seen.contains m then
        seen := seen.insert m
        todo := todo.push m
  return seen

-- the commands whose proofs can notice a mutant of command i: the statement or the baseline
-- proof term reaches what i defines, or the command writes an identifier that can name it -- some
-- component of the identifier is the last component of a constant the mutant reaches, as `open`
-- and field notation shorten names. `example`s leave no constant behind, so they always count, and
-- so does a command in `nf`, and everything after the first command that defines an
-- elaboration-time constant and is reached by the mutant, writes such an identifier or is in `nf`.
def tests (d : Deps) (i : Nat) : Array Bool := Id.run do
  let ks := d.added.getD i #[]
  let s := reach d.rev ks
  let mut cut := s.fold (fun c n => if d.et.contains n then min c (d.own.getD n 0) else c) d.added.size
  let ls := s.fold (fun a n => a.insert (n.componentsRev.headD .anonymous)) ({} : Std.HashSet Name)
  let mut w := Array.replicate d.added.size false
  for c in ls do
    for j in d.wr.getD c #[] do
      if i < j then
        w := w.set! j true
        if (d.added.getD j #[]).any d.et.contains then cut := min cut j
  for j in d.nf do
    if j < w.size then w := w.set! j true
    if (d.added.getD j #[]).any d.et.contains then cut := min cut j
  return d.added.mapIdx fun j ns =>
    j > i && (ks.isEmpty || ns.isEmpty || j > cut || w[j]! ||
      ns.any fun n => s.contains n || (d.full.getD n #[]).any s.contains)

def sufs : List Name → List Name
  | [] => []
  | c :: t => (c :: t).foldl (· ++ ·) .anonymous :: sufs t

-- a proof command is deferred when sorrying it leaves the same statements behind, no definition
-- computes through its proof, and whatever it stops defining (a `let rec` in the proof) is neither
-- mentioned nor named later
def lazies (lay : Array Lay) (ic : Parser.InputContext) (sn : Array Frontend.State)
    (fin : Frontend.State) (d : Deps) : IO (Array Bool) := do
  let fm := fin.commandState.env.constants.map₂
  let mut last : Std.HashMap Name Nat := {}
  for i in [0:fin.commands.size] do
    for x in idents fin.commands[i]! do last := last.insert x i
  let mut lz := #[]
  for i in [0:sn.size - 1] do
    let mut ok := false
    if let (some st, some nx) := (sn[i]?, sn[i + 1]?) then
      if isProof fin.commands[i]! then
        let (_, s) ← step lay ic st true
        let m := s.commandState.env.constants.map₂
        let ns := d.added.getD i #[]
        ok := !s.commandState.messages.hasErrors && s.parserState.pos == nx.parserState.pos &&
          (ns.isEmpty || ns.any m.contains) && !ns.any d.tv.contains &&
          ns.all fun n => match m.find? n, fm.find? n with
            | some a, some b => a.type == b.type
            | _, _ =>
              (d.use.getD n #[]).all (d.own.getD · 0 == i) &&
              (sufs n.components).all (last.getD · 0 ≤ i)
    lz := lz.push ok
  -- a command that reads proof terms (`#print axioms` under `#guard_msgs`) fails once its
  -- theorems are sorried: keep real whatever it names, with everything their proofs use
  let some st0 := sn[0]? | return lz
  repeat
    let bad ← audit lay ic lz 0 st0 #[]
    if bad.isEmpty then break
    let ids := bad.flatMap fun c => idents fin.commands[c]!
    let rs := d.own.toArray.filterMap fun (n, _) => if ids.any (·.isSuffixOf n) then some n else none
    let mut nl := lz
    for c in bad do nl := nl.setIfInBounds c false
    for n in reach d.full rs do nl := nl.setIfInBounds (d.own.getD n 0) false
    if nl == lz then nl := lz.mapIdx fun j b => b && j > bad.foldl max 0
    if nl == lz then throw <| IO.userError "baseline does not elaborate with deferred proofs"
    lz := nl
  return lz

-- one source of the splice: the target and what one killer has on top of it. `b` is where the first
-- command after the target starts, `n` the number of commands, `ts` what `tests` says per command
-- with a site
structure C where
  src : String
  ic : Parser.InputContext
  lay : Array Lay
  b : String.Pos.Raw := ⟨0⟩
  sn : Array Frontend.State := #[]
  tm : Array Nat := #[]
  n : Nat := 0
  lz : Array Bool := #[]
  ts : Std.HashMap Nat (Array Bool) := {}

def C.tests (c : C) (i j : Nat) : Bool := (c.ts.getD i #[]).getD j true

-- where the first command from file `i` on starts: the parser reads over blanks and comments after a
-- command, so a state between two files already stands in the one with the next command, also past a
-- file that has none
def C.at (c : C) (env : Environment) (i : Nat) : String.Pos.Raw :=
  match c.lay[i]? with
  | some l =>
    let s := Parser.whitespace.run c.ic { env, options := {} } (Parser.getTokenTable env)
      { Parser.mkParserState c.src with pos := l.s }
    if s.hasError then l.s else s.pos
  | none => ⟨0⟩

-- the first command of `c` past the start of file `i`; none without that file or when `#exit` ends
-- the source before it
def C.ix (c : C) (i : Nat) : Option Nat :=
  c.lay[i]?.bind fun l => c.sn.pop.findIdx? (l.s ≤ ·.parserState.pos)

-- `c` elaborated from file `i` on, the files before it taken from `o`, which starts with the same ones
def C.on (c o : C) (env : Environment) (i : Nat) : IO C := do
  let some k := o.ix i | throw <| IO.userError "empty baseline"
  let some st := o.sn[k]? | throw <| IO.userError "empty baseline"
  let (sn, tm) ← trail false c.lay c.ic { st with parserState.pos := c.at env i } (o.sn.take k) (o.tm.take k)
  return { c with sn, tm, b := c.at env 1 }

def baseline (g : List Src) (c : C) : IO Frontend.State := do
  let some fin := c.sn.back? | throw <| IO.userError "empty baseline"
  if fin.commandState.messages.hasErrors then
    IO.eprintln "baseline does not elaborate -- every mutant would be reported `killed`:"
    for m in fin.commandState.messages.toList do
      if m.severity == .error then
        let l := locate c.lay (c.ic.fileMap.ofPosition m.pos)
        IO.eprintln (← (l.elim m fun x => { m with fileName := srcPath g x.m, pos := x.p }).toString)
    throw <| IO.userError "refusing to run: fix the baseline first"
  return fin

-- Lean refuses a private name when the environment has the public one, in the splice also when no import
-- of the file leads to it; a public name after a private one is accepted. `(a, b)`: `b` failed on its
-- private name because `a` declared the public one before it. Files that share a main module have none:
-- there the public name is refused after the private one too
def clash (c : C) : IO (Option (String × String)) := do
  if c.lay.any (·.u) then return none
  for m in (c.sn.back?.elim [] (·.commandState.messages.toList)).filter (·.severity == .error) do
    if let _ :: x :: _ := (← m.data.toString).splitOn "a non-private declaration `" then
      let n := ((x.splitOn "`").headD "").toName
      let a := (c.sn.findIdx? (·.commandState.env.contains n)).bind fun i =>
        c.sn[i - 1]?.bind (locate c.lay ·.parserState.pos)
      if let (some a, some b) := (a, locate c.lay (c.ic.fileMap.ofPosition m.pos)) then return some (a.m, b.m)
  return none

-- `c` with a baseline that elaborates. A file with a private name goes before the one that clashes with
-- it, as if imported there; a pair that clashes both ways has no order and keeps the error of Lean
partial def fit (mk : List String → C) (g : List Src) (env : Environment) (c : C) : IO C := do
  if let some (a, b) ← clash c then
    let g := g.map fun x => if x.m == a then { x with i := b :: x.i } else x
    let d := mk (topo g (c.lay.toList.map (·.m)))
    if d.lay.size == c.lay.size then
      return ← fit mk g env (← d.on c env ((c.lay.findIdx? (·.m == a)).getD 0))
  return { c with n := (← baseline g c).commands.size }

-- an edit and the def it is in, none for an anonymous `instance`
structure Site extends Edit where
  d : Option String
  deriving Inhabited

def Site.nm (s : Site) : String := s.d.getD "?"

-- `rcs` is per command; a command without one treats every dotted callee as a receiver
def siteList (o : Opts) (src : String) (cmds : Array Syntax) (fEnd : String.Pos.Raw)
    (rcs : Array (Name → Bool)) : Array Site := Id.run do
  let mut sites : Array Site := #[]
  for i in [0:cmds.size] do
    let c := cmds[i]!
    if isDef c then
      if let some cp := c.getPos? then
        if cp ≤ fEnd then
          let r := rcs.getD i fun _ => false
          for m in members c do
            let nm := cName m
            if keepDef o (nm.getD "?") && !isSpec m then
              let bs := bodies m
              let ns := bs.flatMap inert
              for e in bs.flatMap (fun b => collect src r b ++ bodyVals src b) ++ sib r m bs do
                if keepOp o e.o && !ns.any (fun x => x.getPos?.any (· ≤ e.p) && x.getTailPos?.any (e.q ≤ ·)) then
                  sites := sites.push { toEdit := e, d := nm }
  return sites

partial def decl (c : Syntax) : Syntax :=
  if c.isOfKind ``Lean.Parser.Command.in then decl (c.getArg 2) else c.getArg 1

-- a `structure` also takes its type after `extends`
def isPred (d : Syntax) : Bool :=
  [``Lean.Parser.Command.definition, ``Lean.Parser.Command.abbrev, ``Lean.Parser.Command.instance,
    ``Lean.Parser.Command.structure, ``Lean.Parser.Command.inductive, ``Lean.Parser.Command.classInductive,
    ``Lean.Parser.Command.coinductive].contains d.getKind && (isSpec d ||
  (d.find? (·.isOfKind ``Lean.Parser.Command.extends)).any fun e =>
    ((e.getArg 2).find? (·.isOfKind ``Lean.Parser.Term.typeSpec)).any (endsProp <| ·.getArg 1))

-- every shard has the same ones, the first shard names them
def skipped (o : Opts) (cmds : Array Syntax) (fEnd : String.Pos.Raw) : IO Unit := do
  let ms := (cmds.filter (·.getPos?.any (· ≤ fEnd))).flatMap members
  let a := ms.filterMap fun m => if isPred (decl m) then (cName m).filter (keepDef o) else none
  if o.shardI == 0 && !a.isEmpty then
    let p := if a.size == 1 then "predicate, it gets" else "predicates, they get"
    IO.eprintln s!"skipped {a.size} {p} no mutants here: {", ".intercalate a.toList}"

partial def own : Syntax → Bool
  | .node _ _ a => a.all own
  | .atom i _ | .ident i .. => (i matches .original ..)
  | .missing => false

-- whether data in `t` was still open when a term was checked against it, types and instances aside
def holed (t : Expr) : MetaM Bool :=
  (t.collectMVars {}).result.anyM fun m => do
    let d ← m.getDecl
    return d.kind.isNatural && !(← instantiateMVars d.type).isSort

structure Span where
  p : String.Pos.Raw
  q : String.Pos.Raw
  k : Nat

def Span.has (x : Span) (p q : String.Pos.Raw) : Bool := x.p ≤ p && q ≤ x.q

-- the outermost proofs written in a command and the data around them. `k`: 0 data, 1 a proof of a fixed
-- statement, 2 a proof that may itself fix data its statement leaves open, like the `p` of `Nat.find`.
-- Syntax a macro made has the range of the macro call, which can hold data, so only the source's own counts
partial def spans (c : Option ContextInfo) (a : Array Span) : InfoTree → IO (Array Span)
  | .context i t => spans (i.mergeIntoOuter? c) a t
  | .hole _ => return a
  | .node i ts => do
    let k : Option Nat ← try match c, i with
        | some c, .ofTermInfo i => c.runMetaM i.lctx do
          if !(← Meta.isProof i.expr) then return some 0
          return some (if ← i.expectedType?.elim (pure true) holed then 2 else 1)
        | some c, .ofTacticInfo i => ContextInfo.runMetaM { c with mctx := i.mctxBefore } {} do
          if i.goalsBefore.isEmpty then return none
          return some (if ← i.goalsBefore.allM fun g => g.withContext do
            let t ← instantiateMVars (← g.getType)
            return !t.hasExprMVar && (← Meta.isProp t) then 1 else 0)
        | _, _ => pure none
      catch _ => pure (some 0)
    let mut a := a
    if let (some k, some p, some q) := (k, i.stx.getPos?, i.stx.getTailPos?) then
      if own i.stx then
        a := a.push { p, q, k }
        if k != 0 then return a
    ts.foldlM (spans (i.updateContext? c)) a

-- `es`, sites of command `i`, without those inside a proof. A proof of kind 2 fixes no data when the
-- command also elaborates with `sorry` in its place
def unproof (lay : Array Lay) (ic : Parser.InputContext) (src : String) (sn : Array Frontend.State) (i : Nat)
    (es : Array Site) : IO (Array Site) := do
  let some st := sn[i]? | return es
  try
    let (_, s) ← step lay ic { st with commandState.infoState := { enabled := true } } false
    if s.commandState.messages.hasErrors then return es
    let ss ← s.commandState.infoState.substituteLazy.get.trees.foldlM (spans none) #[]
    let hit (k : Nat) (e : Site) (x : Span) : Bool := x.k == k && x.has e.p e.q &&
      !ss.any fun y => y.k == 0 && x.has y.p y.q && y.has e.p e.q
    let es := es.filter fun e => !ss.any (hit 1 e)
    let (hs, r) := es.partition fun e => ss.any (hit 2 e)
    if hs.isEmpty then return es
    let xs := (ss.filter fun x => hs.any (hit 2 · x)).qsort fun x y => x.p < y.p || x.p == y.p && x.q > y.q
    let (t, z) := xs.foldl (init := ("", (⟨0⟩ : String.Pos.Raw))) fun (t, z) x =>
      if x.p < z then (t, z) else (t ++ String.Pos.Raw.extract src z x.p ++ "(sorry)", x.q)
    let ic := Parser.mkInputContext (t ++ String.Pos.Raw.extract src z src.rawEndPos) ic.fileName
    let (_, s) ← step lay ic st false
    return if s.commandState.messages.hasErrors then es else r
  catch _ => return es

def unproofs (lay : Array Lay) (ic : Parser.InputContext) (src : String) (sn : Array Frontend.State)
    (es : Array Site) : IO (Array Site) := do
  let ks := es.map fun e => (ixOf sn e.p, e)
  (ks.toList.map (·.1)).eraseDups.toArray.flatMapM fun i =>
    unproof lay ic src sn i (ks.filterMap fun (j, e) => if i == j then some e else none)

def pick (o : Opts) (all : Array Site) : Array Site × String := Id.run do
  let mut sites := sampleSites o.sample o.seed all
  let sampled := sites.size
  if o.shardN > 0 then
    let mut sh := #[]
    for i in [0:sites.size] do
      if i % o.shardN == o.shardI then sh := sh.push sites[i]!
    sites := sh
  let tag :=
    (if sampled != all.size then s!" (sample of {all.size}, seed {o.seed})" else "")
    ++ (if o.shardN > 0 then s!" (shard {o.shardI}/{o.shardN} of {sampled})" else "")
  return (sites, tag)

def noSites (o : Opts) : IO Unit := do
  if !(o.incl ++ o.excl ++ o.ops ++ o.noOps).isEmpty then
    throw <| IO.userError "no mutation sites -- did --include-def/--exclude-def/--ops/--no-ops filter everything out?"

def jobs : Nat := 4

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

def W.js (f : String → String) (w : W) : Json :=
  if w.n.isNone && w.m.isNone then .null
  else .mkObj [("name", toJson w.n), ("file", toJson (w.m.map f)), ("line", toJson w.l)]

def row (f : String → String) (src : String) (lay : Array Lay) (s : Site) (v : V) : Json :=
  let a := locate lay s.p
  let b := locate lay s.q
  let w := if v.k == .killed || v.k == .crashed then v.w.js f else .null
  .mkObj [("file", toJson (a.map (f ·.m))),
    ("line", toJson (a.map (·.p.line))), ("col", toJson (a.map (·.p.column))),
    ("endLine", toJson (b.map (·.p.line))), ("endCol", toJson (b.map (·.p.column))),
    ("def", toJson s.d), ("op", s.o),
    ("old", String.Pos.Raw.extract src s.p s.q), ("new", s.r), ("verdict", v.k.str), ("killer", w)]

-- everything but the verdicts: with `--json` stdout is for records only
def say (o : Opts) (s : String) : IO Unit := do
  let h ← if o.json then IO.getStderr else IO.getStdout
  h.putStr s
  h.flush

def put (h : IO.FS.Handle) (j : Json) : IO Unit := do
  h.putStr (j.compress ++ "\n")
  h.flush

-- the journal a worker writes and its supervisor reads. `b`: the baseline in ms, `t`: the sample
-- and shard tag of the summary, `n`: the number of sites, `z`: when the run started. `d`: the class
-- (`K.ix`) of every judged site. `f`: the sites in flight, each with the time its start was read
-- and its line as `crashed`. `u`: the suspects -- in flight together when the worker died, each is
-- judged again alone.
structure J where
  b : Nat := 0
  t : String := ""
  n : Nat := 0
  z : Nat := 0
  d : Std.HashMap Nat K := {}
  u : Std.HashSet Nat := {}
  f : Std.HashMap Nat (Nat × String) := {}

def J.add (s : J) (now : Nat) (l : String) : J := Id.run do
  let some j := (Json.parse l).toOption | return s
  let g (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
  let c (k : String) : String := ((j.getObjValAs? String k).toOption).getD ""
  if let some i := g "s" then return { s with f := s.f.insertIfNew i (now, c "c") }
  if let some i := g "d" then return { s with d := s.d.insert i (K.of ((g "v").getD 0)), f := s.f.erase i }
  if let some i := g "u" then return { s with u := s.u.insert i }
  if let some b := g "b" then
    return { s with b, t := c "t", n := (g "n").getD 0, z := (g "z").getD 0 }
  return s

def J.tal (s : J) : T := s.d.fold (init := {}) fun t _ k => t.add k

partial def drain (r : IO.FS.Handle) (s : J) (pe : String) (now : Nat) : IO (J × String) := do
  let l := pe ++ (← r.getLine)
  if l.endsWith "\n" then drain r (s.add now l) "" now else return (s, l)

def rend (o : Opts) (src : String) (lay : Array Lay) (s : Site) (v : V) : String :=
  if o.json then (row o.path src lay s v).compress
  else if v.k == .survived then s!"{s.nm}  -> {oneLine s.r}  survived"
  else s!"{s.nm}  {oneLine s.r}  {v.k.str}  {v.w.str}"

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

def tot (o : Opts) (tag : String) (t : T) : IO Unit :=
  say o s!"\n{t.str "  "}{tag}\n"

-- `w` workers pull sites off a shared counter, so lines come out as mutants finish and `[i/n]`
-- is the site, not the arrival order.
-- A supervised worker (`jn`) journals each site before and after it is judged, skips the sites
-- already done and judges the suspects first, one at a time; only an unsupervised run prints the summary.
def drive (o : Opts) (tag : String) (w : Nat) (src : String) (lay : Array Lay) (sites : Array Site)
    (jn : Option (IO.FS.Handle × J)) (judge : Site → IO V) : IO Unit := do
  let n := sites.size
  let js := jn.elim {} (·.2)
  let tal ← IO.mkRef js.tal
  let tStart ← if js.z == 0 then IO.monoMsNow else pure js.z
  let run (w : Nat) (ids : Array Nat) : IO Unit := do
    let next ← IO.mkRef 0
    let work : IO Unit := do
      repeat
        let x ← next.modifyGet fun k => (k, k + 1)
        let some i := ids[x]? | break
        let s := sites[i]!
        jn.forM fun (h, _) => put h (.mkObj [("s", i), ("c", rend o src lay s ⟨.crashed, {}⟩)])
        let v ← judge s
        let t ← tal.modifyGet fun t => let t := t.add v.k; (t, t)
        emit o n i t ((← IO.monoMsNow) - tStart) (rend o src lay s v)
        jn.forM fun (h, _) => put h (.mkObj [("d", i), ("v", v.k.ix)])
    let ts ← (List.range w).mapM fun _ => IO.asTask (prio := .dedicated) work
    for t in ts do IO.ofExcept (← IO.wait t)
  let (sus, rest) := ((Array.range n).filter (!js.d.contains ·)).partition js.u.contains
  run 1 sus
  run w rest
  if jn.isNone then tot o tag (← tal.get)

def argv : IO (Option (Array String)) := do
  let .ok true := (← (IO.Process.output { cmd := "sh", args := #["-c", ""] }).toBaseIO).map (·.exitCode == 0)
    | return none
  let some s := ((← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO).toOption).bind String.fromUTF8?
    | return none
  let xs := (s.splitOn "\x00").toArray.pop
  return if xs.size < 2 then none else some (xs.extract 1 xs.size)

-- the compiler's recursion on a large `match` nearly fills 8 MB and the interpreted tool on top of it
-- goes over; Lean has no `setrlimit`, so the elaborating process is `exec`ed by a shell that has it
def deep (a : Array String) (p : String) : IO IO.Process.SpawnArgs := do
  let c := "s=$(ulimit -S -s); export MUTATE_S=$s; [ $s = unlimited ] || [ $s -ge 262144 ] || " ++
    "ulimit -S -s 262144 2>/dev/null || ulimit -S -s $(ulimit -H -s) 2>/dev/null; exec \"$0\" \"$@\""
  return { cmd := "sh", args := #["-c", c, (← IO.appPath).toString] ++ a, env := #[("MUTATE_J", some p)] }

-- `--disk`: the child owns the target and restores it, so a signal sent to us alone is passed on by
-- `kill`; `Child.kill` would leave the mutant in the file
def relay (a : Array String) : IO UInt32 := do
  let ss ← [(1 : Int32), 2, 15].mapM fun n => do
    let s ← Std.Internal.UV.Signal.mk n true
    return (n, ← s.next)
  let ch ← IO.Process.spawn (← deep a "")
  for (n, x) in ss do
    discard <| IO.mapTask (prio := .dedicated) (t := x.result?) fun _ =>
      discard (IO.Process.output { cmd := "sh", args := #["-c", s!"kill -{n} {ch.pid}"] }).toBaseIO
  ch.wait

partial def sup (o : Opts) (p : String) (r w : IO.FS.Handle) (a : Array String) (s : J) (pe : String) :
    IO UInt32 := do
  let ch ← IO.Process.spawn { ← deep a p with stdin := .piped, setsid := true }
  let m := s.d.size + s.u.size
  let rec poll (s : J) (pe : String) : IO (J × String × UInt32 × Array Nat) := do
    IO.sleep 200
    let x ← ch.tryWait
    let (s, pe) ← drain r s pe (← IO.monoMsNow)
    if let some c := x then return (s, pe, c, #[])
    let t ← IO.monoMsNow
    let h := ((s.f.toArray.filter fun (_, b, _) => t - b > lim s.b).map (·.1)).qsort (· < ·)
    if h.isEmpty then return ← poll s pe
    ch.kill
    let c ← ch.wait
    let (s, pe) ← drain r s pe t
    return (s, pe, c, h)
  let (s, pe, c, h) ← poll s pe
  let fl := s.f.keysArray.qsort (· < ·)
  if h.isEmpty && fl.isEmpty && c != 0 then return c
  if pe != "" then
    w.putStr "\n"
    w.flush
  let bad := if !h.isEmpty then h.filter s.f.contains else if fl.size == 1 then fl else #[]
  let mut s := s
  for i in bad do
    let some (_, c) := s.f[i]? | continue
    s := { s with d := s.d.insert i .crashed, f := s.f.erase i }
    emit o s.n i s.tal ((← IO.monoMsNow) - s.z) c
    put w (.mkObj [("d", i), ("v", K.crashed.ix)])
  if h.isEmpty && fl.size > 1 then
    for i in fl do
      put w (.mkObj [("u", i)])
      s := { s with u := s.u.insert i }
  if s.z != 0 && s.d.size == s.n then
    tot o s.t s.tal
    return 0
  if s.d.size + s.u.size == m then
    throw <| IO.userError "the worker made no progress"
  sup o p r w a { s with f := {} } pe

def supervise (o : Opts) (a : Array String) : IO UInt32 := do
  let (r, p) ← IO.FS.createTempFile
  let w ← IO.FS.Handle.mk p .append
  try sup o p.toString r w a {} ""
  finally discard (IO.FS.removeFile p).toBaseIO

-- `mu` orders every write of the target and every `lake` spawn against the signal handler, which
-- exits the process while still holding it: nothing is written or started after the handler ran.
-- `k` kills the `lake` group in flight, set and cleared under `mu` so it never names a reaped pid
structure G where
  mu : Std.BaseMutex
  k : IO.Ref (Option (IO Unit))

def G.lock (g : G) (a : IO α) : IO α := do
  g.mu.lock
  try a finally g.mu.unlock

-- repeating, so that a second signal is swallowed while the first is handled instead of killing
-- the process before the target is back
def trap (g : G) (path : String) (raw : String) : IO Unit :=
  for (n, c) in [((1 : Int32), (129 : UInt8)), (2, 130), (15, 143)] do
    let s ← Std.Internal.UV.Signal.mk n true
    discard <| IO.mapTask (prio := .dedicated) (t := (← s.next).result?) fun _ => g.lock do
      discard (do (← g.k.get).forM id : IO Unit).toBaseIO
      discard (IO.FS.writeFile path raw).toBaseIO
      (IO.Process.forceExit c : IO Unit)

-- `e` is the monotonic time past which the group is killed, `setsid` makes `kill` reach the `lean`
-- that lake started; the output of a killed build is dropped, its readers may never see an EOF;
-- `MUTATE_S` is the stack limit the tool was started with, the build must not see the raised one
partial def lakeBuild (g : G) (m : String) (e : Option Nat) : IO (UInt32 × String) := do
  let (x, a) := if (← IO.getEnv "MUTATE_S").isSome
    then ("sh", #["-c", "ulimit -S -s $MUTATE_S; exec lake build \"$0\"", m]) else ("lake", #["build", m])
  let c ← g.lock do
    let c ← IO.Process.spawn
      { cmd := x, args := a, stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
    g.k.set (some c.kill)
    return c
  let o ← IO.asTask c.stdout.readToEnd .dedicated
  let r ← IO.asTask c.stderr.readToEnd .dedicated
  let rec poll : IO (UInt32 × Bool) := do
    let t ← IO.monoMsNow
    let d ← g.lock do
      let d ← match ← c.tryWait with
        | some x => pure (some (x, false))
        | none =>
          if e.any (· < t) then
            c.kill
            pure (some (← c.wait, true))
          else pure none
      if d.isSome then g.k.set none
      return d
    if let some d := d then return d
    IO.sleep 10
    poll
  let (x, k) ← poll
  if k then return (x, "")
  return (x, (← IO.ofExcept o.get) ++ (← IO.ofExcept r.get))

-- position of the first `error: <file>:<line>:<col>: ...` in a lake log
def errPos (log : String) : Option Position :=
  (log.splitOn "\n").findSome? fun l =>
    if !l.startsWith "error: " then none
    else match (l.drop 7).toString.splitOn ":" with
      | _ :: a :: b :: _ :: _ =>
        match a.toNat?, b.toNat? with
        | some x, some y => some ⟨x, y⟩
        | _, _ => none
      | _ => none

-- one `lake build` per module in import order, stopping at the first failure: lake has no job
-- limit, and a parallel rebuild of a large reverse-import closure can exhaust memory; `l` ms
-- is the budget of all of them together
def buildAll (g : G) (ord : List String) (l : Option Nat) : IO (Option (String × String)) := do
  let e ← l.mapM fun l => return (← IO.monoMsNow) + l
  for m in ord do
    let (c, log) ← lakeBuild g m e
    if c != 0 then return some (m, log)
  return none

-- every module on the path elaborates against its own imports, unlike the spliced in-process mode;
-- the appended declaration makes the first full build rebuild the importers too, which gives the
-- time limit of a mutant a real rebuild to start from
unsafe def runDisk (o : Opts) (t : String) (ord : List String) : IO Unit := do
  let path := o.path t
  let raw ← IO.FS.readFile path
  let orig := raw.crlfToLf
  let g : G := { mu := ← Std.BaseMutex.new, k := ← IO.mkRef none }
  trap g path raw
  if let some (m, log) ← buildAll g ord none then
    IO.eprintln log
    throw <| IO.userError s!"refusing to run: the baseline does not build ({m})"
  let ic := Parser.mkInputContext orig path
  let (hdr, env, mpst) ← imp ic
  let (sn, _) ← boot ic env mpst true (c := true)
  let some fin := sn.back? | throw <| IO.userError "empty baseline"
  let cmds := fin.commands
  let rcs ← resolvers orig fin.commandState.env sn cmds
  skipped o cmds orig.rawEndPos
  let all ← unproofs #[] ic orig sn (siteList o orig cmds orig.rawEndPos rcs)
  if all.isEmpty then noSites o
  let (sites, tag) := pick o all
  if o.verbose then
    say o s!"{sites.size} AST sites in def bodies{tag}\n\n"
  if sites.isEmpty then return ← tot o tag {}
  let lay : Array Lay := #[{ m := t, s := ⟨0⟩, h := ⟨0⟩, f := ic.fileMap }]
  try
    let t0 ← IO.monoMsNow
    g.lock <| IO.FS.writeFile path (orig ++ s!"\n{if hdr.raw[0].isNone then "" else "public "}def «mutate probe» : Unit := ()\n")
    if let some (m, log) ← buildAll g ord none then
      IO.eprintln log
      throw <| IO.userError s!"refusing to run: the baseline with a declaration appended does not build ({m})"
    let baseMs := (← IO.monoMsNow) - t0
    if o.verbose then
      say o s!"baseline builds {ord.length} modules in {baseMs}ms ({sites.size} mutants ~ {(baseMs * sites.size) / 60000}min serial)\n\n"
    drive o tag 1 orig lay sites none fun { p, q, r, .. } => do
      let msrc := String.Pos.Raw.extract orig ⟨0⟩ p ++ r ++ String.Pos.Raw.extract orig q orig.rawEndPos
      g.lock <| IO.FS.writeFile path msrc
      let some (m, log) ← buildAll g ord (some (lim baseMs)) | return ⟨.survived, {}⟩
      let some ps := errPos log | return ⟨.crashed, { m }⟩
      if m != t then return ⟨.killed, { m, l := ps.line }⟩
      let e := unshift p q r ((Parser.mkInputContext msrc path).fileMap.ofPosition ps)
      return whoAt cmds p e (locate lay e)
  finally
    g.lock <| IO.FS.writeFile path raw
    discard <| buildAll g ord none

unsafe def run (o : Opts) (jf : Option String) : IO Unit := do
  let jr ← jf.mapM fun p => do
    let (s, _) ← drain (← IO.FS.Handle.mk p .read) {} "" 0
    return (← IO.FS.Handle.mk p .append, s)
  let files := o.files
  if files.isEmpty then
    throw <| IO.userError
      "usage: Mutate.lean [-v] [--json] [--disk] [--include-def P,..] [--exclude-def P,..] [--ops O,..] [--no-ops O,..] [--sample N] [--seed S] [--shard I/N] <target> [killer...]"
  for f in files do
    let fp := modPath (modOf f)
    if !(← System.FilePath.pathExists fp) then
      throw <| IO.userError s!"no such file: {fp}"
  for t in o.ops ++ o.noOps do
    if !opTags.contains t then
      throw <| IO.userError s!"unknown op {t}; known: {String.intercalate "," opTags}"
  let sr ← srcRoots
  let seeds ← files.mapM (modName sr)
  let t := seeds.head!
  let (_, g) ← seeds.foldlM (fun st m => gather sr m st)
    (([], []) : List String × List Src)
  let o := { o with path := srcPath g }
  if o.disk then
    let inSet := (reachT g t ++ seeds).foldl (fun a m => if a.contains m then a else a ++ [m]) []
    runDisk o t (killerOrd g t inSet (seeds.drop 1))
    return
  let inSet := reachT g t
  let si := inSet.filterMap fun m => g.find? (·.m == m)
  let isMod := si.any (·.k)
  let hdr (ms : List String) : String :=
    let ls := (si.filter (ms.contains ·.m)).foldl (fun a x => x.im.foldl (fun a i =>
      if i.module == `Init || inSet.contains i.module.toString then a else
      let l := (if isMod && i.isExported then "public " else "") ++ (if isMod && i.isMeta then "meta " else "") ++
        "import " ++ (if isMod && i.importAll then "all " else "") ++ i.module.toString ++ "\n"
      if a.contains l then a else a ++ [l]) a) ([] : List String)
    (if isMod then "module\n\n" else "") ++ String.join ls
  -- info trees and linters cost time; they go only when nothing can turn a warning into a
  -- verdict, i.e. the source neither guards messages nor makes warnings errors
  let fast := si.all fun x => !hasSub "#guard_msgs" x.b && !hasSub "warningAsError" x.b
  -- a module that `import all`s a spliced one reaches its private names: only one shared main module has them
  let one := si.any (·.im.any fun i => i.importAll && inSet.contains i.module.toString)
  -- files that do not import each other must not see each other's names: a source per killer
  -- that no other killer imports
  let part (ms : List String) := t :: (topo g ms).filter (· != t)
  let ks := (seeds.drop 1).filter inSet.contains
  let top := ks.filter fun k => !ks.any fun x => x != k && (below g x).contains k
  let ps := if one then [part inSet] else (top.map fun k => part (inSet.filter (below g k).contains)).eraseDups
  let ps := if ps.isEmpty then [[t]] else ps.mergeSort (·.length ≤ ·.length)
  -- a header is filled up with newlines to the length of the longest one: a position in the target is the
  -- same in every source
  let hl := ps.foldl (fun n ms => max n (hdr ms).utf8ByteSize) 0
  let hdr (ms : List String) : String := (hdr ms).pushn '\n' (hl - (hdr ms).utf8ByteSize)
  let fEnd : String.Pos.Raw := ⟨hl + (si.find? (·.m == t)).elim 0 (·.b.utf8ByteSize)⟩
  let name := files.head!
  let mk (w : Std.HashMap String (Nat × Nat × TokenTable × Option (IO.Ref (NameMap NonScalar)))) (ms : List String) : C :=
    let so := ms.filterMap fun m => g.find? (·.m == m)
    let bs := so.map (·.b)
    let src := hdr ms ++ "\n".intercalate bs
    let (lay, _) := (so.zip bs).foldl (fun (a, s) (x, b) =>
      let (j, i, t, r) := w.getD x.m (0, 0, {}, none)
      (a.push { m := x.m, s := ⟨s⟩, h := x.h, f := x.f, o := opts0 fast, u := one, k := x.k, j, i, t, r }, s + b.utf8ByteSize + 1))
      ((#[] : Array Lay), hl)
    { src, ic := Parser.mkInputContext src name, lay }
  let es ← (ps.map hdr).eraseDups.mapM fun h => do
    let qs := ps.filter (hdr · == h)
    return (qs, (← imp (mk {} qs.head!).ic (isMod && !si.all (·.k))).2)
  let t0 ← IO.monoMsNow
  let mut gs := #[]
  for (qs, env, mpst) in es do
    -- an import registers its extensions for the whole process, also after another environment was made
    -- without a slot for them, and the elaborator goes over all registered ones
    let env ← sized% env
    let mk := mk (← tables env si)
    let c0 := mk qs.head!
    let (sn, tm) ← boot c0.ic env mpst fast c0.lay
    let c0 ← fit mk g env { c0 with sn, tm, b := c0.at env 1 }
    let mut cs := #[c0]
    if (c0.ix 1).isSome then
      for ms in qs.tail do cs := cs.push (← fit mk g env (← (mk ms).on c0 env 1))
    gs := gs.push cs
  let baseMs := (← IO.monoMsNow) - t0
  let some h := gs[0]?.bind (·[0]?) | throw <| IO.userError "empty baseline"
  let fin ← baseline si h
  -- the environment where the target ends: what is a namespace in it must not depend on a killer
  let et := (((h.ix 1).bind (h.sn[·]?)).getD fin).commandState.env
  let rcs ← resolvers h.src et h.sn fin.commands h.lay
  if jr.all (·.2.z == 0) then skipped o fin.commands fEnd
  let all ← unproofs h.lay h.ic h.src h.sn (siteList o h.src fin.commands fEnd rcs)
  if all.isEmpty then noSites o
  let (sites, tag) := pick o all
  if o.verbose then say o s!"{if jr.any (·.2.z != 0) then "\n" else ""}{sites.size} AST sites in def bodies{tag}\n\n"
  let rs ← gs.mapM fun cs => do
    let cs ← cs.mapM fun c => do
      let some fin := c.sn.back? | throw <| IO.userError "empty baseline"
      if !aligned c.sn fin.commands then
        throw <| IO.userError "baseline commands do not line up with their states"
      let d := deps c.sn fin.commandState.env fin.commands
      let lz ← lazies c.lay c.ic c.sn fin d
      let mut ts : Std.HashMap Nat (Array Bool) := {}
      for s in sites do
        let i := ixOf c.sn s.p
        if !ts.contains i then ts := ts.insert i (tests d i)
      return { c with lz, ts }
    let some h := cs[0]? | throw <| IO.userError "empty baseline"
    -- the target is elaborated once for these sources, so a proof of it is sorried only if all allow it
    let k := h.ix 1
    return (cs, k, k.elim h.lz fun k => (Array.range k).map fun j => cs.all (·.lz.getD j false))
  if o.verbose then
    let n := rs.foldl (fun n (cs, k, lz) =>
      k.elim n (fun k => cs.foldl (fun n c => n + (c.lz.extract k c.lz.size).count true) n) + lz.count true) 0
    say o s!"baseline elaborates in {baseMs}ms, {n} proofs deferred\n\n"
  -- text the parser cannot take into the mutated command is reported with the command after it
  let verdict (sn : Array Frontend.State) (i : Nat) (lay : Array Lay) (ic2 : Parser.InputContext) (p q : String.Pos.Raw) (r : String)
      (fs : Frontend.State) : V :=
    let x := (fs.commandState.messages.toList.find? (·.severity == .error)).map (ic2.fileMap.ofPosition ·.pos)
    let y := x.map (unshift p q r)
    let b := fs.commands.size == i + 1 || y.any fun y => sn[i + 1]?.any (y < ·.parserState.pos)
    let w := who (if b then fs.commands[i]? else fs.commands.back?) (x.getD ⟨0⟩) (y.bind (locate lay))
    ⟨if b then .stillborn else .killed, w⟩
  let jn ← jr.mapM fun (h, s) => do
    let z ← if s.z == 0 then IO.monoMsNow else pure s.z
    put h (.mkObj [("b", baseMs), ("t", tag), ("n", sites.size), ("z", z)])
    return (h, { s with z })
  drive o tag jobs h.src h.lay sites jn fun { p, q, r, .. } => do
    let mu (c : C) :=
      let msrc := String.Pos.Raw.extract c.src ⟨0⟩ p ++ r ++ String.Pos.Raw.extract c.src q c.src.rawEndPos
      let b : String.Pos.Raw := ⟨c.b.byteIdx + r.utf8ByteSize - (q.byteIdx - p.byteIdx)⟩
      (c, Parser.mkInputContext msrc name, moved c.lay p q r, b)
    -- `z` defers proofs; `none`: the mutant splits into other commands, which makes the deferral
    -- map meaningless
    let judge (z : Bool) : IO (Option V) := do
      let mut ps := #[]
      for (cs, k, lz) in rs do
        let ms := cs.map mu
        let some (h, ic0, l0, _) := ms[0]? | return some ⟨.crashed, {}⟩
        let i := ixOf h.sn p
        let some st := h.sn[i]? | return some ⟨.crashed, {}⟩
        let v (c : C) (ic2 : Parser.InputContext) := verdict h.sn i c.lay ic2 p q r
        let e := k.bind fun _ => l0[1]?.map (·.s)
        let (done, s, sts) ← defer l0 ic0 (if z then lz.setIfInBounds i false else #[]) i st #[] e
        if s.commandState.messages.hasErrors then return some (v h ic0 s)
        if z && s.commands.size != (if done then h.n else k.getD 0) then return none
        ps := ps ++ (sts.filter fun (j, _) => cs.any (·.tests i j)).map fun (j, s) =>
          (h.tm.getD j 0, v h ic0, ic0, l0, s)
        if !done then
          for (c, ic2, l2, b) in ms do
            let (_, s', sts) ← defer l2 ic2 (if z then c.lz else #[]) (k.getD 0) { s with parserState.pos := b } #[]
            if s'.commandState.messages.hasErrors then return some (v c ic2 s')
            if z && s'.commands.size != c.n then return none
            ps := ps ++ (sts.filter fun (j, _) => c.tests i j).map fun (j, s) => (c.tm.getD j 0, v c ic2, ic2, l2, s)
      for (_, v, ic2, l2, s) in ps.toList.mergeSort (·.1 ≤ ·.1) do
        let (_, s') ← step l2 ic2 s false
        if s'.commandState.messages.hasErrors then return some (v s')
      return some ⟨.survived, {}⟩
    if let some v ← judge true then return v
    return (← judge false).getD ⟨.crashed, {}⟩

unsafe def main (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseArgs args {})
  let e ← IO.getEnv "MUTATE_J"
  if e.isNone then
    if let some a ← argv then
      let c ← if o.disk then relay a else supervise o a
      if c != 0 then IO.Process.exit c.toUInt8
      return
  let jf := if o.disk then none else e
  let some p := jf | run o none
  -- the supervisor never writes to our stdin: it reads EOF exactly when the supervisor is gone,
  -- even killed, and then nothing may be left running (a mutant can hold every thread forever).
  -- `exit` flushes every stdio stream and would wait for the reader's lock: wake the reader first
  discard <| IO.asTask (prio := .dedicated) do
    if (← (← IO.getStdin).getLine) == "" then
      discard (IO.FS.removeFile p).toBaseIO
      (IO.Process.exit 1 : IO Unit)
  let r ← (run o jf).toBaseIO
  if let .error e := r then discard (IO.eprintln s!"uncaught exception: {e}").toBaseIO
  discard <| (do
    let k ← IO.FS.Handle.mk "/proc/self/fd/0" .write
    k.putStr "\n"
    k.flush : IO Unit).toBaseIO
  IO.Process.exit (if r.toBool then 0 else 1)
