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

-- every mutation site carries an op tag so `--ops`/`--no-ops` can select classes
def opTags : List String :=
  (swaps.map (·.2.1)) ++ ["lit","ident","flip","args","operands","body","odl","mnr","cbr","cbe","unary"]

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

partial def collect (src : String) (rc : Name → Bool) (s : Syntax) :
    Array (String × String.Pos.Raw × String.Pos.Raw × String) := Id.run do
  let mut acc := #[]
  for a in s.getArgs do acc := acc ++ collect src rc a
  if let some (_, tag, rs) := swaps.find? (·.1 == s.getKind) then
    if s.getArgs.size > 1 then
      if let (some p, some q) := (s.getArgs[1]!.getPos?, s.getArgs[1]!.getTailPos?) then
        for r in rs do acc := acc.push (tag, p, q, r)
  else if let some n := s.isNatLit? then
    if let (some p, some q) := (s.getPos?, s.getTailPos?) then
      acc := acc.push ("lit", p, q, toString (n + 1))
  else if s.isIdent then
    if let some (_, r) := identSwaps.find? (·.1 == s.getId) then
      if let (some p, some q) := (s.getPos?, s.getTailPos?) then
        acc := acc.push ("ident", p, q, r)
  else if s.isOfKind ``Lean.Parser.Term.app then
    let fn := s.getArg 0
    let args := (s.getArg 1).getArgs
    if fn.isIdent && fn.getId == `flip && args.size ≥ 1 then
      if let (some p, some pa, some qa) := (fn.getPos?, args[0]!.getPos?, args[0]!.getTailPos?) then
        acc := acc.push ("flip", p, qa, String.Pos.Raw.extract src pa qa)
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
            acc := acc.push ("args", pa, qb, tb ++ " " ++ ta)
  -- parens: `x - y - z` is `(x - y) - z`, a bare swap would print `z - x - y`
  if nonComm.contains s.getKind && s.getArgs.size > 2 then
    let a := s.getArg 0; let o := s.getArg 1; let b := s.getArg 2
    if let (some pa, some qb, some t, some wa, some wb) :=
        (a.getPos?, b.getTailPos?, ext src o, wrap src a, wrap src b) then
      if wa != wb then
        acc := acc.push ("operands", pa, qb, wb ++ " " ++ t ++ " " ++ wa)
  let k := s.getKind
  let n := s.getArgs.size
  if let (some p, some q) := (s.getPos?, s.getTailPos?) then
    if odlK.contains k && n > 2 then
      if let (some a, some b) := (wrap src (s.getArg 0), wrap src (s.getArg 2)) then
        acc := acc.push ("odl", p, q, a)
        if a != b then acc := acc.push ("odl", p, q, b)
    if unK.contains k && n == 2 then
      if let some a := wrap src (s.getArg 1) then acc := acc.push ("unary", p, q, a)
    -- `if c then x else x`: both extractions are equivalent mutants, i.e. guaranteed survivors
    if (k == `termIfThenElse || k == `termDepIfThenElse) && n > 5 then
      if let (some a, some b) := (wrap src (s.getArg (n - 3)), wrap src (s.getArg (n - 1))) then
        if a != b then acc := acc.push ("cbe", p, q, a) |>.push ("cbe", p, q, b)
    if s.isOfKind ``Lean.Parser.Term.app then
      if let some r := recv src rc (s.getArg 0) then acc := acc.push ("mnr", p, q, r)
    if s.isOfKind ``Lean.Parser.Term.pipeProj then
      if let some r := wrap src (s.getArg 0) then acc := acc.push ("mnr", p, q, r)
  -- next arm only: all-pairs is quadratic, a 139-arm decoder alone yields 19k mutants
  if s.isOfKind ``Lean.Parser.Term.matchAlts then
    let rs := (s.getArg 0).getArgs.map (·.getArg 3)
    if rs.size > 1 then
      for i in [0:rs.size] do
        let a := rs[i]!; let b := rs[(i + 1) % rs.size]!
        if let (some p, some q, some ta, some tb, some wb) :=
            (a.getPos?, a.getTailPos?, ext src a, ext src b, wrap src b) then
          if ta != tb then acc := acc.push ("cbr", p, q, wb)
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

def vals : List String := ["default","0","1","true","false"]

-- whole-body -> constant; ill-typed swaps become stillborn, never fatal
def bodyVals (src : String) (b : Syntax) : Array (String × String.Pos.Raw × String.Pos.Raw × String) := Id.run do
  let mut acc := #[]
  if b.isOfKind ``Lean.Parser.Command.declValSimple then
    let t := b.getArg 1
    if let (some p, some q) := (t.getPos?, t.getTailPos?) then
      let orig := String.Pos.Raw.extract src p q
      for c in vals do if c != orig then acc := acc.push ("body", p, q, c)
  else if b.isOfKind ``Lean.Parser.Command.declValEqns then
    if let (some p, some q) := (b.getPos?, b.getTailPos?) then
      for c in vals do acc := acc.push ("body", p, q, ":= " ++ c)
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
def cName (c : Syntax) : String :=
  match c.find? (·.isOfKind ``Lean.Parser.Command.declId) with
  | some d => (d.getArg 0).getId.toString | none => "?"

partial def parseAll (ic : InputContext) (pm : ParserModuleContext)
    (st : ModuleParserState) (ms : MessageLog) (acc : Array Syntax) : Array Syntax :=
  let (c, st', ms') := parseCommand ic pm st ms
  if c.isOfKind ``Lean.Parser.Command.eoi then acc else parseAll ic pm st' ms' (acc.push c)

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

-- the command that fails: its name, and the module and line of its first error
structure W where
  n : Option String := none
  m : Option String := none
  l : Option Nat := none

inductive V where
  | killed (w : W)
  | survived
  | stillborn (w : W)
  | crashed (w : W)

def W.str : W → String
  | { n := some n, .. } => n
  | { m := some m, l := some l, .. } => s!"{m}:{l}"
  | { m := some m, .. } => m
  | _ => "?"

def who (c : Option Syntax) (x : String.Pos.Raw) (loc : Option (String × Position)) : W :=
  { n := (c.map fun c => cName (memberAt c x)).filter (· != "?"), m := loc.map (·.1), l := loc.map (·.2.line) }

-- `p` is the mutation site, `e` the first error, both in the original text
def whoAt (cmds : Array Syntax) (p e : String.Pos.Raw) (loc : Option (String × Position)) : V :=
  let k := spanAt cmds e
  let w := who (k.map (cmds[·]!)) e loc
  if k.isSome && spanAt cmds p == k then .stillborn w else .killed w

-- where a position of the mutated text sat in the original, `[p, q)` having become `r`
def unshift (p q : String.Pos.Raw) (r : String) (e : String.Pos.Raw) : String.Pos.Raw :=
  if e.byteIdx < p.byteIdx then e
  else if e.byteIdx < p.byteIdx + r.utf8ByteSize then p
  else ⟨e.byteIdx + q.byteIdx - p.byteIdx - r.utf8ByteSize⟩

-- a spliced module: where its body starts in the splice (`s`) and in its own file (`h`), the
-- options its first command starts with (`o`)
structure Lay where
  m : String
  s : String.Pos.Raw
  h : String.Pos.Raw
  f : FileMap
  o : Options := {}

def locate (lay : Array Lay) (o : String.Pos.Raw) : Option (String × Position) :=
  (lay.findRev? (·.s ≤ o)).map fun l => (l.m, l.f.toPosition ⟨l.h.byteIdx + o.byteIdx - l.s.byteIdx⟩)

-- the layout of a mutant that replaced `[p, q)` with `r`
def moved (lay : Array Lay) (p q : String.Pos.Raw) (r : String) : Array Lay :=
  lay.map fun l =>
    if q ≤ l.s then { l with s := ⟨l.s.byteIdx + r.utf8ByteSize - (q.byteIdx - p.byteIdx)⟩ } else l

-- A state about to elaborate the first command of a spliced module restarts as that module: its
-- own private names, no namespace, open declaration, variable or section, the options it began
-- with, nothing `local` or `scoped` of the modules before it. Every module runs one frame above
-- the bottom one of each scoped extension, which then holds only what is global.
-- The numeric component keeps `privateToUserName` from stripping the module off a private name: the
-- environment refuses two private declarations of one user name, as it would in one module.
def enter (lay : Array Lay) (st : Frontend.State) : IO Frontend.State := do
  let some l := lay.findRev? (·.s ≤ st.parserState.pos) | return st
  let n := Name.mkNum l.m.toName 1
  let cs := st.commandState
  if cs.env.mainModule == n then return st
  let env := (← scopedEnvExtensionsRef.get).foldl
    (fun e x => x.pushScope (cs.scopes.foldl (fun e _ => x.popScope e) e)) (cs.env.setMainModule n)
  return { st with commandState := { cs with
    env, scopes := [{ header := "", opts := l.o }], maxRecDepth := maxRecDepth.get l.o } }

def modOf (p : String) : String :=
  ((p.replace "./" "").replace ".lean" "").replace "/" "."

def modPath (m : String) : String :=
  m.replace "." "/" ++ ".lean"

def readSrc (p : String) : IO String := return (← IO.FS.readFile p).crlfToLf

partial def gather (m : String)
    (st : List String × List (String × String × List String)) :
    IO (List String × List (String × String × List String)) := do
  if st.1.contains m then return st
  let path := modPath m
  if !(← System.FilePath.pathExists path) then return (m :: st.1, st.2)
  let s ← readSrc path
  let (hdr, _, _) ← Parser.parseHeader (Parser.mkInputContext s path)
  let he := hdr.raw.getTailPos?.getD ⟨0⟩
  let body := String.Pos.Raw.extract s he s.rawEndPos
  let imps := ((headerToImports hdr).toList.map (·.module.toString)).filter (· != "Init")
  let mut st := (m :: st.1, (m, body, imps) :: st.2)
  for i in imps do st ← gather i st
  return st

def reachT (g : List (String × String × List String)) (t : String) : List String := Id.run do
  let mut r := [t]
  for _ in [0:g.length + 1] do
    for e in g do
      if !r.contains e.1 && e.2.2.any (fun i => r.contains i) then r := e.1 :: r
  return r

def topo (g : List (String × String × List String)) (ns : List String) : List String := Id.run do
  let mut out : List String := []
  for _ in [0:ns.length + 1] do
    for e in g do
      if ns.contains e.1 && !out.contains e.1 &&
         (e.2.2.filter (fun i => ns.contains i)).all (fun i => out.contains i) then
        out := out ++ [e.1]
  return out

def below (g : List (String × String × List String)) (k : String) : List String := Id.run do
  let mut r := [k]
  for _ in [0:g.length + 1] do
    for e in g do
      if r.contains e.1 then
        for i in e.2.2 do
          if !r.contains i then r := i :: r
  return r

-- killer by killer, shortest path first: a mutant dies at its cheapest killer before the
-- modules only a more expensive one needs are rebuilt
def killerOrd (g : List (String × String × List String)) (t : String) (inSet ks : List String) :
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

-- "I/N": shard I of N. 0/1 means "everything", i.e. the same as not sharding.
def withShard (o : Opts) (spec : String) : Opts :=
  match spec.splitOn "/" with
  | [i, n] => { o with shardI := i.toNat!, shardN := n.toNat! }
  | _ => o

partial def parseArgs (as : List String) (o : Opts) : Opts :=
  match as with
  | [] => o
  | a :: t =>
    if a == "-v" || a == "--verbose" then parseArgs t { o with verbose := true }
    else if a == "--disk" then parseArgs t { o with disk := true }
    else if a == "--json" then parseArgs t { o with json := true }
    else if a.startsWith "--include-def=" then parseArgs t { o with incl := o.incl ++ splitPats (a.drop 14).toString }
    else if a.startsWith "--exclude-def=" then parseArgs t { o with excl := o.excl ++ splitPats (a.drop 14).toString }
    else if a == "--include-def" then
      match t with
      | p :: t' => parseArgs t' { o with incl := o.incl ++ splitPats p }
      | [] => o
    else if a == "--exclude-def" then
      match t with
      | p :: t' => parseArgs t' { o with excl := o.excl ++ splitPats p }
      | [] => o
    else if a.startsWith "--ops=" then parseArgs t { o with ops := o.ops ++ splitPats (a.drop 6).toString }
    else if a.startsWith "--no-ops=" then parseArgs t { o with noOps := o.noOps ++ splitPats (a.drop 9).toString }
    else if a == "--ops" then
      match t with
      | p :: t' => parseArgs t' { o with ops := o.ops ++ splitPats p }
      | [] => o
    else if a == "--no-ops" then
      match t with
      | p :: t' => parseArgs t' { o with noOps := o.noOps ++ splitPats p }
      | [] => o
    else if a.startsWith "--sample=" then parseArgs t { o with sample := (a.drop 9).toString.toNat! }
    else if a.startsWith "--seed=" then parseArgs t { o with seed := (a.drop 7).toString.toNat! }
    else if a == "--sample" then
      match t with
      | p :: t' => parseArgs t' { o with sample := p.toNat! }
      | [] => o
    else if a == "--seed" then
      match t with
      | p :: t' => parseArgs t' { o with seed := p.toNat! }
      | [] => o
    else if a.startsWith "--shard=" then parseArgs t (withShard o (a.drop 8).toString)
    else if a == "--shard" then
      match t with
      | p :: t' => parseArgs t' (withShard o p)
      | [] => o
    else parseArgs t { o with files := o.files ++ [a] }

-- substring match on the declaration name; include (if any) must match, exclude wins
def keepDef (o : Opts) (nm : String) : Bool :=
  (o.incl.isEmpty || o.incl.any (hasSub · nm)) && !o.excl.any (hasSub · nm)

-- deterministic subset: partial Fisher-Yates driven by an LCG. Same --sample/--seed
-- always selects the same sites, so a sampled run is reproducible.
def sampleSites {α : Type} (n seed : Nat) (a : Array α) : Array α := Id.run do
  if n == 0 || n >= a.size then return a
  let mut arr := a
  let mut st := seed * 2654435761 + 12345
  for i in [0:n] do
    st := (st * 1103515245 + 12345) % 2147483648
    let j := i + st % (arr.size - i)
    arr := arr.swapIfInBounds i j
  return arr.take n

-- exact match on the op tag; `--ops` (if any) must match, `--no-ops` wins
def keepOp (o : Opts) (tag : String) : Bool :=
  (o.ops.isEmpty || o.ops.contains tag) && !o.noOps.contains tag

def sorried (st : Frontend.State) (b : Bool) : Frontend.State :=
  match st.commandState.scopes with
  | h :: t => { st with commandState.scopes := { h with opts := h.opts.setBool `debug.byAsSorry b } :: t }
  | [] => st

-- one command, elaborated in the module `lay` puts it in; `z` replaces its tactic proofs of
-- propositions with sorry
def step (lay : Array Lay) (ic : Parser.InputContext) (st : Frontend.State) (z : Bool) :
    IO (Bool × Frontend.State) := do
  let st ← enter lay st
  let (done, s) ← (Frontend.processCommand.run { inputCtx := ic }).run (if z then sorried st true else st)
  return (done, if z then sorried s false else s)

-- the state before every command, then the final one, and what each command cost: a mutant forks
-- from the state before its own command, the prefix it shares with the baseline is never
-- elaborated twice. Stops at the first error: the frontend keeps messages per command, the final
-- state alone says nothing about the ones before it. A state is kept as it was before its command,
-- `step` puts it in the right module when the command runs.
partial def trail (lay : Array Lay) (ic : Parser.InputContext) (st : Frontend.State)
    (sn : Array Frontend.State) (tm : Array Nat) : IO (Array Frontend.State × Array Nat) := do
  let t ← IO.monoMsNow
  let (done, s) ← step lay ic st false
  let tm := tm.push ((← IO.monoMsNow) - t)
  if done || s.commandState.messages.hasErrors then return ((sn.push st).push s, tm)
  trail lay ic s (sn.push st) tm

def opts0 (fast : Bool) : Options :=
  if fast then ({} : Options).setBool `linter.all false else {}

def boot (ic : Parser.InputContext) (env : Environment) (mpst : ModuleParserState) (fast : Bool)
    (lay : Array Lay := #[]) : IO (Array Frontend.State × Array Nat) :=
  let cs := Command.mkState env {} (opts0 fast)
  trail lay ic { commandState := { cs with infoState.enabled := !fast }, parserState := mpst, cmdPos := mpst.pos } #[] #[]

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

-- from command i to the first error. Commands flagged in `lz` run sorried, and the state before
-- each of them is kept so its proof can be run for real later, alone.
partial def defer (lay : Array Lay) (ic : Parser.InputContext) (lz : Array Bool) (i : Nat)
    (st : Frontend.State) (acc : Array (Nat × Frontend.State)) :
    IO (Frontend.State × Array (Nat × Frontend.State)) := do
  let z := lz.getD i false
  let (done, s) ← step lay ic st z
  let acc := if z then acc.push (i, st) else acc
  if done || s.commandState.messages.hasErrors then return (s, acc)
  defer lay ic lz (i + 1) s acc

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

abbrev Site := String × String × String.Pos.Raw × String.Pos.Raw × String

-- `rcs` is per command; a command without one treats every dotted callee as a receiver
def siteList (o : Opts) (src : String) (cmds : Array Syntax) (fEnd : String.Pos.Raw)
    (rcs : Array (Name → Bool)) : Array Site := Id.run do
  let mut sites := #[]
  for i in [0:cmds.size] do
    let c := cmds[i]!
    if isDef c then
      if let some cp := c.getPos? then
        if cp ≤ fEnd then
          let r := rcs.getD i fun _ => false
          for m in members c do
            let nm := cName m
            if keepDef o nm && !isSpec m then
              for b in bodies m do
                for s in collect src r b do
                  if keepOp o s.1 then sites := sites.push (nm, s)
                for s in bodyVals src b do
                  if keepOp o s.1 then sites := sites.push (nm, s)
  return sites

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

def noSites : IO Unit :=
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

def W.js (w : W) : Json :=
  if w.n.isNone && w.m.isNone then .null
  else .mkObj [("name", toJson w.n), ("file", toJson (w.m.map modPath)), ("line", toJson w.l)]

def row (src : String) (lay : Array Lay) (s : Site) (v : V) : Json :=
  let (nm, op, p, q, r) := s
  let a := locate lay p
  let b := locate lay q
  let (t, w) := match v with
    | .killed w => ("killed", w.js)
    | .survived => ("survived", .null)
    | .stillborn _ => ("stillborn", .null)
    | .crashed w => ("crashed", w.js)
  .mkObj [("file", toJson (a.map (modPath ·.1))),
    ("line", toJson (a.map (·.2.line))), ("col", toJson (a.map (·.2.column))),
    ("endLine", toJson (b.map (·.2.line))), ("endCol", toJson (b.map (·.2.column))),
    ("def", if nm == "?" then .null else nm), ("op", op),
    ("old", String.Pos.Raw.extract src p q), ("new", r), ("verdict", t), ("killer", w)]

-- everything but the verdicts: with `--json` stdout is for records only
def say (o : Opts) (s : String) : IO Unit := do
  let h ← if o.json then IO.getStderr else IO.getStdout
  h.putStr s
  h.flush

def put (h : IO.FS.Handle) (j : Json) : IO Unit := do
  h.putStr (j.compress ++ "\n")
  h.flush

structure J where
  b : Nat := 0
  t : String := ""
  n : Nat := 0
  z : Nat := 0
  d : Std.HashMap Nat Nat := {}
  u : Std.HashSet Nat := {}
  f : Std.HashMap Nat (Nat × String) := {}

def J.add (s : J) (now : Nat) (l : String) : J := Id.run do
  let some j := (Json.parse l).toOption | return s
  let g (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
  let c (k : String) : String := ((j.getObjValAs? String k).toOption).getD ""
  if let some i := g "s" then return { s with f := s.f.insertIfNew i (now, c "c") }
  if let some i := g "d" then return { s with d := s.d.insert i ((g "v").getD 0), f := s.f.erase i }
  if let some i := g "u" then return { s with u := s.u.insert i }
  if let some b := g "b" then
    return { s with b, t := c "t", n := (g "n").getD 0, z := (g "z").getD 0 }
  return s

def J.tal (s : J) : Nat × Nat × Nat × Nat :=
  s.d.fold (init := (0, 0, 0, 0)) fun (k, sv, sb, cr) _ c =>
    match c with
    | 0 => (k + 1, sv, sb, cr)
    | 1 => (k, sv + 1, sb, cr)
    | 2 => (k, sv, sb + 1, cr)
    | _ => (k, sv, sb, cr + 1)

partial def drain (r : IO.FS.Handle) (s : J) (pe : String) (now : Nat) : IO (J × String) := do
  let l := pe ++ (← r.getLine)
  if l.endsWith "\n" then drain r (s.add now l) "" now else return (s, l)

def V.cls : V → Nat
  | .killed _ => 0
  | .survived => 1
  | .stillborn _ => 2
  | .crashed _ => 3

def rend (o : Opts) (src : String) (lay : Array Lay) (s : Site) (v : V) : String :=
  if o.json then (row src lay s v).compress
  else
    let (nm, _, _, _, r) := s
    match v with
    | .killed w => s!"{nm}  {oneLine r}  killed  {w.str}"
    | .survived => s!"{nm}  -> {oneLine r}  survived"
    | .stillborn w => s!"{nm}  {oneLine r}  stillborn  {w.str}"
    | .crashed w => s!"{nm}  {oneLine r}  crashed  {w.str}"

-- A record starts with a newline: the target's own code prints to our stdout and may stop mid-line.
def emit (o : Opts) (n i d k sv sb el : Nat) (c : String) : IO Unit := do
  let mut out := if o.json then "" else if o.verbose then s!"[{i + 1}/{n}] {c}\n" else s!"  {c}\n"
  if o.verbose && (d % 25 == 0 || d == n) then
    out := out ++ s!"  -- {d}/{n} ({(100*d)/n}%)  killed={k} survived={sv} stillborn={sb}  elapsed={el/60000}m  eta~{((el / d) * (n - d))/60000}m\n"
  if o.json then
    IO.print ("\n" ++ c ++ "\n")
    (← IO.getStdout).flush
  say o out

def tot (o : Opts) (tag : String) (t : Nat × Nat × Nat × Nat) : IO Unit := do
  let (k, sv, sb, cr) := t
  let crashed := if cr > 0 then s!"  crashed={cr}" else ""
  say o s!"\nkilled={k}  survived={sv}  stillborn={sb}{crashed}{tag}\n"

-- `w` workers pull sites off a shared counter, so lines come out as mutants finish and `[i/n]`
-- is the site, not the arrival order. Every line is flushed so redirected output is live, and
-- verbose mode prints a measured ETA: a long run is otherwise indistinguishable from a hung one.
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
        jn.forM fun (h, _) => put h (.mkObj [("s", i), ("c", rend o src lay s (.crashed {}))])
        let v ← judge s
        let (k, sv, sb, cr) ← tal.modifyGet fun (k, sv, sb, cr) =>
          let t := match v with
            | .killed _ => (k + 1, sv, sb, cr)
            | .survived => (k, sv + 1, sb, cr)
            | .stillborn _ => (k, sv, sb + 1, cr)
            | .crashed _ => (k, sv, sb, cr + 1)
          (t, t)
        emit o n i (k + sv + sb + cr) k sv sb ((← IO.monoMsNow) - tStart) (rend o src lay s v)
        jn.forM fun (h, _) => put h (.mkObj [("d", i), ("v", v.cls)])
    let ts ← (List.range w).mapM fun _ => IO.asTask (prio := .dedicated) work
    for t in ts do IO.ofExcept (← IO.wait t)
  let (sus, rest) := ((Array.range n).filter (!js.d.contains ·)).partition js.u.contains
  run 1 sus
  run w rest
  if jn.isNone then tot o tag (← tal.get)

def argv : IO (Option (Array String)) := do
  let some s := ((← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO).toOption).bind String.fromUTF8?
    | return none
  let xs := (s.splitOn "\x00").toArray.pop
  return if xs.size < 2 then none else some (xs.extract 1 xs.size)

partial def sup (o : Opts) (p : String) (r w : IO.FS.Handle) (a : Array String) (s : J) (pe : String) :
    IO UInt32 := do
  let ch ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := a, env := #[("MUTATE_J", some p)], stdin := .piped,
      setsid := true }
  let m := s.d.size + s.u.size
  let rec poll (s : J) (pe : String) : IO (J × String × UInt32 × Array Nat) := do
    IO.sleep 200
    let x ← ch.tryWait
    let (s, pe) ← drain r s pe (← IO.monoMsNow)
    if let some c := x then return (s, pe, c, #[])
    let t ← IO.monoMsNow
    let h := ((s.f.toArray.filter fun (_, b, _) => t - b > 10 * s.b + 30000).map (·.1)).qsort (· < ·)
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
    s := { s with d := s.d.insert i 3, f := s.f.erase i }
    let (k, sv, sb, _) := s.tal
    emit o s.n i s.d.size k sv sb ((← IO.monoMsNow) - s.z) c
    put w (.mkObj [("d", i), ("v", 3)])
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
-- that lake started; the output of a killed build is dropped, its readers may never see an EOF
partial def lakeBuild (g : G) (m : String) (e : Option Nat) : IO (UInt32 × String) := do
  let c ← g.lock do
    let c ← IO.Process.spawn
      { cmd := "lake", args := #["build", m], stdin := .null, stdout := .piped, stderr := .piped,
        setsid := true }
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
  let path := modPath t
  let raw ← IO.FS.readFile path
  let orig := raw.crlfToLf
  let g : G := { mu := ← Std.BaseMutex.new, k := ← IO.mkRef none }
  trap g path raw
  if let some (m, log) ← buildAll g ord none then
    IO.eprintln log
    throw <| IO.userError s!"refusing to run: the baseline does not build ({m})"
  let ic := Parser.mkInputContext orig path
  let (hdr, mpst, ms) ← Parser.parseHeader ic
  let (env, ms) ← processHeader hdr {} ms ic
  if ms.hasErrors then
    for m in ms.toList do IO.eprintln (← m.toString)
    throw <| IO.userError "header import failed"
  let pm : ParserModuleContext := { env := env, options := {} }
  let cmds := parseAll ic pm mpst ms #[]
  if (siteList o orig cmds orig.rawEndPos #[]).isEmpty then noSites
  let (sn, _) ← boot ic env mpst true
  let some fin := sn.back? | throw <| IO.userError "empty baseline"
  let rcs ← resolvers orig fin.commandState.env sn cmds
  let all := siteList o orig cmds orig.rawEndPos rcs
  if all.isEmpty then noSites
  let (sites, tag) := pick o all
  if o.verbose then
    say o s!"{sites.size} AST sites in def bodies{tag}\n\n"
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
    drive o tag 1 orig lay sites none fun (_, _, p, q, r) => do
      let msrc := String.Pos.Raw.extract orig ⟨0⟩ p ++ r ++ String.Pos.Raw.extract orig q orig.rawEndPos
      g.lock <| IO.FS.writeFile path msrc
      let some (m, log) ← buildAll g ord (some (10 * baseMs + 30000)) | return .survived
      let some ps := errPos log | return .crashed { m }
      if m != t then return .killed { m, l := ps.line }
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
  -- Validate only the files named on the command line
  if o.shardN > 0 && o.shardI >= o.shardN then
    throw <| IO.userError s!"bad --shard {o.shardI}/{o.shardN}: shard index must be < shard count"
  for f in files do
    let fp := modPath (modOf f)
    if !(← System.FilePath.pathExists fp) then
      throw <| IO.userError s!"no such file: {fp}"
  for t in o.ops ++ o.noOps do
    if !opTags.contains t then
      throw <| IO.userError s!"unknown op {t}; known: {String.intercalate "," opTags}"
  let seeds := files.map modOf
  let t := seeds.head!
  let (_, g) ← seeds.foldlM (fun st m => gather m st)
    (([], []) : List String × List (String × String × List String))
  let inSet := (reachT g t ++ seeds).foldl (fun a m => if a.contains m then a else a ++ [m]) []
  let ord := t :: (topo g inSet).filter (· != t)
  if o.disk then
    runDisk o t (killerOrd g t inSet (seeds.drop 1))
    return
  let bodyOf := fun m => ((g.find? (·.1 == m)).map (·.2.1)).getD ""
  let hs ← inSet.foldlM (init := (#[] : Array (Bool × Array Import × String.Pos.Raw × FileMap))) fun a m => do
    let p := modPath m
    let c := Parser.mkInputContext (← readSrc p) p
    let (h, _, _) ← Parser.parseHeader c
    return a.push (!h.raw[0].isNone, headerToImports h, h.raw.getTailPos?.getD ⟨0⟩, c.fileMap)
  let isMod := hs.all (·.1)
  let ls := hs.foldl (fun a h => h.2.1.foldl (fun a i =>
    if i.module == `Init || inSet.contains i.module.toString then a else
    let l := (if isMod && i.isExported then "public " else "") ++ (if isMod && i.isMeta then "meta " else "") ++
      "import " ++ (if isMod && i.importAll then "all " else "") ++ i.module.toString ++ "\n"
    if a.contains l then a else a ++ [l]) a) ([] : List String)
  let header := (if isMod then "module\n\n" else "") ++ String.join ls
  let tBody := bodyOf t
  let src := header ++ tBody ++ String.join ((ord.drop 1).map fun m => "\n" ++ bodyOf m)
  let fEnd := (header ++ tBody).rawEndPos
  -- info trees and linters cost time; they go only when nothing can turn a warning into a
  -- verdict, i.e. the source neither guards messages nor makes warnings errors
  let fast := !hasSub "#guard_msgs" src && !hasSub "warningAsError" src
  let (lay, _) := ord.foldl (fun (a, s) m =>
    let (_, _, _, h, f) := ((inSet.zip hs.toList).find? (·.1 == m)).get!
    (a.push { m, s := ⟨s⟩, h, f, o := opts0 fast }, s + (bodyOf m).utf8ByteSize + 1))
    ((#[] : Array Lay), header.utf8ByteSize)
  -- a module that `import all`s a spliced one reaches its private names: only one shared module has them
  let sl := if hs.any (·.2.1.any fun i => i.importAll && inSet.contains i.module.toString) then #[] else lay
  let name := files.head!
  let ic := Parser.mkInputContext src name
  let (hdr, mpst, ms) ← Parser.parseHeader ic
  let (env, ms) ← processHeader hdr {} ms ic
  if ms.hasErrors then
    for m in ms.toList do IO.eprintln (← m.toString)
    throw <| IO.userError "header import failed"
  let pm : ParserModuleContext := { env := env, options := {} }
  let cmds := parseAll ic pm mpst ms #[]
  if (siteList o src cmds fEnd #[]).isEmpty then noSites
  let t0 ← IO.monoMsNow
  let (sn, tm) ← boot ic env mpst fast sl
  let baseMs := (← IO.monoMsNow) - t0
  let some fin := sn.back? | throw <| IO.userError "empty baseline"
  if fin.commandState.messages.hasErrors then
    IO.eprintln "baseline does not elaborate -- every mutant would be reported `killed`:"
    for m in fin.commandState.messages.toList do
      if m.severity == .error then
        let l := locate lay (ic.fileMap.ofPosition m.pos)
        IO.eprintln (← (l.elim m fun (f, q) => { m with fileName := modPath f, pos := q }).toString)
    throw <| IO.userError "refusing to run: fix the baseline first"
  let rcs ← resolvers src fin.commandState.env sn cmds sl
  let all := siteList o src cmds fEnd rcs
  let (sites, tag) := pick o all
  if o.verbose then say o s!"{if jr.any (·.2.z != 0) then "\n" else ""}{sites.size} AST sites in def bodies{tag}\n\n"
  if all.isEmpty then noSites
  if !aligned sn fin.commands then
    throw <| IO.userError "baseline commands do not line up with their states"
  let d := deps sn fin.commandState.env fin.commands
  let lz ← lazies sl ic sn fin d
  let ix := ixOf sn
  let mut ts : Std.HashMap Nat (Array Bool) := {}
  for (_, _, p, _, _) in sites do
    if !ts.contains (ix p) then ts := ts.insert (ix p) (tests d (ix p))
  if o.verbose then say o s!"baseline elaborates in {baseMs}ms, {lz.count true} proofs deferred\n\n"
  let verdict (i : Nat) (ic2 : Parser.InputContext) (p q : String.Pos.Raw) (r : String)
      (fs : Frontend.State) : V :=
    if !fs.commandState.messages.hasErrors then .survived
    else
      let x := (fs.commandState.messages.toList.find? (·.severity == .error)).map (ic2.fileMap.ofPosition ·.pos)
      let w := who fs.commands.back? (x.getD ⟨0⟩) (x.bind (locate lay <| unshift p q r ·))
      if fs.commands.size == i + 1 then .stillborn w else .killed w
  let jn ← jr.mapM fun (h, s) => do
    let z ← if s.z == 0 then IO.monoMsNow else pure s.z
    put h (.mkObj [("b", baseMs), ("t", tag), ("n", sites.size), ("z", z)])
    return (h, { s with z })
  drive o tag jobs src lay sites jn fun (_, _, p, q, r) => do
    let msrc := String.Pos.Raw.extract src ⟨0⟩ p ++ r ++ String.Pos.Raw.extract src q src.rawEndPos
    let ic2 := Parser.mkInputContext msrc name
    let l2 := moved sl p q r
    let i := ix p
    let vd := verdict i ic2 p q r
    -- past `#exit`: never elaborated, so nothing can kill it
    if i + 1 ≥ sn.size then return .survived
    let some st := sn[i]? | return .crashed {}
    let (fs, sts) ← defer l2 ic2 (lz.setIfInBounds i false) i st #[]
    if fs.commandState.messages.hasErrors then return vd fs
    -- a mutant that splits into other commands makes the deferral map meaningless
    if fs.commands.size != fin.commands.size then return vd (← defer l2 ic2 #[] i st #[]).1
    let t := ts.getD i #[]
    let ord := ((sts.mapIdx fun k (j, _) => (tm.getD j 0, k, j)).filter (t.getD ·.2.2 true)).qsort
      (·.1 < ·.1)
    for (_, k, _) in ord do
      if let some (_, s) := sts[k]? then
        let (_, s') ← step l2 ic2 s false
        if s'.commandState.messages.hasErrors then return vd s'
    return .survived

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  let o := parseArgs args {}
  let jf ← if o.disk then pure none else IO.getEnv "MUTATE_J"
  if !o.disk && jf.isNone then
    if let some a ← argv then
      let c ← supervise o a
      if c != 0 then IO.Process.exit c.toUInt8
      return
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
