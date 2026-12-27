/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Source

/-!
# The writer of features

A part is a file in which every feature is a definition. This module computes the edits of the text
for the commands of the CAD workspace: a new feature, other arguments, another name, a feature
deleted, a feature switched off or on. It runs in the CAD worker, where the syntax and the types of
the file are known, and changes nothing itself: the editor puts the edits in.

What it holds to:

* All edits of an answer are of one text. They touch the places that change and nothing else, so
  comments, blank lines and the layout of every other part stay as they are.
* It rewrites only what it understands: a definition without parameters whose value is one operation
  on earlier features, alone or in the words `feature`, `.ok`, `do`, `return` and `suppressed`.
  In any other definition it can change the arguments of the one call that is meant. Everything else
  is refused with a sentence.
* Before it answers, each definition that it wrote or changed is elaborated in its place, in a copy
  of the environment. What Lean does not accept is refused with Lean's words.
* Then the new text is read from the first change on, and every definition is compared with what it
  was. Its type and value are the same but for what was asked: the other name, the input in the
  place of the deleted feature, the changed argument. Where that does not come out, nothing is
  written (`meansTheSame`).
* A name is changed at every place that Lean resolved to it. A place where the name stands and Lean
  recorded nothing is a refusal, and so is a new name that stands anywhere in the file.

The request and the answer are JSON, because the engine that calls `write` does not link this
module. The types here have the constructors and fields of those of IDEiL (`FeatureEdit`).

## Main definitions

* `CadView.Cad.Write.FeatureEdit`: what is asked.
* `CadView.Cad.Write.answer`: the edits in bytes.
* `CadView.Cad.Write.write`: the entry point of the CAD worker.

## Tags

CAD, feature, source, edit
-/

namespace CadView.Cad.Write

open Lean Elab Parser

/-! ### The request -/

/-- An argument as text. -/
structure MakeArg where
  /-- The parameter of the function. -/
  param : String
  /-- The term. -/
  text : String
  /-- True when a new argument is written `(param := text)`. -/
  named : Bool
  /-- True when the text is the value that the call has without the argument. -/
  dflt : Bool
  deriving FromJson, ToJson, Inhabited

/-- What the definition of a feature is to be, in names and texts. -/
structure Make where
  /-- The operation's name in IDEiL's table. -/
  op : String
  /-- The start of the names of new features. -/
  stem : String
  /-- The function called, empty for two features with a sign between them. -/
  decl : String
  /-- The sign between the earlier feature and the new part, or empty; `+` for a new part that is a
  body beside the others. -/
  sign : String
  /-- The earlier feature, or empty. -/
  input : String
  /-- The second earlier feature, or empty. -/
  other : String
  /-- True when the function is applied to the earlier feature. -/
  method : Bool
  /-- The arguments of the call. -/
  args : Array MakeArg
  /-- The sketch that the function is applied to, or empty. -/
  on : String := ""
  /-- The function in the place of `decl` for an earlier feature of several bodies, or empty. -/
  several : String := ""
  /-- The bodies of the earlier feature that change; none for a feature of one body. With a sign
  none stands for all of them. -/
  bodies : Array String := #[]
  /-- The other functions of the operation: a feature that calls one of them can become this one. -/
  also : Array String := #[]
  deriving FromJson, ToJson, Inhabited

/-- Which features take a new feature as their input in place of the one that it changes. -/
inductive Follow where
  /-- The one that used it; two or more are a refusal. -/
  | one
  /-- Every one. -/
  | all
  /-- None. -/
  | none
  deriving FromJson, ToJson, Inhabited, BEq

/-- A change of the features of a part. -/
inductive FeatureEdit where
  /-- A new feature. -/
  | insert (make : Make) (name after : String) (follow : Follow)
  /-- Other arguments, another input or sign. -/
  | change (feature : String) (make : Make)
  /-- Another name. -/
  | rename (feature name : String)
  /-- The definition goes. -/
  | delete (feature : String) (reconnect : Bool)
  /-- Off or on. -/
  | suppress (feature : String) (off : Bool)
  /-- Another place: directly below the definition `by_`, or directly above it. -/
  | move (feature by_ : String) (below : Bool)
  deriving FromJson, ToJson, Inhabited

/-! ### Edits -/

/-- One replacement in the text that Lean read, in bytes. -/
structure Ed where
  /-- Its first byte. -/
  start : Nat
  /-- One past its last byte. -/
  stop : Nat
  /-- The new text. -/
  new : String
  deriving Inhabited, Repr

/-- The text of `src` from byte `a` to byte `b`. -/
def slice (src : String) (a b : Nat) : String := String.Pos.Raw.extract src ⟨a⟩ ⟨b⟩

/-- `src` with the edits `es`, which are in order and do not overlap, for the part of it from byte
`a` to byte `b`. -/
def applied (src : String) (es : Array Ed) (a b : Nat) : String := Id.run do
  let mut out := ""
  let mut at_ := a
  for e in es do
    out := out ++ slice src at_ e.start ++ e.new
    at_ := e.stop
  return out ++ slice src at_ b

/-- What a change is meant to do; everything else stays what it is. -/
inductive Aim where
  /-- The feature `n` is called `new`. -/
  | renamed (n new : Name)
  /-- The feature `n` is new, as `m` says; `users` take it in place of `old`. -/
  | added (n : Name) (m : Make) (old : Name) (users : Array Name)
  /-- The feature `n` has other arguments in its call: the parameters `params`, true for those that
  go back to the default. With `whole` its sign or its input is another one too, as `m` says. The
  names `names` of the new arguments mean something at the top of the file. -/
  | changed (n : Name) (m : Make) (params : Array (Name × Bool)) (whole : Bool) (names : Array Name)
  /-- The value of the feature `n` is written anew, as `m` says. -/
  | rewritten (n : Name) (m : Make)
  /-- The feature `n` goes; `users` take `new` in its place. -/
  | gone (n new : Name) (users : Array Name)
  /-- The feature `n` is off and gives `input`, or on again. -/
  | switched (n input : Name) (off : Bool)
  /-- The feature `n` stands at another place, and nothing means anything else. -/
  | moved (n : Name)

/-- The feature that a change is about. -/
def Aim.feature : Aim → Name
  | .renamed n _ | .changed n .. | .rewritten n _ | .gone n .. | .switched n .. | .moved n => n
  | .added _ _ old _ => old

/-- The answer in bytes. -/
structure Answer where
  /-- The edits, in the order of the text. -/
  edits : Array Ed
  /-- The feature to select afterwards. -/
  select : Name := .anonymous
  /-- What was done. -/
  title : String
  /-- What the user should know. -/
  note : String := ""
  /-- What the edits are to do, when there are any. -/
  aim? : Option Aim := none

/-! ### The file -/

/-- A command of the file as Lean read it. -/
structure Cmd where
  /-- Its syntax. -/
  stx : Syntax
  /-- Its information tree. -/
  tree : InfoTree
  /-- Its first byte. -/
  start : Nat
  /-- One past its last byte. -/
  stop : Nat
  /-- The constants whose declarations stand in it, with the places of their names. -/
  decls : Array (Name × Nat × Nat)

/-- The file: its text, its environment after the last command, and its commands in order. -/
structure File where
  /-- The environment. -/
  env : Environment
  /-- The options. -/
  opts : Options
  /-- The text with its lines. -/
  map : FileMap
  /-- The commands. -/
  cmds : Array Cmd

/-- The writer's monad: a refusal is a sentence. -/
abbrev W := ReaderT File (ExceptT String IO)

/-- The text of the file. -/
def File.src (f : File) : String := f.map.source

/-- The line of the byte `b`, counted from 1. -/
def File.line (f : File) (b : Nat) : Nat := (f.map.toPosition ⟨b⟩).line

/-- The place of `s` in the text, when it was written there. -/
def rangeOf? (s : Syntax) : Option (Nat × Nat) := do
  let r ← s.getRange? (canonicalOnly := true)
  return (r.start.byteIdx, r.stop.byteIdx)

/-- The place of `s`, or a refusal. -/
def rangeOf (s : Syntax) : W (Nat × Nat) :=
  match rangeOf? s with
  | some r => return r
  | none => throw "a part of this definition has no place of its own in the text"

/-- The text of `s` as it is written. -/
def textOf (s : Syntax) : W String := do
  let (a, b) ← rangeOf s
  return slice (← read).src a b

/-- The first command of a tree. -/
partial def commandOf? : InfoTree → Option Syntax
  | .context _ t => commandOf? t
  | .node (.ofCommandInfo c) _ => some c.stx
  | .node _ ts => ts.toList.findSome? commandOf?
  | .hole _ => none

/-- The records of the terms of `t`, each with its place. -/
def termsIn (t : InfoTree) : Array (Nat × Nat × TermInfo) :=
  t.foldInfo (init := #[]) fun _ i out => match i with
    | .ofTermInfo ti => match rangeOf? ti.stx with
      | some (a, b) => out.push (a, b, ti)
      | none => out
    | _ => out

/-- The constant that `e` is. -/
def constOf? (e : Expr) : Option Name :=
  match e.consumeMData with
  | .const n _ => some n
  | _ => none

/-- The byte after the block comment in `src` whose opening ends at the byte `k`. -/
partial def afterComment (src : String) (k : Nat) (depth : Nat := 0) : Nat :=
  if k ≥ src.utf8ByteSize then src.utf8ByteSize else
  let two := slice src k (k + 2)
  if two == "-/" then if depth == 0 then k + 2 else afterComment src (k + 2) (depth - 1)
  else if two == "/-" then afterComment src (k + 2) (depth + 1)
  else afterComment src (k + (String.Pos.Raw.get src ⟨k⟩).utf8Size) depth

/-- True if a comment between brackets starts at the byte `i`. The texts of a module and docstrings
belong to commands and are none. -/
def opensComment (src : String) (i : Nat) : Bool :=
  slice src i (i + 2) == "/-" && !["/-!", "/--"].contains (slice src i (i + 3))

/-- The end of the line of the byte `i`. -/
partial def lineEnd (src : String) (i : Nat) : Nat :=
  let c := String.Pos.Raw.get src ⟨i⟩
  if i ≥ src.utf8ByteSize || c == '\n' then i else lineEnd src (i + c.utf8Size)

/-- The byte after the blank text and the comments that start at `i`. -/
partial def afterBlank (src : String) (i : Nat) : Nat :=
  let c := String.Pos.Raw.get src ⟨i⟩
  if i ≥ src.utf8ByteSize then src.utf8ByteSize
  else if c.isWhitespace then afterBlank src (i + c.utf8Size)
  else if slice src i (i + 2) == "--" then afterBlank src (lineEnd src i)
  else if opensComment src i then afterBlank src (afterComment src (i + 2))
  else i

/-- The file from the trees of its commands, or why it cannot be read. -/
def fileOf (env : Environment) (opts : Options) (trees : Array InfoTree) :
    IO (Except String File) := do
  let some map := Source.fileMapIn? trees
    | return .error "the text of the file is not known, or it has no command yet"
  let src := map.source
  let mut cmds : Array Cmd := #[]
  for tree in trees do
    let some stx := commandOf? tree | continue
    let some (start, stop) := rangeOf? stx | continue
    if start == stop then continue
    let decls := (termsIn tree).filterMap fun (a, b, ti) => do
      guard ti.isBinder
      let n ← constOf? ti.expr
      guard (env.contains n && (env.getModuleIdxFor? n).isNone)
      return (n, a, b)
    cmds := cmds.push { stx, tree, start, stop, decls }
  cmds := cmds.qsort (·.start < ·.start)
  -- every part of the text is the header, a command or a comment
  let (_, header, _) ← Parser.parseHeader (mkInputContext src "<part>")
  let mut at_ := header.pos.byteIdx
  let unread (at_ : Nat) : Except String File :=
    .error s!"Lean does not read the text at line {(map.toPosition ⟨at_⟩).line}, so nothing is \
      changed: mend it first"
  for c in cmds do
    let next := afterBlank src at_
    if next != c.start then return unread (min next c.start)
    if c.stx.hasMissing then return unread c.start
    at_ := c.stop
  let next := afterBlank src at_
  if next < src.utf8ByteSize then return unread next
  return .ok { env, opts, map, cmds }

/-! ### Scopes, and trials in a copy of the environment -/

/-- The commands that change what a name means below them. -/
def scoping : Array Name :=
  #[``Command.open, ``Command.namespace, ``Command.section, ``Command.end, ``Command.variable,
    ``Command.universe, ``Command.set_option]

/-- `x` after the state `st`: its result and the state, or the text of the exception. -/
def run {α : Type} (st : Command.State) (x : Command.CommandElabM α) : W (α × Command.State) := do
  let f ← read
  let ctx : Command.Context :=
    { fileName := "<part>", fileMap := f.map, snap? := none, cancelTk? := none }
  match ← ((x.run ctx).run st).toBaseIO with
  | .ok r => return r
  | .error e =>
    let words : String ← try e.toMessageData.toString catch _ => pure "no reason"
    throw words

/-- The state in which Lean reads the command number `k`, in the environment `env`. -/
def scopeAt (k : Nat) (env : Environment) : W Command.State := do
  let f ← read
  let opts := f.opts.setBool `Elab.async false |>.setBool `cad.evaluate false
  let mut st := Command.mkState env {} opts
  for c in f.cmds[0:k] do
    if scoping.contains c.stx.getKind then
      st := (← run st (Command.elabCommand c.stx)).2
  return { st with messages := {} }

/-- What a parser needs to know of `st`. -/
def parserContext (st : Command.State) : ParserModuleContext :=
  match st.scopes with
  | s :: _ => { env := st.env, options := s.opts, currNamespace := s.currNamespace
                openDecls := s.openDecls }
  | [] => { env := st.env, options := {} }

/-- What `n` means in `st`: constants with the fields after them. -/
def meanings (st : Command.State) (n : Name) : List (Name × List String) :=
  match st.scopes with
  | s :: _ => ResolveName.resolveGlobalName st.env s.opts s.currNamespace s.openDecls n
  | [] => []

/-- The shortest name that means the constant `n` in `st`. -/
def shortName (st : Command.State) (n : Name) : String := Id.run do
  let parts := n.componentsRev
  let mut short := Name.anonymous
  let mut tail : List Name := []
  for p in parts do
    tail := p :: tail
    short := tail.foldl (· ++ ·) .anonymous
    if meanings st short == [(n, [])] then return toString short
  return s!"_root_.{n}"

/-- Elaborates the commands of `text` after `st`, and gives the state, or Lean's first error. -/
def trial (st : Command.State) (text : String) : W Command.State := do
  let input := mkInputContext text "<part>"
  let mut st := { st with messages := {} }
  let mut ps : ModuleParserState := {}
  let failed (ms : MessageLog) : W Unit := do
    if let some m := ms.toList.find? (·.severity == .error) then
      throw s!"Lean does not accept it: {(← m.data.toString).trimAscii}"
  for _ in [0:16] do
    let (stx, ps', ms) := parseCommand input (parserContext st) ps {}
    failed ms
    if isTerminalCommand stx then return st
    ps := ps'
    st := (← run st (Command.elabCommand stx)).2
    failed st.messages
  throw "the text of a feature has too many commands"

/-- The term that `text` is in `st`, or why it is none. `what` names it. -/
def termOf (st : Command.State) (what text : String) : W Syntax := do
  let bad (why : String) : W Syntax := throw s!"{what}: {why}"
  if text.trimAscii.isEmpty then return ← bad "a value is missing"
  if text.any (fun (c : Char) => c.toNat < 32) then return ← bad "a value is one line of text"
  let c := parserContext st
  let input := mkInputContext text "<value>"
  let s := (whitespace >> (categoryParser `term 0).fn).run input c (getTokenTable st.env)
    (mkParserState text)
  if !s.allErrors.isEmpty then
    return ← bad s!"{text} is not a term that Lean reads"
  if s.pos.byteIdx < text.utf8ByteSize then
    return ← bad s!"{text} has more in it than one term"
  let stx := s.stxStack.back
  if afterBlank text 0 != (rangeOf? stx).elim 0 (·.1) ||
      (slice text ((rangeOf? stx).elim 0 (·.2)) text.utf8ByteSize).any (!·.isWhitespace) then
    return ← bad "a value has no comment in it"
  if (stx.find? fun s => s.isOfKind ``Term.syntheticHole ||
      s.isOfKind ``Term.sorry || s.isOfKind ``Term.cdot).isSome then
    return ← bad s!"{text} is not a value of its own"
  return stx

/-! ### Reading a feature -/

/-- `s` without the brackets around it. -/
partial def unparen (s : Syntax) : Syntax := if s.isOfKind ``Term.paren then unparen s[1] else s

/-- The constant that the name `s` stands for in the command `c`. -/
def meaningOf (c : Cmd) (s : Syntax) : Option Name := do
  let (a, b) ← rangeOf? s
  (termsIn c.tree).findSome? fun (x, y, ti) => if x == a && y == b then constOf? ti.expr else none

/-- What the value of a definition gives. -/
inductive Gives where
  /-- `Solid`. -/
  | solid
  /-- `Res Solid`. -/
  | result
  /-- `Bodies`. -/
  | bodies
  /-- `Res Bodies`. -/
  | bodiesResult
  /-- `Sketch`. -/
  | sketch
  /-- `Res Loft.Built`: a recipe in floating point. -/
  | built
  deriving BEq, Inhabited

/-- True for the type of a result, which a `do` block reads with an arrow. -/
def Gives.lifted : Gives → Bool
  | .result | .bodiesResult | .built => true
  | .solid | .bodies | .sketch => false

/-- True for a part of several bodies. -/
def Gives.several (g : Gives) : Bool := g == .bodies || g == .bodiesResult

/-- The type of a result in the text of a definition. -/
def Gives.typeText : Gives → String
  | .bodies | .bodiesResult => "Res Bodies"
  | .built => "Res Loft.Built"
  | .sketch => "Sketch"
  | .solid | .result => "Res Solid"

/-- What a value of the type `t` gives, when that is a part. -/
def givesOf? (t : Expr) : Option Gives := do
  let t := t.consumeMData
  if t.isConstOf `Sketch then return .sketch
  if t.isConstOf ``LeanKernel.Solid then return .solid
  if t.isConstOf `LeanKernel.Bodies then return .bodies
  if t.isConstOf `Sketch then return .sketch
  let inner ← if t.isAppOfArity ``LeanKernel.Res 1 then some t.appArg! else
    if t.isAppOfArity ``Except 2 && (t.getArg! 0).isConstOf ``LeanKernel.Refusal then
      some t.appArg! else none
  let inner := inner.consumeMData
  if inner.isConstOf ``LeanKernel.Solid then return .result
  if inner.isConstOf `LeanKernel.Bodies then return .bodiesResult
  if inner.isConstOf ``LeanKernel.Loft.Built then return .built
  none

/-- What the constant `n` gives, when it is a feature. -/
def gives? (env : Environment) (n : Name) : Option Gives := do givesOf? (← env.find? n).type

/-- What a call of the function `decl` gives. -/
def callGives? (env : Environment) (decl : Name) : Option Gives := do
  givesOf? (← env.find? decl).type.getForallBody

/-- An earlier feature where an operation takes it. -/
structure Operand where
  /-- The feature. -/
  decl : Name
  /-- Its name in the text. -/
  ident : Syntax
  /-- The name with its arrow and brackets. -/
  whole : Syntax
  /-- True with an arrow: `(← base)`. -/
  lifted : Bool
  deriving Inhabited

/-- The feature that `s` is: `base` or `(← base)`. -/
def operand? (f : File) (c : Cmd) (s : Syntax) : Option Operand := do
  let e := unparen s
  let (ident, lifted) ← if e.isOfKind ``Term.nestedAction then
      let d := e[1]
      some (unparen (if d.isOfKind ``Term.doExpr then d[0] else d), true)
    else some (e, false)
  guard ident.isIdent
  let decl ← meaningOf c ident
  let g ← gives? f.env decl
  guard (g.lifted == lifted)
  return { decl, ident, whole := s, lifted }

/-- The value of a definition, read as one operation. -/
structure Body where
  /-- The whole value. -/
  value : Syntax
  /-- What `suppressed` stands around, when the feature is off. -/
  inner? : Option Syntax := none
  /-- The feature that `suppressed` gives. -/
  instead? : Option Operand := none
  /-- The sign, or empty. -/
  sign : String := ""
  /-- The sign in the text. -/
  signAt : Syntax := .missing
  /-- The earlier feature. -/
  input? : Option Operand := none
  /-- The second earlier feature. -/
  other? : Option Operand := none
  /-- The call. -/
  call? : Option Syntax := none
  /-- True when the call is applied to the earlier feature. -/
  method : Bool := false
  /-- For a call on bodies of the earlier feature, `(← input).on "top.inside" fun s => s.f a b`, and
  for a new part that goes into several bodies, `(← input).cutBy (← plan.extrude 0 5)`: all of it,
  and the names of the bodies. -/
  on? : Option (Syntax × Array String) := none
  deriving Inhabited

/-- The one step of a `do` block. -/
def onlyStep? (s : Syntax) : Option Syntax := do
  let items := if s[1].isOfKind ``Term.doSeqBracketed then s[1][1] else s[1][0]
  guard (items.getArgs.size == 1)
  let step := items[0][0]
  if step.isOfKind ``Term.doReturn then
    guard (step[1].getNumArgs == 1)
    return step[1][0]
  guard (step.isOfKind ``Term.doExpr)
  return step[0]

/-- The function and the arguments of `f x y`, or of `f x <| y`. -/
def applied? (s : Syntax) : Option (Syntax × Array Syntax) :=
  if s.isOfKind ``Term.app then some (s[0], s[1].getArgs)
  else if s.isOfKind `«term_<|_» then
    let f := s[0]
    if f.isOfKind ``Term.app then some (f[0], f[1].getArgs.push s[2]) else some (f, #[s[2]])
  else none

/-- The signs with the kinds of their syntax. -/
def signs : List (Name × String) := [(`«term_∪_», "∪"), (`«term_\_», "\\"), (`«term_∩_», "∩")]

/-- The names of bodies in the term `s`: a text, or a list of texts. -/
def bodyNames? (s : Syntax) : Option (Array String) :=
  let s := unparen s
  if let some t := s.isStrLit? then some #[t] else
    if s.isOfKind `«term[_]» then s[1].getSepArgs.mapM (·.isStrLit?) else none

/-- For `(← input).on "top.inside" fun s => t`, or `onEach` with a list of names: the name `s`, the
term `t` and the names of the bodies. -/
def onBodies? (s : Syntax) : Option (Name × Syntax × Array String) := do
  let args := s[1].getArgs
  guard ([`on, `onEach].contains s[0][2].getId && args.size == 2)
  let fn := unparen args[1]!
  guard (fn.isOfKind ``Term.fun && fn[1].isOfKind ``Term.basicFun)
  let #[x] := fn[1][0].getArgs | none
  guard x.isIdent
  return (x.getId, unparen fn[1][3], ← bodyNames? args[0]!)

/-- The functions that put a new part into a part of several bodies, with the signs that stand for
them. -/
def toolWords : List (Name × String) :=
  [(`cutBy, "\\"), (`keptIn, "∩"), (`joinTo, "∪"), (`withBody, "+")]

/-- For `(← input).cutBy t (only := ["top.inside"])` and its kin: the sign, the term `t` without
brackets and arrow, and the names of the bodies. -/
def onTool? (s : Syntax) : Option (String × Syntax × Array String) := do
  let (_, sign) ← toolWords.find? (·.1 == s[0][2].getId)
  let args := s[1].getArgs
  let named := args.filter (·.isOfKind ``Term.namedArgument)
  let placed := args.filter (!·.isOfKind ``Term.namedArgument)
  let mut bodies := #[]
  let mut tool := placed[0]?
  if sign == "∪" then
    bodies ← bodyNames? (← placed[0]?)
    guard (placed.size == 2 && named.isEmpty)
    tool := placed[1]?
  else
    guard (placed.size == 1 && named.size ≤ 1)
    if let some x := named[0]? then
      guard (x[1].getId == `only)
      bodies ← bodyNames? x[3]
  return (sign, ← tool, bodies)

/-- The input of a feature that is switched off, from the text in front of `<|`: `base`,
`(.ok base)`, or with `whole` where one solid stands for a part of several bodies. -/
partial def offInput? (f : File) (c : Cmd) (s : Syntax) : Option Operand := do
  let e := unparen s
  if e.isOfKind ``Term.app && e[1].getNumArgs == 1 then
    let x := unparen e[1][0]
    if x.isIdent then
      if let some decl := meaningOf c x then
        if gives? f.env decl == some .solid then
          return { decl, ident := x, whole := x, lifted := false }
    return ← offInput? f c x
  if e.isIdent then
    if let some decl := meaningOf c e then
      if (gives? f.env decl).any (·.lifted) then
        return { decl, ident := e, whole := s, lifted := false }
    -- (`base.whole` is one name in the text)
    let (a, b) ← rangeOf? e
    let tail := ".whole".utf8ByteSize
    guard (b > a + tail && slice f.src (b - tail) b == ".whole")
    let name := slice f.src a (b - tail)
    let base := Syntax.ident (.synthetic ⟨a⟩ ⟨b - tail⟩ true) name.toRawSubstring name.toName []
    let decl ← meaningOf c base
    guard ((gives? f.env decl).any (·.lifted))
    return { decl, ident := base, whole := base, lifted := false }
  none

/-- The value `value` of a definition of the command `c` as one operation, when it is one. -/
def bodyOf? (f : File) (c : Cmd) (value : Syntax) : Option Body := do
  let mut b : Body := { value }
  let mut s := value
  -- the words around the operation
  repeat
    let e := unparen s
    if e.isOfKind ``Term.do then s := ← onlyStep? e; continue
    if let some (fn, args) := applied? e then
      let named := args.any (·.isOfKind ``Term.namedArgument)
      let m := meaningOf c fn
      if !named && args.size == 1 && (m == some `LeanKernel.feature || m == some ``Except.ok ||
          m == some ``Pure.pure) then s := args[0]!; continue
      if !named && args.size == 2 && m == some `LeanKernel.suppressed then
        guard b.inner?.isNone
        -- (the input stands for a result, so its name has no arrow)
        b := { b with inner? := some args[1]!, instead? := some (← offInput? f c args[0]!) }
        s := args[1]!; continue
    s := e
    break
  if let some (_, sign) := signs.find? fun (k, _) => s.isOfKind k then
    let input ← operand? f c s[0]
    b := { b with sign, signAt := s[1], input? := some input }
    if let some o := operand? f c s[2] then return { b with other? := some o }
    s := unparen s[2]
    -- (a call that gives a result has an arrow)
    if s.isOfKind ``Term.nestedAction then
      s := unparen (if s[1].isOfKind ``Term.doExpr then s[1][0] else s[1])
    guard (s.isOfKind ``Term.app || s.isIdent)
    return { b with call? := some s }
  if s.isOfKind ``Term.app && s[0].isOfKind ``Term.proj then
    let input ← operand? f c s[0][0]
    if let some (sign, tool, bodies) := onTool? s then
      b := { b with sign, signAt := s[0][2], input? := some input, on? := some (s, bodies) }
      if let some o := operand? f c tool then return { b with other? := some o }
      let t := unparen tool
      let t := if !t.isOfKind ``Term.nestedAction then t else
        unparen (if t[1].isOfKind ``Term.doExpr then t[1][0] else t[1])
      guard (t.isOfKind ``Term.app || t.isIdent)
      return { b with call? := some t }
    if let some (x, inside, bodies) := onBodies? s then
      if inside.isOfKind ``Term.app && inside[0].isIdent &&
          inside[0].getId.getRoot == x && !inside[0].getId.isAtomic then
        return { b with input? := some input, call? := some inside, method := true
                        on? := some (s, bodies) }
    return { b with input? := some input, call? := some s, method := true }
  guard (s.isOfKind ``Term.app && s[0].isIdent)
  return { b with call? := some s }

/-- The definition of a feature. -/
structure Feat where
  /-- Its name. -/
  decl : Name
  /-- The place of its name. -/
  name : Nat × Nat
  /-- The number of its command. -/
  at_ : Nat
  /-- The command. -/
  cmd : Cmd
  /-- What it gives. -/
  gives : Gives
  /-- Its type as it is written, when it is. -/
  type? : Option Syntax
  /-- Its value. -/
  value : Syntax
  /-- Its value as one operation, when it is one. -/
  body? : Option Body

/-- The last part of a name: what a row shows, and what the names of its faces start with. -/
def lastPart (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => toString n

/-- The number of the command that declares `n`. -/
def File.commandOf? (f : File) (n : Name) : Option Nat :=
  f.cmds.findIdx? (·.decls.any (·.1 == n))

/-- The feature `n` of the file, or why it is not one that can be changed. -/
def featOf (n : Name) : W Feat := do
  let f ← read
  let some at_ := f.commandOf? n
    | throw s!"{n} is not a definition of this file"
  let some cmd := f.cmds[at_]? | throw "no command"
  let short := lastPart n
  let no {α : Type} (why : String) : W α := throw s!"{short} {why}, so it is left to the text"
  let some (_, name) := cmd.decls.find? (·.1 == n) | throw "no name"
  let some gives := gives? f.env n | throw s!"{short} is not a solid"
  let mut stx := cmd.stx
  while stx.isOfKind ``Command.in do stx := stx[2]
  unless stx.isOfKind ``Command.declaration do no "is not a definition of its own"
  let d := stx[1]
  unless d.isOfKind ``Command.definition || d.isOfKind ``Command.abbrev do
    no "is not written as a definition"
  unless d[2][0].getNumArgs == 0 do no "is a function with parameters"
  let v := d[3]
  unless v.isOfKind ``Command.declValSimple do no "is not written with one value"
  unless v[2].getArgs.all (·.getNumArgs == 0) && v[3].getNumArgs == 0 do
    no "has definitions of its own"
  let value := v[1]
  return { decl := n, name, at_, cmd, gives, type? := d[2][1][0].getArgs[1]?, value
           body? := bodyOf? f cmd value }

/-! ### Uses -/

/-- A place where a constant is named: the number of the command, and the bytes of the last part of
the name. -/
structure Ref where
  /-- The command. -/
  at_ : Nat
  /-- The first byte. -/
  start : Nat
  /-- One past the last byte. -/
  stop : Nat
  deriving BEq, Inhabited

/-- The places where the file names the constant `n`, its declaration included. -/
def refsOf (n : Name) : W (Array Ref) := do
  let f ← read
  let short := lastPart n
  let size := short.utf8ByteSize
  let mut out : Array Ref := #[]
  for (c, at_) in f.cmds.zipIdx do
    for (a, b, ti) in termsIn c.tree do
      if !ti.stx.isIdent || constOf? ti.expr != some n then continue
      let r : Ref := { at_, start := b - size, stop := b }
      if b - a < size || slice f.src r.start b != short then
        throw s!"line {f.line a} names {n} in a way that is not followed"
      unless out.contains r do out := out.push r
  return out

/-- Each name in the text of `s` with its place. -/
partial def identsOf (s : Syntax) (inNamed : Bool := false) :
    Array (String × Nat × Nat × Bool) :=
  match s with
  | .ident _ raw _ _ =>
    match rangeOf? s with
    | some (a, b) => #[(raw.toString, a, b, inNamed)]
    | none => #[]
  | .atom .. => #[]
  | .node _ k args =>
    if k == nameLitKind then
      match rangeOf? s, args[0]? with
      | some (a, b), some (Lean.Syntax.atom _ v) => #[(v, a, b, false)]
      | _, _ => #[]
    else args.zipIdx.flatMap fun (x, i) => identsOf x (k == ``Term.namedArgument && i == 1)
  | .missing => #[]

/-- The parts of a written name with the byte at which each starts. -/
def partsOf (raw : String) (start : Nat) : List (String × Nat) :=
  ((raw.splitOn ".").foldl (init := (([] : List (String × Nat)), start)) fun (out, k) p =>
    ((p, k) :: out, k + p.utf8ByteSize + 1)).1

/-- True if the name `short` stands anywhere in the text that Lean reads, as a part of any name. -/
def mentioned (short : String) : W (Option Nat) := do
  let f ← read
  for c in f.cmds do
    for (raw, a, _, _) in identsOf c.stx do
      let bare := raw.replace "`" "." |>.replace "«" "" |>.replace "»" ""
      if (bare.splitOn ".").contains short then return some (f.line a)
  return none

/-- The parts of the text `t` between the characters of `ends`, each with the byte at which it
starts and the character behind it. -/
def partsBetween (ends t : String) : List (String × Nat × Option Char) :=
  let rec go : List Char → String → Nat → Nat → List (String × Nat × Option Char)
    | [], part, start, _ => [(part, start, none)]
    | c :: rest, part, start, k =>
      let next := k + c.utf8Size
      if ends.contains c then (part, start, some c) :: go rest "" next next
      else go rest (part.push c) start next
  go t.toList "" 0 0

/-- The bytes at which the feature `short` stands in the text `t`, a name of a face, an edge or a
body as leancad makes them:

* `feature.face`, `feature.3.face`, `feature.inside` and `other.inside.feature.outside` where
  bodies are split, and `copies.2.feature.face` where a part is copied;
* `split.feature.face` where one tool splits a part twice; `splits` are the features that can stand
  in front like that;
* `round.feature:right&feature:top` for a face that a feature makes between others: their names,
  with colons for the full stops.

The last part of a name is the side and never a feature. -/
def featuresIn (short t : String) (splits : List String := []) : List Nat :=
  let before (p : String) : Bool := p == "inside" || p == "outside" || splits.contains p ||
    (!p.isEmpty && p.all fun c => c.isDigit || c == '-')
  let rec go : Bool → List (String × Nat × Option Char) → List Nat
    | _, [] => []
    | here, (f, k, behind) :: rest =>
      let inName := behind == some '.' || behind == some ':'
      (if here && inName && f == short then [k] else []) ++
        -- (the first part between `:` and `&` starts a name of its own)
        go (behind == some '&' || (behind == some '.' && startsJoined rest) || before f) rest
  go true (partsBetween ".:&" t)
where
  /-- True when the name of another face stands next. -/
  startsJoined : List (String × Nat × Option Char) → Bool
    | (_, _, some ':') :: _ => true
    | _ => false

/-- The name `t` of a face, an edge or a body when the feature `short` is called `to`. The names of
faces that are joined with `&` stand in their order. -/
def renamedIn (short to t : String) (splits : List String := []) : String :=
  let places := (featuresIn short t splits).toArray.qsort (· < ·)
  let (new, _) := places.foldl (init := ("", 0)) fun (out, k) p =>
    (out ++ String.Pos.Raw.extract t ⟨k⟩ ⟨p⟩ ++ to, p + short.utf8ByteSize)
  let done := places.back?.elim 0 (· + short.utf8ByteSize)
  let new := new ++ String.Pos.Raw.extract t ⟨done⟩ t.rawEndPos
  if places.isEmpty || !new.contains '&' then new else
    ".".intercalate <| (new.splitOn ".").map fun part =>
      let key (n : String) : String := n.replace ":" "."
      "&".intercalate ((part.splitOn "&").mergeSort fun a b => key a ≤ key b)

/-- True when the name `t` has names joined with `&` in which others are joined in their turn. Their
order after another name is not known. -/
def isNested (t : String) : Bool :=
  t.contains '&' && (t.splitOn ".").any fun part => (part.splitOn "&").any fun n =>
    ((n.splitOn ":").filter fun p => !p.all fun c => c.isDigit || c == '-').length > 2

/-- The `#cad` command that `s` is, also behind options for it alone, as in
`set_option cad.timeout 60000 in #cad base`. Such a command adds nothing to the file. -/
partial def cadOf? (s : Syntax) : Option Syntax :=
  if s.isOfKind `CadView.Cad.cad then some s
  else if s.isOfKind ``Command.in && s[0].isOfKind ``Command.set_option then cadOf? s[2]
  else none

/-- The names of the features of the file that make several bodies. -/
def File.splits (f : File) : List String :=
  f.cmds.toList.flatMap fun c => c.decls.toList.filterMap fun (n, _, _) => do
    guard (← gives? f.env n).several
    return lastPart n

/-- True when the function `c` takes whole names of features or of bodies: a new body has the name
of its feature. -/
def takesNames (c : Name) : Bool :=
  (`LeanKernel.Bodies).isPrefixOf c ||
    [`LeanKernel.Solid.setback, `LeanKernel.Solid.setbackOn, `LeanKernel.Solid.repeatedAlong,
      `LeanKernel.Solid.repeatedAround, `LeanKernel.Solid.repeatedSixWays].contains c

/-- The places in the texts of the file where the feature `short` stands in the name of a face, an
edge or a body, or as the whole name (`takesNames`): in literals that are arguments of a function of
leancad, and in those of `#cad`. The second array has the lines of the literals of that form
elsewhere, and the third each literal of the first with the byte at which its text starts. -/
def faceTexts (short : String) : W (Array Ref × Array Nat × Array (Nat × String)) := do
  let f ← read
  let size := short.utf8ByteSize
  let mut out := #[]
  let mut elsewhere := #[]
  let mut texts := #[]
  let splits := f.splits
  for (c, at_) in f.cmds.zipIdx do
    -- the ends of the names of leancad's functions
    let calls := (termsIn c.tree).filterMap fun (_, y, ti) =>
      (ti.expr.getAppFn.constName?).bind fun n =>
        if n.getRoot == `LeanKernel then some (y, takesNames n) else none
    -- (`kernel` has whether whole names count in the arguments of the function)
    let rec go (s : Syntax) (kernel : Option Bool) : Array (Nat × String × Option Bool) :=
      match s with
      | .node _ k args =>
        if k == strLitKind then
          match rangeOf? s, s.isStrLit? with
          | some (a, _), some t => #[(a, t, kernel)]
          | _, _ => #[]
        else
          let kernel := if k == ``Term.namedArgument && s[1].getId == `name then
              kernel.map fun _ => false
            else if k != ``Term.app then kernel else
              (rangeOf? ((args[0]?).getD .missing)).bind fun (_, b) =>
                (calls.filter (·.1 == b)).foldl (init := none) fun out (_, w) =>
                  some (w || out.getD false)
          args.attach.flatMap fun ⟨x, _⟩ => go x kernel
      | _ => #[]
    let read := (termsIn c.tree).map (·.1)
    let declares := c.stx.isOfKind ``Command.declaration || c.stx.isOfKind ``Command.in
    for (a, t, kernel) in go c.stx (if (cadOf? c.stx).isSome then some false else none) do
      let has := (partsBetween ".:&" t).any fun (p, _, c) =>
        p == short && (c == some '.' || c == some ':')
      if has && (featuresIn short t splits).isEmpty then
        elsewhere := elsewhere.push (f.line a)
      let places := if t == short && kernel == some true then [0] else featuresIn short t splits
      let kernel := kernel.isSome
      for k in places do
        -- (a literal that is not written as it reads, with an escape or a prefix, is not followed)
        let start := a + 1 + k
        if kernel && slice f.src a (a + 1 + t.utf8ByteSize) == "\"" ++ t then
          out := out.push { at_, start, stop := start + size : Ref }
          unless texts.any (·.1 == a + 1) do texts := texts.push (a + 1, t)
        else if declares && !read.contains a then
          throw s!"line {f.line a} has the name {short} in a text that Lean did not read, so it is \
            left to the text"
        else elsewhere := elsewhere.push (f.line a)
  return (out, elsewhere, texts)

/-- The lines of the comments and docstrings of the file that have the word `short`. -/
def commentsWith (short : String) : W (Array Nat) := do
  let f ← read
  let src := f.src
  let rec leaves (s : Syntax) : Array (Nat × Nat) := match s with
    | .node _ k args =>
      -- (the text of a docstring is one word of the syntax)
      if k == ``Command.docComment || k == ``Command.moduleDoc then #[]
      else args.attach.flatMap fun ⟨x, _⟩ => leaves x
    | _ => (rangeOf? s).toArray
  let code := f.cmds.flatMap fun c => leaves c.stx
  let inName (c : Char) : Bool := isIdRest c || c == '«' || c == '»'
  let mut out := #[]
  let mut k := 0
  let mut i := 0
  for part in (src.splitOn short).dropLast do
    k := k + part.utf8ByteSize
    let stop := k + short.utf8ByteSize
    let before := String.Pos.Raw.get src (String.Pos.Raw.prev src ⟨k⟩)
    let alone := (k == 0 || !inName before) &&
      (stop ≥ src.utf8ByteSize || !inName (String.Pos.Raw.get src ⟨stop⟩))
    while (code[i]?).any (·.2 ≤ k) do i := i + 1
    if alone && !(code[i]?).any (·.1 < stop) then
      let line := f.line k
      unless out.contains line do out := out.push line
    k := stop
  return out

/-- Refuses when the last part of the name of `n` stands at a place of the file that Lean resolved
neither to `n`, at one of `refs`, nor to another thing: in a definition with an error, for one. What
uses `n` is then not known. -/
def refuseUnread (n : Name) (refs : Array Ref) : W Unit := do
  let f ← read
  let short := lastPart n
  for c in f.cmds do
    let terms := termsIn c.tree
    let fields := c.tree.foldInfo (init := #[]) fun _ i out => match i with
      | .ofFieldInfo x => match rangeOf? x.stx with
        | some (a, _) => out.push a
        | none => out
      | _ => out
    for (raw, a, b, named) in identsOf c.stx do
      let unread : W Unit :=
        throw s!"line {f.line a} has the name {short} in a way that is not followed, so it is left \
          to the text"
      if raw.contains '«' || raw.startsWith "`" then
        if (raw.splitOn short).length > 1 then unread
        continue
      let here := terms.filter fun (x, y, _) => x == a && y ≤ b
      -- a name that Lean made from that of the feature
      for (_, _, ti) in here do
        if let some m := constOf? ti.expr then
          if m != n && n.isPrefixOf m && (f.commandOf? m).isNone then unread
      for (p, x) in partsOf raw a do
        if p != short || named || refs.any (·.start == x) then continue
        if here.isEmpty && !fields.contains a then unread

/-- The commands other than its own that use the feature `n`, by name, by the names of its faces or
through what they declare. -/
def usersOf (n : Name) : W (Array Nat) := do
  let f ← read
  let own := f.commandOf? n
  let refs ← refsOf n
  refuseUnread n refs
  let named := refs.map (·.at_) ++ (← faceTexts (lastPart n)).1.map (·.at_)
  let through := f.cmds.zipIdx.filterMap fun (c, i) =>
    let uses := c.decls.any fun (d, _, _) => (f.env.find? d).any fun info =>
      info.type.getUsedConstants.contains n ||
        ((info.value? (allowOpaque := true)).any (·.getUsedConstants.contains n))
    if uses then some i else none
  return ((List.range f.cmds.size).filter fun i =>
    some i != own && (named.contains i || through.contains i)).toArray

/-- A command in words: the name that it declares, or its line. -/
def File.words (f : File) (i : Nat) : String :=
  match f.cmds[i]? with
  | some c => match c.decls[0]? with
    | some (n, a, _) => s!"{lastPart n} (line {f.line a})"
    | none => s!"line {f.line c.start}"
  | none => "?"

/-- The names `l` in words. -/
def listed (l : Array String) : String := ", ".intercalate l.toList

/-- Refuses when a step names a body that the split `n` makes, as in `"n.inside"`: `n` splits the
bodies of another split after the change, or one solid in place of them, and all its bodies have
other names. Gives a remark on the texts that may name one of them. -/
def refuseBodies (n : Name) : W String := do
  let f ← read
  let (names, elsewhere, _) ← faceTexts (lastPart n)
  for r in names do
    let name := (slice f.src r.stop f.src.utf8ByteSize).takeWhile (· != '"') |>.toString
    let side := ((name.splitOn ".")[1]?).getD ""
    if side == "inside" || side == "outside" then
      throw s!"{f.words r.at_} names the body {lastPart n}{name}, and no body has that name after \
        this change, so nothing is written"
  return if elsewhere.isEmpty then "" else
    s!"The text at line {listed (elsewhere.map toString)} may name a body that has another name now"

/-- The feature that a `#cad` command shows, when its term is that name alone. -/
def shown? (c : Cmd) : Option (Name × Syntax) := do
  let s ← cadOf? c.stx
  guard s[1].isIdent
  return (← meaningOf c s[1], s[1])

/-! ### Writing -/

/-- True when `s` stands as one argument without brackets, as in `(← base).extent`. -/
def standsAlone (s : Syntax) : Bool :=
  s.isIdent || [numLitKind, scientificLitKind, strLitKind, ``Term.paren, ``Term.tuple,
    ``Term.anonymousCtor, ``Term.dotIdent, `«term[_]», ``Term.typeAscription].contains s.getKind ||
    (s.getKind == ``Term.proj && s[0].getKind == ``Term.paren)

/-- The term `s` with the text `t` as an argument. -/
def argument (s : Syntax) (t : String) : String :=
  let t := t.trimAscii.toString
  if standsAlone s then t else s!"({t})"

/-- Fails when the text from `a` to `b` has a comment. -/
def noComment (a b : Nat) : W Unit := do
  let f ← read
  let t := slice f.src a b
  if ["--", "/-"].any fun c => (t.splitOn c).length > 1 then
    throw s!"there is a comment in what would be replaced at line {f.line a}, so it is left to the \
      text"

/-- The value of the argument `a` at `st`, with its text. A feature of the file that is a result
stands there with an arrow, as in `(← base).split (← lid)`. -/
def valueOf (st : Command.State) (a : MakeArg) : W (Syntax × String) := do
  let new ← termOf st a.param a.text
  let e := unparen new
  if e.isIdent then
    if let (n, []) :: _ := meanings st e.getId then
      if (gives? (← read).env n).any (·.lifted) then
        let text := s!"← {shortName st n}"
        return (← termOf st a.param text, text)
  return (new, a.text)

/-- The edits that make the term `old` of the file the term `new`, written `text`: where both call
the same function, only the arguments that differ change. -/
partial def termEdits (old new : Syntax) (text : String) : W (Array Ed) := do
  let (o, n) := (unparen old, unparen new)
  if o == n then return #[]
  if o.isOfKind ``Term.app && n.isOfKind ``Term.app && o[0] == n[0] &&
      o[1].getNumArgs == n[1].getNumArgs &&
      !(o[1].getArgs ++ n[1].getArgs).any (·.isOfKind ``Term.namedArgument) then
    let mut out := #[]
    for (x, y) in o[1].getArgs.zip n[1].getArgs do out := out ++ (← termEdits x y text)
    return out
  let (a, b) ← rangeOf old
  noComment a b
  let some (c, d) := rangeOf? new | throw "a value has no text"
  return #[⟨a, b, argument new (slice text c d)⟩]

/-- The parameters that a call of `decl` can give, in order. For a call on a value those without the
parameter that the value takes. -/
def paramsOf (env : Environment) (decl : Name) (method : Bool) : Array Name := Id.run do
  let some info := env.find? decl | return #[]
  let mut out := #[]
  let mut e := info.type
  let mut open_ := method
  while true do
    match e.consumeMData with
    | .forallE n t b bi =>
      if bi.isExplicit then
        if open_ && t.getAppFn.isConstOf decl.getPrefix then open_ := false
        else out := out.push n
      e := b
    | _ => break
  return out

/-- An argument of a call in the text. -/
structure Given where
  /-- The parameter. -/
  param : Name
  /-- The argument as written, with its name when it has one. -/
  stx : Syntax
  /-- The value. -/
  value : Syntax
  /-- True for `(param := value)`. -/
  named : Bool

/-- The arguments of the call `call`, whose function has the parameters `params`. -/
def givenOf (call : Syntax) (params : Array Name) : W (Array Given) := do
  if call.isIdent then return #[]
  let args := call[1].getArgs
  let nameOf (a : Syntax) := a[1].getId.eraseMacroScopes
  let mut free := params
  for a in args do if a.isOfKind ``Term.namedArgument then free := free.erase (nameOf a)
  let mut out := #[]
  for a in args do
    if a.isOfKind ``Term.namedArgument then out := out.push ⟨nameOf a, a, a[3], true⟩
    else
      let some p := free[0]? | throw "this call has more arguments than its function"
      if a.isOfKind ``Term.ellipsis then throw "this call leaves arguments open"
      free := free.eraseIdxIfInBounds 0
      out := out.push ⟨p, a, a, false⟩
  return out

/-- True if a text behind `s` would go on with a part of it, as behind `f fun x => g x`. -/
partial def endsOpen (s : Syntax) : Bool :=
  [``Term.fun, ``Term.do, ``Term.let, ``Term.have, ``Term.show, ``Term.match, ``termIfThenElse,
    ``termDepIfThenElse, ``Term.byTactic, `«term_<|_», ``Term.suffices].contains s.getKind ||
  match s.getArgs.toList.reverse.find? (rangeOf? · |>.isSome) with
  | some x => endsOpen x
  | none => false

/-- True when no argument of `all` without a name is for a later one of the parameters `params` than
`g` is: without `g` it would be taken for an earlier one. -/
def isLast (params : Array Name) (all : Array Given) (g : Given) : Bool :=
  all.all fun h => h.named || params.idxOf h.param ≤ params.idxOf g.param

/-- The edit that takes the argument `g` away, with the blank before it. -/
def withoutArg (g : Given) : W Ed := do
  let src := (← read).src
  let (x, y) ← rangeOf g.stx
  noComment x y
  let before := (slice src 0 x).trimAsciiEnd.toString.utf8ByteSize
  return ⟨if (slice src before x).contains '\n' then x else before, y, ""⟩

/-- The edits that give the call `call` of `decl` the arguments `args`. Arguments that are not among
them stay. With them the parameters whose arguments change, true for those that go back to the
default, and the names in the new texts that mean something at `st`. -/
def argEdits (st : Command.State) (call : Syntax) (decl : Name) (method : Bool)
    (args : Array MakeArg) : W (Array Ed × Array (Name × Bool) × Array Name) := do
  let f ← read
  let params := paramsOf f.env decl method
  let given ← givenOf call params
  let mut out := #[]
  let mut changed := #[]
  let mut meant := #[]
  let mut added := ""
  let mut places := (given.filter (!·.named)).size
  let mut names := given.any (·.named)
  for a in args do
    let p := a.param.toName
    unless params.contains p do
      if a.dflt then continue
      throw s!"{decl} has no parameter {a.param}"
    let old? := given.find? (·.param == p)
    -- (a value that comes back as it stands may have lines and comments of its own, and what reads
    -- like the default may have another meaning here)
    if let some g := old? then
      if [← textOf g.value, ← textOf (unparen g.value)].contains a.text.trimAscii.toString then
        continue
    let a ← if old?.isNone || a.text.isEmpty then pure a else do
      let own := (identsOf (← termOf st a.param a.text)).any fun (raw, _, _, _) =>
        (meanings st raw.toName).any fun (n, _) => (f.env.getModuleIdxFor? n).isNone
      pure { a with dflt := a.dflt && !own }
    if a.dflt && (old?.isNone || a.text.isEmpty) then
      -- (an empty text is the default whatever it is, so the argument goes)
      let some g := old? | continue
      unless isLast params given g do
        throw s!"the argument {a.param} cannot go, because one without a name stands behind it"
      changed := changed.push (p, true)
      out := out.push (← withoutArg g)
      continue
    let (new, text) ← valueOf st a
    meant := meant ++ (identsOf new).filterMap fun (raw, _, _, _) =>
      if (meanings st raw.toName).isEmpty then none else some raw.toName
    changed := changed.push (p, a.dflt)
    match old? with
    | some g =>
      -- (without a name in front an argument behind it would take its place)
      if a.dflt && g.named && isLast params given g then
        out := out.push (← withoutArg g)
      else
        let es ← termEdits g.value new text
        -- (after `:=` a value needs no brackets)
        out := out ++ if !g.named then es else es.map fun e =>
          if some (e.start, e.stop) != rangeOf? g.value then e
          else { e with new := text.trimAscii.toString }
    | none =>
      if !a.named && !names && params[places]? == some p then
        added := added ++ " " ++ argument new text
        places := places + 1
      else
        added := added ++ s!" ({a.param} := {text.trimAscii})"
        names := true
  unless added.isEmpty do
    if endsOpen call then
      throw "the last argument of this call has no brackets, so nothing is written behind it"
    let (_, y) ← rangeOf call
    out := out.push ⟨y, y, added⟩
  return (out, changed, meant)

/-- The text of a call with the arguments `args`; `fn` is the function as it is written. -/
def callText (st : Command.State) (fn : String) (decl : Name) (method : Bool)
    (args : Array MakeArg) : W String := do
  let params := paramsOf (← read).env decl method
  if params.isEmpty then throw s!"this file does not know {decl}"
  let mut out := fn
  let mut next := 0
  for a in args do
    if a.dflt then continue
    let p := a.param.toName
    unless params.contains p do throw s!"{decl} has no parameter {a.param}"
    let (t, text) ← valueOf st a
    if !a.named && params[next]? == some p then
      out := out ++ " " ++ argument t text
      next := next + 1
    else out := out ++ s!" ({a.param} := {text.trimAscii})"; next := params.size
  return out

/-- How the feature `n` stands in an operation: with an arrow when it is a result. -/
def operandText (st : Command.State) (n : Name) : W String := do
  let some g := gives? (← read).env n | throw s!"{n} is not a solid"
  let short := shortName st n
  return if g.lifted then s!"(← {short})" else short

/-- The word before the value of a feature, where leancad has it. -/
def featureWord (env : Environment) : String :=
  if env.contains `LeanKernel.feature then "feature " else ""

/-- A name for a body in `fun s => s.f a b` that none of the texts `args` has. -/
def bodyWord (st : Command.State) (args : Array MakeArg) : W String := do
  let mut used := #[]
  for a in args do
    if !a.text.isEmpty then
      used := used ++ (identsOf (← termOf st a.param a.text)).map fun (raw, _, _, _) =>
        raw.toName.getRoot.toString
  return (["s", "body", "body'", "body''"].find? (!used.contains ·)).getD "body_"

/-- The names of bodies as the first argument of `on` or `onEach`, with that word. -/
def onText (bodies : Array String) : String × String :=
  match bodies with
  | #[b] => ("on", b.quote)
  | bs => ("onEach", s!"[{", ".intercalate (bs.map String.quote).toList}]")

/-- True when the new part of the operation `m` goes into bodies, by one of `toolWords`: its earlier
feature has several, or it becomes a body itself. -/
def Make.intoBodies (env : Environment) (m : Make) : Bool :=
  !m.sign.isEmpty && (m.sign == "+" || (gives? env m.input.toName).any (·.several))

/-- The function that the operation `m` calls, as its text names it. -/
def fnText (st : Command.State) (m : Make) : String :=
  let decl := m.decl.toName
  if m.method then lastPart decl else if m.on.isEmpty then shortName st decl
  else s!"{shortName st m.on.toName}.{lastPart decl}"

/-- The value for the operation `m` with the call `call`. -/
def valueText (st : Command.State) (m : Make) (call : String) : W String := do
  let env := (← read).env
  let word := featureWord env
  let lifted := !m.decl.isEmpty && (callGives? env m.decl.toName).any (·.lifted)
  if m.method then
    let input ← operandText st m.input.toName
    if m.bodies.isEmpty then return s!"{word}do {input}.{call}"
    let (on, names) := onText m.bodies
    let s ← bodyWord st m.args
    return s!"{word}do {input}.{on} {names} fun {s} => {s}.{call}"
  if m.sign.isEmpty then
    if lifted then return if word.isEmpty then call else s!"{word}do {call}"
    return if word.isEmpty then s!".ok ({call})" else s!"{word}do return {call}"
  let right ← if !m.other.isEmpty then operandText st m.other.toName else
    pure (if lifted then s!"(← {call})" else call)
  if m.intoBodies env then
    let some (fn, _) := toolWords.find? (·.2 == m.sign) | throw s!"{m.sign} is no sign"
    let right := if m.other.isEmpty && !lifted then s!"({call})" else right
    let input ← operandText st m.input.toName
    let names := s!"[{", ".intercalate (m.bodies.map String.quote).toList}]"
    return s!"{word}do {input}.{fn} " ++ if m.sign == "∪" then
        s!"{(m.bodies[0]?.getD "").quote} {right}"
      else if m.bodies.isEmpty then right else s!"{right} (only := {names})"
  return s!"{word}do return {← operandText st m.input.toName} {m.sign} {right}"

/-- Why the feature `n` cannot be used at a place above it. -/
def belowText (n : Name) : String :=
  s!"{lastPart n} stands below this place in the file, so it cannot be used here"

/-- What the refusals say of a change of the edges or faces of the recipe in floating point `n`. -/
def floatsText (n : Name) : String :=
  s!"{lastPart n} is approximate: it is computed in floating point, and its edges and faces cannot \
    be changed. Change those of the solids in it before they are put together"

/-- `m` with the function for the kind of its input: `Bodies.split` for a part of several bodies. Of
bodies that are picked, each is changed as a solid. -/
def Make.settled (env : Environment) (m : Make) : Make :=
  if m.method && !m.several.isEmpty && m.bodies.isEmpty &&
      (gives? env m.input.toName).any (·.several) then
    { m with decl := m.several } else m

/-- Refuses a request that does not hang together, an operation on another kind of part than its
input is, and a feature or a sketch that stands below the command number `k` or in it. -/
def checkMake (m : Make) (k : Nat) : W Unit := do
  let f ← read
  unless ["", "∪", "\\", "∩", "+"].contains m.sign do throw s!"{m.sign} is no sign between solids"
  if (m.method || !m.sign.isEmpty) && m.input.isEmpty then throw "pick the feature to change"
  if m.sign.isEmpty && !m.method && !m.input.isEmpty then throw "a feature is given without a use"
  if m.decl.isEmpty && (m.sign.isEmpty || m.other.isEmpty) then throw "pick the second feature"
  for n in [m.input, m.other] do
    if n.isEmpty then continue
    let n := n.toName
    let some g := gives? f.env n | throw s!"{lastPart n} is not a solid of this file"
    if g == .sketch && (!m.sign.isEmpty || m.method) then
      throw s!"{lastPart n} is a sketch, not a solid"
    if m.intoBodies f.env then
      unless f.env.contains (`LeanKernel.Bodies ++ `cutBy) do
        throw "this version of leancad has no operations on several bodies"
      if g == .built then
        throw s!"{lastPart n} is approximate: it is computed in floating point, and is no body"
      if m.input.toName != n && g.several then
        throw s!"{lastPart n} has several bodies, and only the first feature can have them"
      if m.sign == "∪" && m.bodies.size != 1 then
        throw s!"{lastPart m.input.toName} has several bodies: pick the one that it is joined to"
    if m.method then
      if g == .built then throw (floatsText n)
      let onOne := m.decl.toName.getPrefix != `LeanKernel.Bodies
      if g.several && onOne && m.bodies.isEmpty then
        throw s!"{lastPart n} has several bodies: pick those that change"
      if !g.several && !onOne then throw s!"{lastPart n} is one solid, and this works on several"
      if !g.several && !m.bodies.isEmpty then
        throw s!"{lastPart n} is one solid, so no body of it can be picked"
    if let some i := f.commandOf? n then
      if i ≥ k then throw (belowText n)
  unless m.on.isEmpty do
    let n := m.on.toName
    unless (f.env.find? n).any (·.type.consumeMData.isConstOf m.decl.toName.getPrefix) do
      throw s!"{lastPart n} is not a sketch of this file"
    if let some i := f.commandOf? n then
      if i ≥ k then throw (belowText n)

/-- Elaborates the text `text` of the definition number `k`, whose name is at `name` there, under
another name after `env`. Refuses a definition that needs something that stands below it. -/
def tryChanged (k : Nat) (text : String) (name : Nat × Nat) (env : Environment) : W Unit := do
  let f ← read
  let st ← scopeAt k env
  let mut fresh := "cadTrial"
  while !(meanings st fresh.toName).isEmpty do fresh := fresh ++ "'"
  let text := slice text 0 name.1 ++ fresh ++ slice text name.2 text.utf8ByteSize
  let st' ← trial st text
  -- (the trial stands after the whole file, the definition does not)
  let ns := (st.scopes.head?.map (·.currNamespace)).getD .anonymous
  let some info := st'.env.find? (ns ++ fresh.toName) | return
  let used := info.type.getUsedConstants ++ ((info.value?).elim #[] (·.getUsedConstants))
  for n in used do
    if let some i := f.commandOf? n then
      if i ≥ k then throw (belowText n)

/-- The edits `es` in order, those that touch as one; or a refusal when two of them are about one
place. -/
def ordered (es : Array Ed) : W (Array Ed) := do
  let es := es.qsort fun a b => a.start < b.start || (a.start == b.start && a.stop < b.stop)
  let mut out : Array Ed := #[]
  for e in es do
    let some last := out.back? | out := out.push e; continue
    if e.start < last.stop || (e.start == last.start && e.stop == last.stop) then
      throw "two changes meet at one place"
    if e.start == last.stop then out := out.pop.push ⟨last.start, e.stop, last.new ++ e.new⟩
    else out := out.push e
  return out

/-- Tries the definition of the command number `k` with the edits `es`, which are inside it. -/
def tryEdits (ft : Feat) (es : Array Ed) (env : Environment) : W Unit := do
  let f ← read
  let es ← ordered es
  let text := applied f.src es ft.cmd.start ft.cmd.stop
  let before := es.filter (·.stop ≤ ft.name.1)
  let moved := (applied f.src before ft.cmd.start ft.name.1).utf8ByteSize
  tryChanged ft.at_ text (moved, moved + (ft.name.2 - ft.name.1)) env

/-- The edit that puts the feature `new` where the feature `ft` takes `o`. -/
def swapEdit (st : Command.State) (o : Operand) (new : Name) (gives : Gives) : W Ed := do
  if o.lifted == gives.lifted then
    let (a, b) ← rangeOf o.ident
    return ⟨a, b, shortName st new⟩
  let (a, b) ← rangeOf o.whole
  noComment a b
  let short := shortName st new
  return ⟨a, b, if gives.lifted then s!"(← {short})" else short⟩

/-- The features that the term `s` of the command `c` names as a whole or in its parts. -/
partial def operandsIn (f : File) (c : Cmd) (s : Syntax) : Array Operand :=
  match operand? f c s with
  | some o => #[o]
  | none => s.getArgs.flatMap (operandsIn f c)

/-- The places where the feature `ft` takes the feature `n`: as what it changes, and in the
arguments of its call. Refused when it names `n` anywhere else. -/
def operandsOf (ft : Feat) (n : Name) : W (Array Operand) := do
  let f ← read
  let own : String :=
    s!"{f.words ft.at_} uses {lastPart n} in code of its own, so it is left to the text"
  let some b := ft.body? | throw own
  let inCall := match b.call? with
    | some call =>
      if b.on?.isSome && !b.method then operandsIn f ft.cmd call else
      if call.isIdent then #[] else
        operandsIn f ft.cmd ((b.on?.map (·.1)).getD call)[1]
    | none => #[]
  let os := ((#[b.instead?, b.input?, b.other?].filterMap id) ++ inCall).filter (·.decl == n)
  let refs := (← refsOf n).filter (·.at_ == ft.at_)
  let through := (os.filterMap fun o => (rangeOf? o.ident).map (·.2))
  unless !os.isEmpty && refs.all fun r => through.contains r.stop do
    throw own
  return os

/-- The edits that give the feature `ft` the feature `new` in place of `old`. -/
def reconnect (ft : Feat) (old new : Name) (gives : Gives) (env : Environment) : W (Array Ed) := do
  let st ← scopeAt ft.at_ env
  let edits ← (← operandsOf ft old).mapM fun o => do
    -- (`suppressed` takes a result by its name alone)
    if rangeOf? o.whole == (ft.body?.bind (·.instead?)).bind (rangeOf? ·.whole) then
      unless gives.lifted do throw s!"{lastPart ft.decl} is switched off: switch it on first"
      let (a, b) ← rangeOf o.ident
      return ⟨a, b, shortName st new⟩
    swapEdit st o new gives
  tryEdits ft edits env
  return edits

/-- Refuses `name` as the name of a definition at `st`: it is no plain name, or it stands in the
file or in a library already. -/
def checkName (st : Command.State) (name : String) : W Unit := do
  let s := (identFn).run (mkInputContext name "<name>") (parserContext st) (getTokenTable st.env)
    (mkParserState name)
  let plain := s.allErrors.isEmpty && s.pos.byteIdx == name.utf8ByteSize &&
    s.stxStack.back.isIdent && !name.any (fun c => c == '.' || c == '«' || c == '»')
  unless plain && !name.startsWith "_" && name.length ≤ 64 do
    throw s!"{if name.isEmpty then "an empty text" else name} is not a name for a feature: use \
      letters, digits and _, and start with a letter"
  if let some line := ← mentioned name then
    throw s!"the name {name} is used already, at line {line}"
  let ns := (st.scopes.head?.map (·.currNamespace)).getD .anonymous
  unless (meanings st name.toName).isEmpty && !st.env.contains (ns ++ name.toName) do
    throw s!"the name {name} is taken by a library that this file imports"

/-- The first free name `stem1`, `stem2`, … at `st`. -/
def freshName (st : Command.State) (stem : String) : W String := do
  for i in [1:10000] do
    let name := s!"{stem}{i}"
    if ← (do checkName st name; return true : W Bool) <|> pure false then return name
  throw "no free name was found"

/-! ### The places of definitions -/

/-- The end of the line on which the command `c` ends, after the comments behind it. -/
def endOfLine (c : Cmd) : W Nat := do
  let f ← read
  let src := f.src
  let rec go (k : Nat) : Nat → W Nat
    | 0 => return k
    | fuel + 1 => do
      let ch := String.Pos.Raw.get src ⟨k⟩
      if k ≥ src.utf8ByteSize || ch == '\n' then return k
      if ch.isWhitespace then return ← go (k + ch.utf8Size) fuel
      if slice src k (k + 2) == "--" then return lineEnd src k
      if opensComment src k then return ← go (afterComment src (k + 2)) fuel
      throw s!"something else stands behind the definition at line {f.line k}, so it is left to \
        the text"
  go c.stop src.utf8ByteSize

/-- The byte after the blank text that starts at `i`. -/
partial def afterSpace (src : String) (i : Nat) : Nat :=
  let c := String.Pos.Raw.get src ⟨i⟩
  if i < src.utf8ByteSize && c.isWhitespace then afterSpace src (i + c.utf8Size) else i

/-- True if the line that starts at the byte `k` is blank or the text ends there. -/
def blankLine (src : String) (k : Nat) : Bool := Id.run do
  let mut k := k
  while k < src.utf8ByteSize do
    let c := String.Pos.Raw.get src ⟨k⟩
    if c == '\n' then return true
    unless c.isWhitespace do return false
    k := k + c.utf8Size
  return true

/-- The definition `name` with the value `value`, in lines of at most 100 characters where the value
leaves a choice. -/
def definitionText (name type value : String) (opens : Bool) : String :=
  let head := s!"def {name} : {type} :="
  let body := if head.length + 1 + value.length ≤ 100 then s!"{head} {value}" else
    s!"{head}\n  {value}"
  if opens then "open LeanKernel Solid in\n" ++ body else body

/-! ### What the text means after the edits

The edits are put into the text, and the commands that they can reach are elaborated again, each in
the environment that it has in the file. Then every definition of the file is compared with what it
was: its type and its value are the same, but for what was asked. -/

/-- The parts of a call that may differ after a change of arguments. -/
structure CallRule where
  /-- The function. -/
  decl : Name
  /-- The parameters whose arguments were changed, true for those that go back to the default. -/
  params : Array (Name × Bool)
  /-- True when the value that the function is applied to was changed too. -/
  self : Bool := false

/-- What two terms are compared under. -/
structure Rule where
  /-- The environment of the old term. -/
  old : Environment
  /-- That of the new term. -/
  new : Environment
  /-- The new name of a constant. -/
  name : Name → Name := id
  /-- True for the features that a `do` block reads with an arrow. -/
  isFeature : Name → Bool := fun _ => false
  /-- The new text of a literal, where it may have one. -/
  text? : String → Option String := fun _ => none
  /-- The call with other arguments. -/
  call? : Option CallRule := none
  /-- True to take an argument with an arrow in it and one without in the same way. -/
  steps : Bool := false
  /-- The names that definitions have in the text, in the old one and in the new one. -/
  typed : Std.HashSet Name := {}
  /-- True to take a call for one solid and the call for several bodies that it is as the same. -/
  counts : Bool := false

/-- `e` where a step of a `do` block that only reads a feature, `let x ← base; b`, is `b` with
`base` in the place of `x`. A feature with an arrow and one without are then taken in the same
way. With `steps` the same is done with each step whose value is used: an argument with an arrow in
it is a step before the call. -/
partial def flat (isFeature : Name → Bool) (e : Expr) (steps := false) : Expr := e.replace fun s =>
  if !s.isAppOfArity ``Bind.bind 6 then none else
    let (x, g) := ((s.getArg! 4).consumeMData, (s.getArg! 5).consumeMData)
    if g.isLambda && (x.constName?.any isFeature || steps && g.bindingBody!.hasLooseBVar 0) then
      some (flat isFeature (g.bindingBody!.instantiate1 x) steps)
    else none

/-- True for a name that has the form of those that Lean makes for its own use. The name of a
`private` definition is judged by what stands in the text. -/
def isOwn (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternalDetail || isReservedName env n

/-- True for the constants that Lean makes for its own use, whose names can have other numbers. A
name that the text gives to a definition is none, whatever its form. -/
def Rule.isOwn (r : Rule) (env : Environment) (n : Name) : Bool :=
  let rec typed? : Name → Option Name
    | .anonymous => none
    | m@(.str p _) | m@(.num p _) => if r.typed.contains m then some m else typed? p
  match typed? n with
  | some p => (n.replacePrefix p .anonymous).isInternalDetail || isReservedName env n
  | none => Write.isOwn env n

/-- The old term `e` as it is expected in the new text, but for the names of constants that Lean
made. -/
def Rule.expected (r : Rule) (e : Expr) : Expr := (flat r.isFeature e r.steps).replace fun
  | .const m us =>
    if r.isOwn r.old m || r.name m == m then none else some (.const (r.name m) us)
  | _ => none

/-- The parameters of the function of type `t`: name, kind and type. -/
def binders (t : Expr) : Array (Name × BinderInfo × Expr) := Id.run do
  let mut out := #[]
  let mut e := t.consumeMData
  while e.isForall do
    out := out.push (e.bindingName!, e.bindingInfo!, e.bindingDomain!)
    e := e.bindingBody!.consumeMData
  return out

/-- The call `e` for one solid as the call of `decl` for several bodies that it is by its
definition, as `s.split tool` is `(Bodies.mk [.of "" s]).split tool`: the solid, the arguments of
`decl`, and the place of the bodies among them. -/
def asSeveral? (env : Environment) (e : Expr) (decl : Name) : Option (Expr × Array Expr × Nat) := do
  let one ← e.getAppFn.constName?
  guard (one != decl && one.getRoot == `LeanKernel && decl.getRoot == `LeanKernel)
  let .defnInfo info ← env.find? one | none
  guard info.levelParams.isEmpty
  let selfOf (t : Expr) (type : Name) : Option Nat := do
    let bs := binders t
    let i ← bs.findIdx? (·.2.1.isExplicit)
    guard ((← bs[i]?).2.2.consumeMData.isConstOf type)
    return i
  let args := e.getAppArgs
  let i ← selfOf info.type `LeanKernel.Solid
  let solid ← args[i]?
  let mark := mkConst `one
  let whole := (info.value.beta (args.set! i mark)).consumeMData
  guard (whole.getAppFn.isConstOf decl)
  let j ← selfOf (← env.find? decl).type `LeanKernel.Bodies
  let ys := whole.getAppArgs
  let has (y : Expr) : Bool := (y.find? (· == mark)).isSome
  guard (ys[j]?.any has && (ys.filter has).size == 1)
  return (solid, ys, j)

/-- The name that the term `e` is the literal of, as `decl_name%` writes it. -/
def nameLit? (e : Expr) : Option Name := e.name?.orElse fun _ => do
  let .str p s ← e.getAppFn.constName? | none
  guard (p == ``Name && s.startsWith "mkStr" && !e.getAppArgs.isEmpty)
  e.getAppArgs.foldlM (init := .anonymous) fun n a => do
    let .lit (.strVal t) := a.consumeMData | none
    return .str n t

mutual

/-- True if the new term `b` is the old term `a` under the rule `r`. The state has the pairs of
constants made by Lean that were compared. -/
partial def sameTerm (r : Rule) (a b : Expr) : StateM (Std.HashSet (Name × Name)) Bool := do
  let (a, b) := (a.consumeMData, b.consumeMData)
  -- (a definition of a trial beside the file has its name there in it)
  if let (some m, some n) := (nameLit? a, nameLit? b) then if n == r.name m then return true
  match a, b with
  | .const m us, .const n vs => return us == vs && (← sameConst r m n)
  | .lit (.strVal s), .lit (.strVal t) => return s == t || r.text? s == some t
  | .app .., .app .. =>
    -- (the term that stands for an error has the place of the error in it)
    if a.getAppFn.isConstOf ``sorryAx && b.getAppFn.isConstOf ``sorryAx then return true
    let (xs, ys) := (a.getAppArgs, b.getAppArgs)
    if r.counts then
      if let some (x, us, j) := b.getAppFn.constName?.bind (asSeveral? r.old a) then
        return ← sameArgs r (us.set! j x) ys
      if let some (y, vs, j) := a.getAppFn.constName?.bind (asSeveral? r.new b) then
        return ← sameArgs r xs (vs.set! j y)
    if let some c := r.call? then
      if xs.size == ys.size && a.getAppFn.isConstOf c.decl && b.getAppFn.isConstOf c.decl then
        return ← sameCall { r with call? := none } c xs ys
    return (← sameTerm r a.getAppFn b.getAppFn) && (← sameArgs r xs ys)
  | .lam _ t x _, .lam _ u y _ | .forallE _ t x _, .forallE _ u y _ =>
    return (← sameTerm r t u) && (← sameTerm r x y)
  | .letE _ t v x _, .letE _ u w y _ =>
    return (← sameTerm r t u) && (← sameTerm r v w) && (← sameTerm r x y)
  | .proj s i x, .proj t j y => return (s == t || r.name s == t) && i == j && (← sameTerm r x y)
  | _, _ => return a == b

/-- True if the new terms `ys` are the old terms `xs`, one by one. -/
partial def sameArgs (r : Rule) (xs ys : Array Expr) :
    StateM (Std.HashSet (Name × Name)) Bool := do
  unless xs.size == ys.size do return false
  for (x, y) in xs.zip ys do unless ← sameTerm r x y do return false
  return true

/-- True if the new constant `n` is the old constant `m`. -/
partial def sameConst (r : Rule) (m n : Name) : StateM (Std.HashSet (Name × Name)) Bool := do
  unless r.isOwn r.old m && r.isOwn r.new n do return m == n
  if m == n && (r.old.getModuleIdxFor? m).isSome then return true
  if (← get).contains (m, n) then return true
  modify (·.insert (m, n))
  let (some i, some j) := (r.old.find? m, r.new.find? n) | return false
  unless ← sameTerm r (r.expected i.type) (flat r.isFeature j.type) do return false
  match i, j with
  | .thmInfo _, .thmInfo _ => return true
  | _, _ => match i.value? (allowOpaque := true), j.value? (allowOpaque := true) with
    | some v, some w => sameTerm r (r.expected v) (flat r.isFeature w)
    | none, none => return true
    | _, _ => return false

/-- True if the arguments `ys` of the function of `c` are `xs` but for those that `c` names. -/
partial def sameCall (r : Rule) (c : CallRule) (xs ys : Array Expr) :
    StateM (Std.HashSet (Name × Name)) Bool := do
  let some info := r.new.find? c.decl | return false
  let bs := binders info.type
  let mut free : Array Nat := #[]
  let mut self := c.self
  for i in [0:xs.size] do
    let some (n, bi, t) := bs[i]? | return false
    if self && bi.isExplicit && t.getAppFn.isConstOf c.decl.getPrefix then
      self := false; free := free.push i; continue
    if let some (_, toDefault) := c.params.find? (·.1 == n) then
      if toDefault then
        let some d := t.getOptParamDefault? | return false
        unless flat r.isFeature (d.instantiateRevRange 0 i ys) r.steps == ys[i]! do return false
      free := free.push i; continue
    if ← sameTerm r xs[i]! ys[i]! then continue
    -- (a default that follows from other arguments changes with them)
    if let some d := t.getOptParamDefault? then
      if flat r.isFeature (d.instantiateRevRange 0 i xs) r.steps == xs[i]! &&
          flat r.isFeature (d.instantiateRevRange 0 i ys) r.steps == ys[i]! then continue
    -- (what Lean itself fills in follows the arguments that it is about)
    unless (!bi.isExplicit || t.isAppOf ``autoParam) &&
        free.any (fun k => t.hasLooseBVar (i - 1 - k)) do return false
    free := free.push i
  return true

end

/-- The errors of `ms` in words. -/
def errorsIn (ms : MessageLog) : IO (Array String) := do
  let es := ms.toArray.filter (·.severity == .error)
  es.mapM fun m => return (← m.data.toString).trimAscii.toString

/-- Elaborates the command `stx` after `st` and gives the state and the errors. With a limit `ms` it
is given up after that many milliseconds, and then there is no state. -/
def step (st : Command.State) (stx : Syntax) (ms : Nat := 0) :
    W (Option Command.State × Array String) := do
  let f ← read
  let token ← IO.CancelToken.new
  let over ← IO.mkRef false
  if ms > 0 then
    discard <| IO.asTask (prio := .dedicated) do
      let stop := (← IO.monoMsNow) + ms
      while (← IO.monoMsNow) < stop do
        IO.sleep 20
        if ← over.get then return
      token.set
  let ctx : Command.Context :=
    { fileName := "<part>", fileMap := f.map, snap? := none, cancelTk? := some token }
  let st := { st with messages := {}, infoState := { enabled := true } }
  let act : Command.CommandElabM Unit := try Command.elabCommand stx catch e => logException e
  let r ← ((act.run ctx).run st).toBaseIO
  let late ← token.isSet
  over.set true
  if late then return (none, #[])
  match r with
  | .ok (_, st) => return (some st, ← errorsIn st.messages)
  | .error e =>
    let words : String ← try e.toMessageData.toString catch _ => pure "no reason"
    return (some st, #[words])

/-- The environment that `t` records last. -/
def environmentOf? : InfoTree → Option Environment
  | .context (.commandCtx c) _ => some c.env
  | .context _ t => environmentOf? t
  | _ => none

/-- The namespace in which a file is tried whose state before the first command is not known: that
command is then a definition, and all definitions are there already. -/
def trialRoot : Name := `cadTrial

/-- The name `n` with `f` done to what stands of it in the text, behind the prefix that Lean gives
to the name of a `private` definition. -/
def underPrivate (f : Name → Name) (n : Name) : Name :=
  let rec before : Name → Name → Name
    | n, .anonymous => n
    | n, .str p _ | n, .num p _ => before n.getPrefix p
  let short := privateToUserName n
  if isPrivateName n then (f short).replacePrefix .anonymous (before n short) else f n

/-- The name `n` in the namespace `root`, as Lean gives it to a definition that stands there. -/
def inside (root n : Name) : Name := underPrivate (·.replacePrefix .anonymous root) n

/-- The name `n` as it is without the namespace `root`; `none` when it is not in it. -/
def outside? (root n : Name) : Option Name :=
  if !root.isPrefixOf (privateToUserName n) then none else
    some (underPrivate (·.replacePrefix root .anonymous) n)

/-- The state before the command number `k` for a new trial of the file from there, with the
namespace of the trial: `trialRoot` or none. Nothing is compiled in it, no solid is computed, and
nobody reads its warnings. -/
def stateBefore (k : Nat) : W (Command.State × Name) := do
  let f ← read
  let st ← scopeAt k f.env
  let env? := do environmentOf? (← f.cmds[← if k > 0 then some (k - 1) else none]?).tree
  let root := if env?.isSome then .anonymous else trialRoot
  let quiet (s : Command.Scope) : Command.Scope :=
    { s with isNoncomputable := true, opts := s.opts.setBool `linter.all false
             currNamespace := root ++ s.currNamespace }
  let env := env?.getD (f.env.registerNamespace root)
  return ({ st with env, scopes := st.scopes.map quiet }, root)

/-- The definition or theorem that `c` is, when it is one with nothing before it but its docstring:
its syntax, and true for a theorem. -/
def plainDecl? (c : Cmd) : Option (Syntax × Bool) := do
  guard (c.stx.isOfKind ``Command.declaration)
  let d := c.stx[1]
  guard (d.isOfKind ``Command.definition || d.isOfKind ``Command.theorem)
  let isTheorem := d.isOfKind ``Command.theorem
  guard (isTheorem || c.stx[0].getArgs.toList.tail.all (·.getNumArgs == 0))
  return (d, isTheorem)

/-- `env` with the constant `n` of the file as it is, after the constants that it needs; `none` when
it is of a kind that has to be elaborated. A theorem comes without its proof. The constants have the
names `name` in `env`. -/
partial def carried (file : Environment) (name : Name → Name) (n : Name) (env : Environment) :
    Option Environment := do
  if env.contains (name n) then return env
  let info ← file.find? n
  let add (env : Environment) (needs : Array Name) (d : Declaration) : Option Environment := do
    let mut env := env
    for m in needs do if m != n && !env.contains (name m) then env := ← carried file name m env
    -- (it has no compiled code, which the compiler has to know)
    return addNoncomputable (← (env.addDeclCore 0 0 d none (doCheck := false)).toOption) (name n)
  let there (e : Expr) : Expr := e.replace fun
    | .const m us => if name m == m then none else some (.const (name m) us)
    | _ => none
  match info with
  | .thmInfo v =>
    add env v.type.getUsedConstants (.axiomDecl
      { name := name n, levelParams := v.levelParams, type := there v.type, isUnsafe := false })
  | .defnInfo v =>
    guard (v.safety == .safe && v.all.length ≤ 1)
    add env (v.type.getUsedConstants ++ v.value.getUsedConstants) (.defnDecl
      { v with name := name n, type := there v.type, value := there v.value, all := [name n] })
  | _ => none

/-- The operation that the definition of `n` in `c` is, is the one that `m` says. The features of
the file have the names `name` in `env`. -/
def isMake (env : Environment) (name : Name → Name) (c : Cmd) (n : Name) (m : Make) : W Bool := do
  let f ← read
  let ft ← withReader (fun _ => { f with env, cmds := #[c] }) (featOf n)
  let some b := ft.body? | return false
  let name? (s : String) : Option Name := if s.isEmpty then none else some (name s.toName)
  let call := match b.call? with
    | none => m.decl.isEmpty
    | some s => (termsIn c.tree).any fun (_, y, ti) =>
      ti.expr.getAppFn.isConstOf m.decl.toName && some y == (rangeOf? s).map (·.2) &&
        (m.on.isEmpty || ti.expr.getAppArgs.any (·.isConstOf (name m.on.toName)))
  return b.inner?.isNone && b.sign == m.sign && b.method == m.method && call &&
    ((b.on?.map (·.2)).getD #[]) == m.bodies &&
    b.input?.map (·.decl) == name? m.input && b.other?.map (·.decl) == name? m.other

/-- `s`, or `#check t` for `#eval t` and `#eval! t`, also behind `in`. -/
partial def looked (s : Syntax) : Syntax :=
  if s.isOfKind ``Command.in then s.setArg 2 (looked s[2])
  else if s.isOfKind ``Command.eval || s.isOfKind ``Command.evalBang then
    .node .none ``Command.check #[mkAtomFrom s "#check", s[1]]
  else s

/-- The word of a command that runs a program of the file, `run_cmd`, `run_elab` or `run_meta`, also
behind `in`. -/
partial def runs? (s : Syntax) : Option String :=
  if s.isOfKind ``Command.in then runs? s[2]
  else if s.isOfKind ``runCmd then some "run_cmd"
  else if s.isOfKind ``runElab then some "run_elab"
  else if s.isOfKind ``runMeta then some "run_meta"
  else none

/-- The definition `d`, a part of a declaration, with `sorry` as its value. -/
def withoutProof (d : Syntax) : Syntax :=
  let hole := .node .none ``Term.sorry #[mkAtomFrom d "sorry"]
  d.setArg 3 <| .node .none ``Command.declValSimple
    #[mkAtomFrom d ":=", hole, .node .none ``Termination.suffix #[mkNullNode, mkNullNode],
      mkNullNode]

/-- How long the proofs of a file are tried after a change of a name, in milliseconds. -/
def proofPatience : Nat := 8000

/-- Refuses the edits `es` when a definition of the file would mean something else after them than
`aim` says, or could not be read any more. Gives what the user should know. The proofs that name a
renamed feature are tried for `patience` milliseconds; the statements of all are compared. A command
that runs a program (`runs?`) is read and not run, and the answer names it; the edits are refused
when it brings a definition, since that one is then missing.

With `carry` the definitions that the edits cannot reach are taken as they are, without compiled
code. A command that runs one of them, as `example : four = 4 := by native_decide`, fails then, and
all is tried again with every definition elaborated. -/
partial def meansTheSame (es : Array Ed) (aim : Aim) (patience : Nat := proofPatience)
    (carry : Bool := true) : W String := do
  let f ← read
  let some e0 := es[0]? | return ""
  let src := f.src
  let new := applied src es 0 src.utf8ByteSize
  let moved (k : Nat) : Nat := es.foldl (init := k) fun out e =>
    if e.stop ≤ k then out + e.new.utf8ByteSize - (e.stop - e.start) else out
  let after : File := { f with map := new.toFileMap }
  let n := aim.feature
  let isRename := aim matches .renamed ..
  let short := lastPart n
  -- (an edit that starts where a command stops does not reach it if the new text goes on at the
  -- start of a line; an argument added at the end of the command does reach it)
  let on := afterBlank new e0.start
  let apart := on > e0.start && String.Pos.Raw.get? new ⟨on - 1⟩ == some '\n'
  let first := (f.cmds.findIdx? fun c => c.stop > e0.start || c.stop == e0.start && !apart).getD
    f.cmds.size
  let (st0, root) ← stateBefore first
  -- the constants of the file from there on, each with the definition of the text that it is of
  let mut declared : Std.HashSet Name := {}
  for c in f.cmds[first:] do for (d, _, _) in c.decls do declared := declared.insert d
  let rec within? : Name → Option Name
    | .anonymous => none
    | m@(.str p _) | m@(.num p _) => if declared.contains m then some m else within? p
  let mut consts : Array ConstantInfo := #[]
  let mut users : Std.HashSet Name := {}
  for (c, info) in f.env.constants.map₂.toList do
    -- (in a trial beside the file only what comes from the file can be told from the rest)
    if if root.isAnonymous then st0.env.contains c else (within? c).isNone then continue
    consts := consts.push info
    if let some o := within? c then
      let used := info.type.getUsedConstants ++
        ((info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants))
      if !n.isAnonymous && used.any (n.isPrefixOf ·) then users := users.insert o
  let there (m : Name) : Name :=
    if root.isAnonymous || (within? m).isNone then m else inside root m
  -- the file after the edits, from there on
  let mut st := st0
  let input := mkInputContext new "<part>"
  let (_, header, _) ← Parser.parseHeader input
  let mut at_ := if first == 0 then header.pos.byteIdx else (f.cmds[first - 1]?).elim 0 (·.stop)
  let mut made : Array Cmd := #[]
  let mut kept : Std.HashSet Name := {}
  let mut left := patience
  let mut untried : Array String := #[]
  let mut notRun : Array String := #[]
  let lineOf (k : Nat) : Nat := (after.map.toPosition ⟨k⟩).line
  for k in [first:f.cmds.size + 1] do
    let c? := f.cmds[k]?
    let stop := c?.elim new.utf8ByteSize fun c => moved c.start
    let gone := c?.any fun c => es.any fun e => e.start ≤ c.start && c.stop ≤ e.stop
    -- commands that the edits bring
    if !gone then
      repeat
        let next := afterBlank new at_
        if next ≥ stop then break
        let (stx, _, ms) := parseCommand input (parserContext st) { pos := ⟨next⟩ } {}
        unless !ms.hasErrors && !isTerminalCommand stx && (rangeOf? stx).any (·.2 ≤ stop) do
          throw s!"Lean does not read the new text at line {lineOf next}"
        let (some st', errs) ← withReader (fun _ => after) (step st stx) | throw "no state"
        if let some e := errs[0]? then
          if carry && !kept.isEmpty then return ← meansTheSame es aim patience false
          throw s!"Lean does not accept it: {e}"
        st := st'
        for tree in st.infoState.trees do
          made := made.push { stx, tree, start := next, stop := next, decls := #[] }
        at_ := (rangeOf? stx).elim stop (·.2)
    let some c := c? | break
    if gone then continue
    let start := moved c.start
    let touched := es.any fun e => e.start ≤ c.stop && c.start ≤ e.stop
    let uses := c.decls.any fun (d, _, _) => users.contains d
    let plain? := plainDecl? c
    let isTheorem := plain?.any (·.2)
    let needed := touched || (if isRename then uses || (identsOf c.stx).any fun (raw, _, _, _) =>
      (raw.splitOn short).length > 1 else uses && !isTheorem)
    if !needed then
      at_ := start + (c.stop - c.start)
      if (cadOf? c.stx).isSome then continue
      if plain?.any fun (_, isTheorem) => carry || isTheorem then
        let env? := c.decls.foldl (init := some st.env) fun env? (d, _, _) =>
          env?.bind (carried f.env there d)
        if let some env := env? then
          st := { st with env }
          for (d, _, _) in c.decls do kept := kept.insert d
          continue
    let (stx, _, ms) := parseCommand input (parserContext st) { pos := ⟨start⟩ } {}
    let words := f.words k
    unless !ms.hasErrors && stx.getKind == c.stx.getKind && (rangeOf? stx).any (·.1 == start) do
      throw s!"after this change Lean would not read {words}"
    at_ := (rangeOf? stx).elim start (·.2)
    if let some word := runs? stx then
      notRun := notRun.push s!"{word} (line {lineOf start})"
      continue
    -- (nothing is computed here: `#eval` has its term looked at)
    let stx := looked stx
    let limit := if isTheorem && isRename then max left 1 else 0
    let t0 ← IO.monoMsNow
    let (st'?, errs) ← withReader (fun _ => after) (step st stx limit)
    if limit > 0 then left := left - ((← IO.monoMsNow) - t0)
    let some st' := st'?
      | -- the statement without its proof
        let some (d, _) := plainDecl? { c with stx } | throw s!"{words} took too long to try"
        let stx := stx.setArg 1 (withoutProof d)
        let (some st', errs) ← withReader (fun _ => after) (step st stx) | throw "no state"
        if let some e := errs[0]? then
          throw s!"after this change Lean would not accept {words}: {e}"
        st := st'
        untried := untried.push words
        continue
    if let some e := errs[0]? then
      -- an error that the command has already is none of this change
      let (was, _) ← stateBefore k
      let (_, had) ← step was (looked c.stx)
      if errs.size > had.size then
        if carry && !kept.isEmpty then return ← meansTheSame es aim patience false
        throw s!"after this change Lean would not accept {words}: {e}"
    st := st'
    if c.decls.any (·.1 == n) || uses then
      for tree in st.infoState.trees do
        made := made.push { stx, tree, start, stop := at_, decls := #[] }
  -- the comparison
  let env := st.env
  let isFeature (m : Name) : Bool :=
    (gives? f.env m).any (·.lifted) || (gives? env m).any (·.lifted)
  let written := made.map fun c => { c with decls := (termsIn c.tree).filterMap fun (a, b, ti) => do
    guard ti.isBinder
    return (← constOf? ti.expr, a, b) }
  let cmdOf (m : Name) : W Cmd := do
    let some c := written.find? (·.decls.any (·.1 == m))
      | throw s!"{lastPart m} is not in the new text"
    return c
  let other {α : Type} (m : Name) : W α :=
    throw s!"{lastPart m} would mean something else after this change, so nothing is written"
  let mut rule : Rule := { old := f.env, new := env, isFeature, name := there }
  if let .renamed _ m := aim then
    let to := lastPart m
    rule := { rule with
      name := fun x => if n.isPrefixOf x then inside root (x.replacePrefix n m) else there x
      text? := fun t => some (if t == short then to else renamedIn short to t f.splits) }
  -- (the names that a macro makes have numbers)
  let typed := declared.fold (init := {}) fun out m =>
    if m.hasMacroScopes then out else (out.insert m).insert (rule.name m)
  rule := { rule with typed }
  let mut expected : Std.HashSet Name := {}
  for info in consts do
    let c := info.name
    let o := within? c
    if rule.isOwn f.env c then continue
    let c' := rule.name c
    expected := expected.insert c'
    if o.any kept.contains then continue
    if let .gone n _ _ := aim then if n.isPrefixOf c then expected := expected.erase c'; continue
    let some now := env.find? c'
      | throw s!"after this change {lastPart c} would not be in the file, so nothing is written"
    let seen : Std.HashSet (Name × Name) := {}
    let same (r : Rule) (a b : Expr) : Bool :=
      let (a, b) := (r.expected a, flat isFeature b r.steps)
      if a == b && a.getUsedConstants.all fun m =>
          !r.isOwn f.env m || (f.env.getModuleIdxFor? m).isSome then true
        else ((sameTerm r a b).run seen).1
    let anew := match aim with | .rewritten m _ => c == m | _ => false
    unless anew || same rule info.type now.type do other c
    if info matches .thmInfo _ then continue
    let (some v, some w) := (info.value? (allowOpaque := true), now.value? (allowOpaque := true))
      | if (info.value? (allowOpaque := true)).isSome != (now.value? (allowOpaque := true)).isSome
          then other c
        continue
    let swapped (m to : Name) : Rule :=
      { rule with name := fun x => there (if x == m then to else x) }
    match aim with
    | .added m _ old us =>
      let r := if !us.contains c then rule else if root.isAnonymous then swapped old m else
        { rule with name := fun x => if x == old then inside root m else there x }
      let r := { r with counts := us.contains c }
      unless same r v w do other c
    | .gone m to us =>
      let r := if us.contains c then { swapped m to with counts := true } else rule
      unless same r v w do other c
    | .switched m input off =>
      if c != m then (unless same rule v w do other c) else
      let (whole, bare) := if off then (w, v) else (v, w)
      let args := whole.getAppArgs
      unless whole.getAppFn.isConstOf `LeanKernel.suppressed && args.size == 3 &&
          (!off || args[1]!.getUsedConstants.contains (there input)) &&
          (if off then same rule bare args[2]! else same rule args[2]! bare) do other c
    | .rewritten m make => unless ← if c != m then pure (same rule v w) else
        isMake env there (← cmdOf (there m)) (there m) make do other c
    | .changed m make params whole names =>
      if c != m then (unless same rule v w do other c) else
      let call : CallRule := { decl := make.decl.toName, params, self := whole }
      let mut shift : Int := 0
      for e in es do
        let start := (Int.ofNat e.start + shift).toNat
        shift := shift + e.new.utf8ByteSize - (e.stop - e.start)
        for (x, y, ti) in termsIn (← cmdOf (there m)).tree do
          if start ≤ x && y ≤ start + e.new.utf8ByteSize && ti.expr.isFVar &&
              names.contains ti.stx.getId then
            throw s!"{ti.stx.getId} is a value of its own inside {lastPart m} and also a name of \
              the file, so it is left to the text"
      let r := { rule with call? := if make.decl.isEmpty then none else some call, steps := true }
      if !whole then (unless same r v w do other c) else
      unless ← isMake env there (← cmdOf (there m)) (there m) make do other c
      unless make.decl.isEmpty do
        let find (e : Expr) : Option Expr :=
          (flat isFeature e true).find? fun s => s.getAppFn.isConstOf call.decl &&
            s.getAppNumArgs == ((f.env.find? call.decl).elim 0 (binders ·.type |>.size))
        let (some x, some y) := (find v, find w) | other c
        unless same r x y do other c
    | .renamed .. | .moved _ => unless same rule v w do other c
    -- the body of a definition that is not proved to end
    let hidden := c ++ `_unsafe_rec
    if let some i := f.env.find? hidden then
      let some j := env.find? (c' ++ `_unsafe_rec) | other c
      let (some x, some y) := (i.value?, j.value?) | other c
      unless same rule x y do other c
  if let .added m make _ _ := aim then
    let m := inside root m
    unless make.decl == "Sketch.Build.sketch" || (← isMake env there (← cmdOf m) m make) do other m
    expected := expected.insert m
  for (c, _) in env.constants.map₂.toList do
    let some old := outside? root c | continue
    if root.isAnonymous && st0.env.contains c || rule.isOwn env c || expected.contains c ||
        (within? old).any kept.contains then continue
    throw s!"after this change there would be a definition {c} more, so nothing is written"
  let mut notes := #[]
  unless untried.isEmpty do
    notes := notes.push s!"The proof of {listed untried} was not tried with the new name"
  unless notRun.isEmpty do
    notes := notes.push s!"Not run again with this change, so not checked: {listed notRun}"
  return ". ".intercalate notes.toList

/-! ### The actions -/

/-- Why the function `decl` cannot be called in this file. -/
def unknownText (env : Environment) (decl : Name) : String :=
  if decl.getRoot == `Sketch then
    s!"this file does not know {decl}: it needs the line import Sketch, in a version that has it"
  else if env.contains ``LeanKernel.Solid then s!"this version of leancad has no {decl}"
  else s!"this file does not know {decl}: it needs the line import CadView"

/-- The number of the command below which a new feature is written: that of the feature `after`, or
of the last feature when `after` is empty. -/
def commandBefore (after : String) : W Nat := do
  let f ← read
  let isFeature (c : Cmd) : Bool := c.decls.any fun (n, _, _) => (gives? f.env n).isSome
  if after.isEmpty then
    if let some (_, i) := (f.cmds.zipIdx.filter fun (c, _) => isFeature c).back? then return i
    -- behind the last command that does not close a section
    let mut i := f.cmds.size
    while i > 0 && (f.cmds[i - 1]?).any (·.stx.isOfKind ``Command.end) do i := i - 1
    if i == 0 then throw "this file has no command to write after: open leancad's names first"
    return i - 1
  let some i := f.commandOf? after.toName | throw s!"{after} is not a definition of this file"
  return i

/-- A new feature. -/
def insert (m : Make) (name after : String) (follow : Follow) : W Answer := do
  let f ← read
  let m := m.settled f.env
  let isFeature (c : Cmd) : Bool := c.decls.any fun (n, _, _) => (gives? f.env n).isSome
  let k ← commandBefore after
  let k := if !after.isEmpty then k else
    -- (below everything that the text names, as a sketch that stands behind the last feature)
    let texts := #[m.on] ++ m.args.map (·.text)
    let ends (c : Char) : Bool :=
      !(c.isAlphanum || c == '_' || c == '.' || c == '\'' || c.val > 127)
    let named := texts.flatMap fun t => (t.split ends).toArray.map (·.toString)
    f.cmds.zipIdx.foldl (init := k) fun k (c, i) =>
      if i > k && c.decls.any (fun (n, _, _) => named.any fun w =>
        w == toString n || w == lastPart n || w.startsWith (lastPart n ++ ".")) then i else k
  let some c := f.cmds[k]? | throw "no command"
  checkMake m (k + 1)
  let st ← scopeAt (k + 1) f.env
  -- the names that the text uses
  let decl := m.decl.toName
  unless m.decl.isEmpty || f.env.contains decl do
    throw (unknownText f.env decl)
  let calls? := if m.decl.isEmpty then none else callGives? f.env decl
  let inputs := [m.input, m.other].filterMap (gives? f.env ·.toName)
  let gives : Gives := if !m.bodies.isEmpty || m.intoBodies f.env then .bodiesResult
    else if m.method || m.sign.isEmpty then calls?.getD .result
    else if (calls?.toList ++ inputs).contains .built then .built else .result
  let known (st : Command.State) : Bool :=
    ([(`Res, ``LeanKernel.Res), (`Solid, ``LeanKernel.Solid), (`vec, ``LeanKernel.vec)] ++
      if gives == .built then [(`Loft.Built, ``LeanKernel.Loft.Built)] else []).all
      (fun (s, n) => meanings st s == [(n, [])]) &&
    (!f.env.contains `LeanKernel.feature ||
      meanings st `feature == [(`LeanKernel.feature, [])])
  let opens := !known st || !(m.decl.isEmpty || m.method || !m.on.isEmpty ||
    (shortName st decl).toName.isAtomic ||
    calls? == some .built && (shortName st decl).toName.getRoot != `LeanKernel)
  let inner ← if opens then do
      let (stx, _, _) := parseCommand (mkInputContext "open LeanKernel Solid" "<part>")
        (parserContext st) {} {}
      pure (← run st (Command.elabCommand stx)).2
    else pure st
  unless known inner do
    throw "names of leancad mean something else at this place of the file, so nothing is written"
  let name ← if name.isEmpty then freshName inner m.stem else do checkName inner name; pure name
  let ns := (st.scopes.head?.map (·.currNamespace)).getD .anonymous
  let new := ns ++ name.toName
  -- the text
  let call ← if m.decl.isEmpty then pure "" else
    callText inner (fnText inner m) decl (m.method || !m.on.isEmpty) m.args
  let value ← valueText inner m call
  let text := definitionText name gives.typeText value opens
  -- those that take it as their input, and `#cad`
  -- (only sketches may stand between the input and the new feature: it goes on from its input then)
  let goesOn := (f.commandOf? m.input.toName).any fun i => i ≤ k &&
    (f.cmds.extract (i + 1) (k + 1)).all fun c =>
      c.decls.all fun (n, _, _) => (gives? f.env n).all (· == .sketch)
  let changes := !m.input.isEmpty && (after.isEmpty || goesOn)
  let input := m.input.toName
  -- (one that only names a face of it stays as it is: the face keeps its name)
  let refs ← if changes then refsOf input else pure #[]
  if changes then refuseUnread input refs
  let users := (refs.map (·.at_)).toList.eraseDups.toArray.filter fun i =>
    i > k && (f.cmds[i]?).any isFeature
  let users ← match follow with
    | .none => pure #[]
    | .all => pure users
    | .one =>
      if users.size > 1 then throw s!"{lastPart input} is used by {listed (users.map f.words)}: \
        say which of them the new feature is for"
      pure users
  let place ← endOfLine c
  let after' ← trial st text
  -- (what the values name has to stand above the place)
  tryChanged (k + 1) text (← do
    let head := (if opens then "open LeanKernel Solid in\n" else "") ++ "def "
    pure (head.utf8ByteSize, head.utf8ByteSize + name.utf8ByteSize)) f.env
  let mut edits : Array Ed := #[]
  let mut follows : Array Name := #[]
  let mut notes : Array String := #[]
  for i in users do
    let some (n, _, _) := (f.cmds[i]?).bind (·.decls[0]?) | continue
    follows := follows.push n
    let ft ← featOf n
    if gives.several && ft.gives.several && (gives? f.env input).any (!·.several) then
      notes := notes.push (← refuseBodies n)
    edits := edits ++ (← reconnect ft input new gives after'.env)
  let mut tail := ""
  let shows := f.cmds.filter fun c => (cadOf? c.stx).isSome
  if shows.isEmpty then tail := s!"\n\n#cad {name}"
  else if changes && users.isEmpty && follow != .none then
    let here := f.cmds.zipIdx.filter fun (x, i) => i > k && (shown? x).any (·.1 == input)
    if let some (x, i) := here.back? then
      if let some (_, s) := shown? x then
        let (a, b) ← rangeOf s
        edits := edits.push ⟨a, b, shortName (← scopeAt i after'.env) new⟩
  let close := if place < f.src.utf8ByteSize && !blankLine f.src (place + 1) then "\n" else ""
  edits := edits.push ⟨place, place, "\n\n" ++ text ++ tail ++ close⟩
  return { edits := ← ordered edits, select := new, title := s!"New feature {name}"
           note := ". ".intercalate (notes.toList.filter (!·.isEmpty))
           aim? := some (.added new m input follows) }

/-- The arguments `own` that the user wrote, each a parameter with its text, of which `args` does not
speak, as arguments for a function with the parameters `params`. The first one without a parameter
there is the error. A form shows only the arguments of its operation, so the others are the user's
own (`keptArgs_spec`). -/
def keptArgs (args : Array MakeArg) (params : List String) :
    List (String × String) → Except (String × String) (List MakeArg)
  | [] => .ok []
  | (p, t) :: own =>
    if args.any (·.param == p) then keptArgs args params own
    else if params.contains p then
      (keptArgs args params own).map ({ param := p, text := t, named := true, dflt := false } :: ·)
    else .error (p, t)

/-- No argument is lost without a word: when a feature is written anew, each argument that the user
wrote belongs to a field of the form, or it is an argument of the new call with its text. -/
theorem keptArgs_spec {args : Array MakeArg} {params : List String} {own : List (String × String)}
    {out : List MakeArg} (h : keptArgs args params own = .ok out) {p t : String}
    (hp : (p, t) ∈ own) :
    args.any (·.param == p) = true ∨
      ({ param := p, text := t, named := true, dflt := false } : MakeArg) ∈ out := by
  induction own generalizing out with
  | nil => cases hp
  | cons a own ih =>
    obtain ⟨q, u⟩ := a
    rw [keptArgs] at h
    split at h
    · rename_i hq
      rcases List.mem_cons.1 hp with he | hm
      · cases he; exact .inl hq
      · exact ih h hm
    · split at h
      · cases hc : keptArgs args params own with
        | error e => rw [hc] at h; cases h
        | ok l =>
          rw [hc] at h
          cases h
          rcases List.mem_cons.1 hp with he | hm
          · cases he; exact .inr (.head _)
          · exact (ih hc hm).imp id (.tail _)
      · cases h

/-- The arguments that stand in the call of the feature `ft`, each a parameter with its text. The
value that the function is applied to is none of them. -/
def ownArgs (ft : Feat) : W (List (String × String)) := do
  let f ← read
  let some b := ft.body? | return []
  let some call := b.call? | return []
  if call.isIdent then return []
  let left {α : Type} : W α :=
    throw s!"the function that {lastPart ft.decl} calls is not known, so it is left to the text"
  let some (x, y) := rangeOf? call | left
  -- (other calls can end there: that of `onEach` round this one, or one in the last argument)
  let name := lastPart <| if call[0].isOfKind ``Term.proj then call[0][2].getId else call[0].getId
  let some decl := (termsIn ft.cmd.tree).findSome? fun (a, b, ti) => do
      guard (x ≤ a && b == y && ti.stx.isOfKind ``Term.app)
      ti.expr.getAppFn.constName?.filter (lastPart · == name)
    | left
  let params := paramsOf f.env decl true
  -- (`(← base).mirrored .xz`, `plan.extrude 0 5` and `Sketch.extrude plan 0 5`)
  let whole := !b.method && call[0].isIdent && meaningOf ft.cmd call[0] == some decl
  let given ← givenOf call (if whole then paramsOf f.env decl false else params)
  (given.toList.filter (params.contains ·.param)).mapM fun g => do
    return (g.param.toString, (← textOf g.value).trimAscii.toString)

/-- `m` with the arguments of the feature `ft` that it does not speak of (`keptArgs`), or a refusal
that names the first one that the new function has no parameter for. -/
def keepOwn (ft : Feat) (m : Make) : W Make := do
  let decl := m.decl.toName
  let params := (paramsOf (← read).env decl true).toList.map (·.toString)
  match keptArgs m.args (if m.decl.isEmpty then [] else params) (← ownArgs ft) with
  | .ok own => return { m with args := m.args ++ own.toArray }
  | .error (p, t) =>
    throw s!"{lastPart ft.decl} has the argument {p} := {t}, which this form does not show and \
      {if m.decl.isEmpty then "the change" else lastPart decl} does not take, so it is left to the \
      text"

/-- The value of the feature `ft` written anew for the operation `m`, with its type when that is
another one. The arguments that the user wrote and the form does not show stay (`keepOwn`). Nothing
else of the old text does, so a comment in it is a refusal. -/
def rewrite (ft : Feat) (m : Make) : W Answer := do
  let f ← read
  let m ← keepOwn ft m
  let short := lastPart ft.decl
  let st ← scopeAt ft.at_ f.env
  let decl := m.decl.toName
  unless m.decl.isEmpty || f.env.contains decl do throw (unknownText f.env decl)
  let call ← if m.decl.isEmpty then pure "" else
    callText st (fnText st m) decl (m.method || !m.on.isEmpty) m.args
  let (x, y) ← rangeOf ft.value
  noComment x y
  let mut es : Array Ed := #[⟨x, y, ← valueText st m call⟩]
  let several := m.intoBodies f.env || !m.bodies.isEmpty ||
    m.method && (callGives? f.env decl).any (·.several)
  if several != ft.gives.several then
    let some t := ft.type? | throw s!"{short} has no type in the text, so it is left to the text"
    let (a, b) ← rangeOf t
    noComment a b
    es := #[⟨a, b, (if several then Gives.bodiesResult else .result).typeText⟩] ++ es
  tryEdits ft es f.env
  return { edits := ← ordered es, select := ft.decl, title := s!"Changed {short}"
           aim? := some (.rewritten ft.decl m) }

/-- Other arguments, another input, another sign. -/
def change (n : Name) (m : Make) : W Answer := do
  let f ← read
  let m := m.settled f.env
  let ft ← featOf n
  let short := lastPart n
  let own {α : Type} : W α :=
    throw s!"{short} is written in a way that this change does not cover, so it is left to the text"
  let another : W Unit :=
    throw s!"{short} is another kind of feature: delete it and make a new one"
  checkMake m ft.at_
  let st ← scopeAt ft.at_ f.env
  let decl := m.decl.toName
  let done (es : Array Ed) (params : Array (Name × Bool)) (names : Array Name) (whole : Bool) :
      W Answer := do
    if !es.isEmpty then tryEdits ft es f.env
    return { edits := ← ordered es, select := n, aim? := some (.changed n m params whole names)
             title := if es.isEmpty then s!"{short} is as it was" else s!"Changed {short}" }
  -- the calls of the function in this definition, by the ends of their texts
  let calls : Array Nat := (termsIn ft.cmd.tree).foldl (init := #[]) fun out (_, b, ti) =>
    if ti.stx.isOfKind ``Term.app && ti.expr.getAppFn.isConstOf decl && !out.contains b then
      out.push b else out
  let isCall (s : Syntax) : Bool := (rangeOf? s).any fun (_, b) => calls.contains b
  if let some b := ft.body? then
    -- another function of the same operation, or the new part goes in another way into bodies
    let another := !m.also.isEmpty && b.call?.any fun s => !isCall s &&
      (termsIn ft.cmd.tree).any fun (_, y, ti) => some y == (rangeOf? s).map (·.2) &&
        m.also.any (ti.expr.getAppFn.isConstOf ·.toName)
    let into := b.on?.isSome && !b.method
    let bodies := (b.on?.map (·.2)).getD #[]
    let placed := (into || m.intoBodies f.env) &&
      (into != m.intoBodies f.env || b.sign != m.sign || bodies != m.bodies)
    if another || placed || b.method && m.method && bodies.isEmpty != m.bodies.isEmpty then
      if b.inner?.isSome then throw s!"{short} is switched off: switch it on first"
      return ← rewrite ft m
  match ft.body? with
  | none =>
    -- code of its own: only the arguments of the one call that can be meant
    unless m.sign.isEmpty && !m.method && calls.size == 1 do own
    let some call := ft.value.find? fun s => s.isOfKind ``Term.app && isCall s | own
    unless call[0].isIdent do own
    let (es, params, names) ← argEdits st call decl false m.args
    done es params names false
  | some b =>
    -- the call
    let mut es : Array Ed := #[]
    let mut params : Array (Name × Bool) := #[]
    let mut names : Array Name := #[]
    -- true when the sketch or the bodies are others
    let mut onAnother := false
    if let some call := b.call? then
      unless !m.decl.isEmpty && isCall call do another
      -- (`plan.extrude 0 5`, or `Sketch.extrude plan 0 5`)
      let plain := meanings st call[0].getId == [(decl, [])]
      if m.on.isEmpty || plain then
        let self := if m.on.isEmpty then #[] else (paramsOf f.env decl false).filterMap fun p =>
          if (paramsOf f.env decl true).contains p then none
          else some { param := p.toString, text := shortName st m.on.toName, named := false
                      dflt := false : MakeArg }
        (es, params, names) ← argEdits st call decl b.method (self ++ m.args)
      else
        (es, params, names) ← argEdits st call decl true m.args
        let (x, y) ← rangeOf call[0]
        let tail := s!".{lastPart decl}"
        let raw := slice f.src x y
        unless call[0].isIdent && raw.endsWith tail do own
        let old := (raw.dropEnd tail.length).toString
        unless meanings st old.toName == [(m.on.toName, [])] do
          onAnother := true
          es := es.push ⟨x, x + old.utf8ByteSize, shortName st m.on.toName⟩
    else unless m.decl.isEmpty do another
    if b.method != m.method then own
    let bodies := (b.on?.map (·.2)).getD #[]
    if bodies != m.bodies then
      let some (on, _) := b.on? | own
      if m.bodies.isEmpty then own
      let (word, text) := onText m.bodies
      for (s, new) in [(on[0][2], word), (on[1][0], text)] do
        let (x, y) ← rangeOf s
        noComment x y
        if slice f.src x y != new then es := es.push ⟨x, y, new⟩
      onAnother := true
    -- the sign and the features
    let input? := if m.input.isEmpty then none else some m.input.toName
    let same := b.sign == m.sign && b.input?.map (·.decl) == input? &&
      (m.other.isEmpty || b.other?.map (·.decl) == some m.other.toName)
    if same then return ← done es params names onAnother
    if b.inner?.isSome then throw s!"{short} is switched off: switch it on first"
    if b.sign.isEmpty != m.sign.isEmpty then
      -- the words around the call change
      let some call := b.call? | own
      unless ft.gives.lifted do own
      let (x, y) ← rangeOf b.value
      let (s, t) ← rangeOf call
      noComment x s
      noComment t y
      let mark := "\x00"
      let around ← valueText st m mark
      let [before, behind] := around.splitOn mark | own
      return ← done (es ++ #[⟨x, s, before⟩] ++ if t == y && behind.isEmpty then #[] else
        #[⟨t, y, behind⟩]) params names true
    if b.sign != m.sign then
      let (x, y) ← rangeOf b.signAt
      es := es.push ⟨x, y, m.sign⟩
    for (o?, new) in [(b.input?, m.input), (b.other?, m.other)] do
      let some o := o? | continue
      if new.isEmpty || o.decl == new.toName then continue
      let some g := gives? f.env new.toName | own
      es := es.push (← swapEdit st o new.toName g)
    done es params names true

/-- Another name for a feature, wherever it is used. -/
def rename (n : Name) (name : String) : W Answer := do
  let f ← read
  let short := lastPart n
  if name == short then return { edits := #[], select := n, title := s!"{short} is as it was" }
  let some k := f.commandOf? n | throw s!"{n} is not a definition of this file"
  if (gives? f.env n).isNone then throw s!"{short} is not a feature"
  let refs ← refsOf n
  let mut places : Array Nat := #[k]
  for r in refs do unless places.contains r.at_ do places := places.push r.at_
  for i in places do checkName (← scopeAt i f.env) name
  refuseUnread n refs
  let (faces, elsewhere, texts) ← faceTexts short
  let twin := f.cmds.any fun c => c.decls.any fun (m, _, _) =>
    m != n && lastPart m == short && (gives? f.env m).isSome
  if twin && !faces.isEmpty then
    throw s!"two features are called {short}, and names of faces start with it, so it is left to \
      the text"
  let mut edits := refs.map fun r => (⟨r.start, r.stop, name⟩ : Ed)
  let mut nested := #[]
  for (start, t) in texts do
    let stop := start + t.utf8ByteSize
    let mine := (faces.filter fun r => start ≤ r.start && r.stop ≤ stop).map fun r =>
      (⟨r.start, r.stop, name⟩ : Ed)
    let new := if t == short then name else renamedIn short name t f.splits
    -- (the names in it can have another order)
    edits := edits ++ if applied f.src mine start stop == new then mine else #[⟨start, stop, new⟩]
    if isNested t then nested := nested.push (f.line start)
  let at_ (what : String) (lines : Array Nat) : Array String := if lines.isEmpty then #[] else
    #[s!"{what} at line {listed (lines.map toString)} still has the old name"]
  let notes := at_ "A text" elsewhere ++ at_ "A comment" (← commentsWith short) ++
    if nested.isEmpty then #[] else
      #[s!"The face at line {listed (nested.map toString)} may have to be picked again"]
  let new := n.getPrefix ++ name.toName
  return { edits := ← ordered edits, select := new, note := ". ".intercalate notes.toList
           title := s!"{short} is now {name}", aim? := some (.renamed n new) }

/-- The range of the lines of the command `c`, with the comment behind it on its last line and with
the blank lines before it, or its own range when something else stands before it on its line. -/
def linesOf (c : Cmd) : W (Nat × Nat) := do
  let src := (← read).src
  let stop ← endOfLine c
  let mut start := c.start
  while start > 0 do
    let p := String.Pos.Raw.prev src ⟨start⟩
    let ch := String.Pos.Raw.get src p
    unless ch.isWhitespace do break
    start := p.byteIdx
  -- (the text before ends its line there; a comment on the line of the command stays)
  unless start == 0 || (slice src start c.start).contains '\n' do return (c.start, stop)
  if start == 0 then
    return (0, if stop < src.utf8ByteSize then stop + 1 else stop)
  return (start, stop)

/-- A feature goes. -/
def delete (n : Name) (connect : Bool) : W Answer := do
  let f ← read
  let short := lastPart n
  let some k := f.commandOf? n | throw s!"{n} is not a definition of this file"
  let some c := f.cmds[k]? | throw "no command"
  if (gives? f.env n).isNone then throw s!"{short} is not a feature"
  if c.decls.size > 1 then
    throw s!"{short} is defined together with others, so it is left to the text"
  let users ← usersOf n
  let isShow (i : Nat) : Bool := (f.cmds[i]?).any fun c => (shown? c).any (·.1 == n)
  let (shows, users) := users.partition isShow
  let title := s!"Deleted {short}"
  let input? : W (Option Operand) := do
    let some b := (← featOf n).body? | return none
    return if b.other?.isSome then none else b.input?
  let mut edits : Array Ed := #[]
  let mut select := Name.anonymous
  let mut note := ""
  let mut takers : Array Name := #[]
  let input ← (do input? : W (Option Operand)) <|> pure none
  if !users.isEmpty then
    let names := listed (users.map f.words)
    unless connect do throw s!"{short} is used by {names}"
    let some o := input
      | throw s!"{short} is used by {names}, and it has no single input that could take its place"
    let some g := gives? f.env o.decl | throw "no input"
    if (gives? f.env n).any (·.several) then note := ← refuseBodies n
    if !(← faceTexts short).1.isEmpty then
      throw s!"names of faces of {short} are used by {names}"
    for i in users do
      let some (u, _, _) := (f.cmds[i]?).bind (·.decls[0]?) | throw s!"{short} is used by {names}"
      if (gives? f.env u).isNone then throw s!"{short} is used by {f.words i}, which is no feature"
      takers := takers.push u
      edits := edits ++ (← reconnect (← featOf u) n o.decl g f.env)
  if let some o := input then select := o.decl
  -- `#cad` goes to the input, or goes with the feature
  let there := f.cmds.any fun c => (shown? c).any fun (m, _) => some m == input.map (·.decl)
  let mut gone := false
  for i in shows do
    let some x := f.cmds[i]? | continue
    let some (_, s) := shown? x | continue
    match input with
    | some o =>
      if there || gone then let (a, b) ← linesOf x; edits := edits.push ⟨a, b, ""⟩
      else
        let (a, b) ← rangeOf s
        edits := edits.push ⟨a, b, shortName (← scopeAt i f.env) o.decl⟩
        gone := true
    | none => let (a, b) ← linesOf x; edits := edits.push ⟨a, b, ""⟩
  let (a, b) ← linesOf c
  edits := edits.push ⟨a, b, ""⟩
  return { edits := ← ordered edits, select, title, note, aim? := some (.gone n select takers) }

/-- A feature is switched off, or on again. -/
def suppress (n : Name) (off : Bool) : W Answer := do
  let f ← read
  let ft ← featOf n
  let short := lastPart n
  let some b := ft.body?
    | throw s!"{short} is code of its own, so it is left to the text"
  let (x, y) ← rangeOf b.value
  if off then
    if b.inner?.isSome then throw s!"{short} is switched off already"
    unless f.env.contains `LeanKernel.suppressed do
      throw "this version of leancad cannot switch a feature off"
    let some o := b.input? | throw s!"{short} changes no other feature, so nothing would be left"
    unless ft.gives.lifted do throw s!"{short} is no result, so it is left to the text"
    let some g := gives? f.env o.decl | throw "no input"
    if (g == .built) != (ft.gives == .built) then
      throw s!"{short} is approximate and {lastPart o.decl} is an exact solid, so {short} cannot \
        be switched off: delete it, and the steps after it take {lastPart o.decl}"
    let whole := !g.several && ft.gives.several
    if g.several && !ft.gives.several || whole && !f.env.contains `LeanKernel.Res.whole then
      throw s!"{short} makes several bodies of {lastPart o.decl}, which is one, so the steps \
        after it could not go on without it"
    let st ← scopeAt ft.at_ f.env
    let short' := shortName st o.decl
    let result := if o.lifted then short' else s!"(.ok {short'})"
    let given := if !whole then result else
      if o.lifted then s!"{short'}.whole" else s!"(Res.whole {result})"
    let word := shortName st `LeanKernel.suppressed
    -- (the value stays as it is, so that switching on gives back every byte)
    let es : Array Ed := #[⟨x, x, s!"{word} {given} <| "⟩]
    tryEdits ft es f.env
    return { edits := es, select := n, title := s!"{short} is switched off"
             aim? := some (.switched n o.decl true) }
  let some inner := b.inner? | throw s!"{short} is switched on already"
  let (s, t) ← rangeOf inner
  noComment x s
  noComment t y
  let es : Array Ed := if t == y then #[⟨x, s, ""⟩] else #[⟨x, s, ""⟩, ⟨t, y, ""⟩]
  tryEdits ft es f.env
  return { edits := es, select := n, title := s!"{short} is switched on"
           aim? := some (.switched n .anonymous false) }

/-- The first byte of the command `c` with the lines of comments that stand directly above it. -/
def headOf (c : Cmd) : W Nat := do
  let f ← read
  let src := f.src
  -- (what stands behind the command before, on its line, is about that one)
  let before := (f.cmds.filter (·.stop ≤ c.start)).back?
  let first ← match before with
    | some b => pure (min c.start (lineEnd src b.stop))
    | none => return c.start
  let lines := (slice src first c.start).splitOn "\n"
  if lines.length < 2 then return c.start
  -- (the last piece is the blank text before the command on its own line)
  let own := (lines.drop 1).dropLast.reverse.takeWhile fun l => !l.trimAscii.isEmpty
  let size := own.foldl (fun n l => n + l.utf8ByteSize + 1) 0
  return c.start - (lines.getLast?.elim 0 (·.utf8ByteSize)) - size

/-- A feature goes to another place, with its comments: directly below the definition `by_`, or
directly above it. It is refused when a definition would then stand above one that it uses. -/
def move (n by_ : Name) (below : Bool) : W Answer := do
  let f ← read
  let short := lastPart n
  let some k := f.commandOf? n | throw s!"{n} is not a definition of this file"
  let some j := f.commandOf? by_ | throw s!"{by_} is not a definition of this file"
  let (some c, some d) := (f.cmds[k]?, f.cmds[j]?) | throw "no command"
  if c.decls.size > 1 then
    throw s!"{short} is defined together with others, so it is left to the text"
  -- the number of the command above which it goes
  let to := if below then j + 1 else j
  let still : Answer := { edits := #[], select := n, title := s!"{short} is there already" }
  if to == k || to == k + 1 then return still
  -- what it uses stays above it, and what uses it below
  let used := (termsIn c.tree).filterMap fun (_, _, ti) => constOf? ti.expr
  let sorted (l : Array Nat) : Array String :=
    (l.qsort (· < ·)).toList.eraseDups.toArray.map f.words
  if to < k then
    let late := (Array.range f.cmds.size).filter fun i => to ≤ i && i < k &&
      (f.cmds[i]?).any (·.decls.any fun (m, _, _) => used.contains m)
    unless late.isEmpty do
      throw s!"{short} uses {listed (sorted late)}, which would come after it"
  else
    let early := ((← refsOf n).map (·.at_)).filter fun i => k < i && i < to
    unless early.isEmpty do
      let uses := if (sorted early).size == 1 then "uses it" else "use it"
      throw s!"{listed (sorted early)} would come before {short}, and {uses}"
  let src := f.src
  let head ← headOf c
  let stop ← endOfLine c
  let text := slice src head stop
  -- the lines that go, with the blank ones above them
  let mut start := head
  while start > 0 do
    let p := String.Pos.Raw.prev src ⟨start⟩
    unless (String.Pos.Raw.get src p).isWhitespace do break
    start := p.byteIdx
  unless start == 0 || (slice src start head).contains '\n' do
    throw s!"something else stands before {short} on its line, so it is left to the text"
  let gone : Ed := if start == 0 then
      ⟨0, afterSpace src stop, ""⟩ else ⟨start, stop, ""⟩
  let place ← if below then endOfLine d else headOf d
  let close := if place < src.utf8ByteSize && !blankLine src (place + 1) then "\n" else ""
  let put : Ed := if below then ⟨place, place, "\n\n" ++ text ++ close⟩
    else ⟨place, place, text ++ "\n\n"⟩
  let edits := if to < k then #[put, gone] else #[gone, put]
  return { edits := ← ordered edits, select := n, aim? := some (.moved n)
           title := s!"{short} is {if below then "below" else "above"} {lastPart by_} now" }

/-! ### Sketches

A new sketch is `def sketch1 : Sketch := open Sketch.Build in sketch (plane := .xz) do …` with the
origin of its plane as a fixed point. What is drawn is written by the sketcher; the writer of
features only knows the plane. -/

/-- The function that makes a sketch. A `Make` that calls it has the arguments `plane`, and
`offset` (a length) and `turn` (a number of quarter turns), which are written into the plane. -/
def sketchDecl : Name := `Sketch.Build.sketch

/-- The plane that the arguments of `m` give, as the text of one term. -/
def planeText (st : Command.State) (m : Make) : W String := do
  let arg (n : String) (bare : Bool := false) : W (Option String) := do
    let some a := m.args.find? (·.param == n) | return none
    if a.dflt then return none
    let (s, t) ← valueOf st a
    return some (if bare then t.trimAscii.toString else argument s t)
  let mut t := (← arg "plane" (bare := true)).getD ".xy"
  if let some d := ← arg "offset" then t := s!".offset {← wrap t} {d}"
  if let some n := ← arg "turn" then t := s!".turned {← wrap t} {n}"
  return t
where
  /-- The term `t` as an argument. -/
  wrap (t : String) : W String := return argument (← termOf st "plane" t) t

/-- A new sketch without anything drawn, in the plane that `m` gives. -/
def insertSketch (m : Make) (name after : String) : W Answer := do
  let f ← read
  unless f.env.contains sketchDecl do
    throw "this file does not know sketches: it needs the line import SketchView"
  let k ← commandBefore after
  let some c := f.cmds[k]? | throw "no command"
  let st ← scopeAt (k + 1) f.env
  unless meanings st `Sketch == [(`Sketch, [])] do
    throw "the name Sketch means something else at this place of the file, so nothing is written"
  let name ← if name.isEmpty then freshName st m.stem else do checkName st name; pure name
  let plane ← planeText st m
  let head := s!"def {name} : Sketch := open Sketch.Build in"
  let call := s!"sketch (plane := {plane}) do"
  let text := if head.length + 1 + call.length ≤ 100 then
      s!"{head} {call}\n  let o ← point \"O\"\n  fix o 0 0"
    else s!"{head}\n  {call}\n    let o ← point \"O\"\n    fix o 0 0"
  let place ← endOfLine c
  tryChanged (k + 1) text (4, 4 + name.utf8ByteSize) f.env
  let new := ((st.scopes.head?.map (·.currNamespace)).getD .anonymous) ++ name.toName
  let close := if place < f.src.utf8ByteSize && !blankLine f.src (place + 1) then "\n" else ""
  return { edits := #[⟨place, place, "\n\n" ++ text ++ close⟩], select := new
           title := s!"New sketch {name}", aim? := some (.added new m .anonymous #[]) }

/-- Another plane for a sketch. -/
def changeSketch (n : Name) (m : Make) : W Answer := do
  let f ← read
  let ft ← featOf n
  let short := lastPart n
  let isSketch (s : Syntax) : Bool := s.isOfKind ``Term.app && s[0].isIdent &&
    meaningOf ft.cmd s[0] == some sketchDecl
  let some call := ft.value.find? isSketch
    | throw s!"{short} is not written with the word sketch, so its plane is left to the text"
  let st ← scopeAt ft.at_ f.env
  let plane ← planeText st m
  let old? := call[1].getArgs.find? fun a =>
    a.isOfKind ``Term.namedArgument && a[1].getId == `plane
  let edits ← match old? with
    | some a => do
      let (a', b) ← rangeOf a[3]
      noComment a' b
      pure (if slice f.src a' b == plane then #[] else #[(⟨a', b, plane⟩ : Ed)])
    | none => do
      if call[1].getArgs.any fun a => !a.isOfKind ``Term.do && !a.isOfKind ``Term.paren then
        throw s!"the plane of {short} is not written by its name, so it is left to the text"
      let (_, b) ← rangeOf call[0]
      pure #[(⟨b, b, s!" (plane := {plane})"⟩ : Ed)]
  if edits.isEmpty then return { edits, select := n, title := s!"{short} is as it was" }
  tryEdits ft edits f.env
  return { edits, select := n, title := s!"Changed the plane of {short}"
           aim? := some (.changed n m #[(`plane, false)] false #[]) }

/-- The edits for `e`, when the rest of the file means the same after them. -/
def answer (e : FeatureEdit) : W Answer := do
  let a ← match e with
    | .insert m name after follow =>
      if m.decl.toName == sketchDecl then insertSketch m name after else insert m name after follow
    | .change n m =>
      if m.decl.toName == sketchDecl then changeSketch n.toName m else change n.toName m
    | .rename n name => rename n.toName name
    | .delete n connect => delete n.toName connect
    | .suppress n off => suppress n.toName off
    | .move n by_ below => move n.toName by_.toName below
  let some aim := a.aim? | return a
  let more ← meansTheSame a.edits aim
  return { a with note := ". ".intercalate ([a.note, more].filter (!·.isEmpty)) }

/-- The edits for the request `request`, a `FeatureEdit` as JSON: an object with `edits` (each with
its first line and column, the line and column after it, the text there and the new text), `select`,
`title` and `note`; or why there are none. `trees` are the information trees of the commands of the
file. The type is written out because the engine compares it as it stands here. -/
def write (env : Environment) (opts : Options) (trees : Array (Option InfoTree)) (request : Json) :
    BaseIO (Except String Json) := do
  let e ← match (fromJson? request : Except String FeatureEdit) with
    | .ok e => pure e
    | .error _ => return .error "the request of the editor is not understood"
  let act : IO (Except String Json) := do
    match ← fileOf env opts (trees.filterMap id) with
    | .error e => return .error e
    | .ok f =>
      match ← ((answer e).run f).run with
      | .error e => return .error e
      | .ok a =>
        let place (b : Nat) : Nat × Nat := let p := f.map.toPosition ⟨b⟩; (p.line - 1, p.column)
        let edits := a.edits.map fun e =>
          let ((l, c), (l', c')) := (place e.start, place e.stop)
          Json.mkObj [("start", toJson #[l, c]), ("stop", toJson #[l', c']),
            ("oldText", slice f.src e.start e.stop), ("newText", e.new)]
        return .ok <| Json.mkObj [("edits", .arr edits),
          ("select", if a.select.isAnonymous then "" else toString a.select), ("title", a.title),
          ("note", a.note)]
  match ← act.toBaseIO with
  | .ok r => return r
  | .error e => return .error (toString e)

end CadView.Cad.Write
