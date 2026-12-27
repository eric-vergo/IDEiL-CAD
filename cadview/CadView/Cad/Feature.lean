/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.SeveralView
import CadView.Cad.Source

/-!
# The features of a part, from its elaborated file

A part is a file with one definition for each step, a *feature*. The entry point `list` gives the
commands of the file and its features, each with the operation that makes it, the arguments as they
are written, and the earlier features it uses. It reads the syntax and the elaborated declarations,
and evaluates nothing, so it costs no geometry and needs no check of a proof.

A body is read from the outside in. What only wraps a value (`.ok`, `pure`, `return`, a `do` block
of one line, `LeanKernel.feature`, brackets) is passed over; `LeanKernel.suppressed` marks the
feature as switched off. What remains is a call when its function is one of leancad's, or any
other, and gives solids. Every other body is `code`: it is listed, and nothing is claimed about it.
Thus no table of operations is needed here, and a new operation of leancad is known by its name.

The entry point `state` evaluates one feature as `#cad` would (`CadView.Cad.View.shapeOf`) and says
whether leancad builds it, with leancad's mark, or refuses it, and which feature refused first.

The answers are JSON texts, since the worker links none of this package. Their shape is that of
`Ideil.Core.Cad.Features` and `Ideil.Core.Cad.Built`, whose field names the structures here repeat.

## Main definitions

* `CadView.Cad.Feature.list`: the entry point for the features.
* `CadView.Cad.Feature.state`: the entry point for the state of one feature.

## Tags

CAD, feature, worker
-/

namespace CadView.Cad.Feature

open Lean Meta Elab LeanKernel

/-! ### The answer -/

/-- A place in the text: line and column in characters, both from 0. -/
structure Pos where
  /-- The line. -/
  line : Nat
  /-- The column. -/
  col : Nat
  deriving ToJson, Inhabited

/-- A piece of the text, without the character at `stop`. -/
structure Span where
  /-- Its start. -/
  start : Pos
  /-- Its end. -/
  stop : Pos
  deriving ToJson, Inhabited

/-- How much of a feature is understood. -/
inductive Grade where
  /-- Known operations on features and on values that are written out. -/
  | full
  /-- A call with an argument that is computed, or of a function that is not leancad's. -/
  | partly
  /-- Anything else. -/
  | code
  deriving ToJson, BEq, Inhabited

/-- What a definition gives. -/
inductive Kind where
  /-- One solid. -/
  | solid
  /-- Several bodies. -/
  | bodies
  /-- A loft. -/
  | loft
  /-- A sketch. -/
  | sketch
  /-- A function that gives one of these. -/
  | function
  /-- A value that holds some of these. -/
  | group
  deriving ToJson, BEq, Inhabited

/-- The kind of a parameter. -/
inductive ArgKind where
  /-- A number. -/
  | number
  /-- A point or a vector. -/
  | point
  /-- True or false. -/
  | check
  /-- A type that lists its values. -/
  | choice
  /-- A text or a name. -/
  | text
  /-- A solid or bodies. -/
  | solid
  /-- A sketch. -/
  | sketch
  /-- A selector of edges. -/
  | edges
  /-- A selector of faces. -/
  | faces
  /-- A function that says yes or no. -/
  | rule
  /-- A list. -/
  | list
  /-- Another type. -/
  | other
  deriving ToJson, BEq, Inhabited

/-- An argument of a call. -/
structure Arg where
  /-- The parameter. -/
  name : String
  /-- Its kind. -/
  kind : ArgKind := .other
  /-- The place of the value, `none` when it is not written. -/
  span? : Option Span := none
  /-- The text there. -/
  text : String := ""
  /-- True for `(name := value)`. -/
  named : Bool := false
  /-- True when the value is written out. -/
  plain : Bool := true
  /-- The feature that the value names. -/
  feature? : Option Nat := none
  /-- The calls in the value. -/
  calls : Array Nat := #[]
  deriving ToJson, Inhabited

/-- A call in the body of a feature. -/
structure Call where
  /-- The short name of the operation. -/
  operation : String
  /-- The function. -/
  callee : String := ""
  /-- Its place. -/
  span : Span
  /-- Its arguments. -/
  args : Array Arg := #[]
  /-- The call around it. -/
  parent? : Option Nat := none
  deriving ToJson, Inhabited

/-- A theorem linked to a feature. -/
structure LinkedTheorem where
  /-- Its full name. -/
  decl : String
  /-- Its name as written. -/
  name : String
  /-- The line of its name in this file. -/
  line? : Option Nat := none
  deriving ToJson, Inhabited

/-- A definition that makes a solid. -/
structure Item where
  /-- Its full name. -/
  decl : Name
  /-- Its name as written. -/
  name : String
  /-- What it gives. -/
  kind : Kind := .solid
  /-- Its docstring. -/
  doc : String := ""
  /-- The command. -/
  span : Span
  /-- Its name. -/
  nameSpan? : Option Span := none
  /-- Its value. -/
  bodySpan? : Option Span := none
  /-- The calls. -/
  calls : Array Call := #[]
  /-- The features that it uses. -/
  uses : Array Nat := #[]
  /-- How much is understood. -/
  grade : Grade := .code
  /-- True when it is switched off. -/
  suppressed : Bool := false
  /-- True when it has an error or uses `sorry`. -/
  broken : Bool := false
  /-- The theorems linked to it. -/
  theorems : Array LinkedTheorem := #[]
  deriving ToJson, Inhabited

/-- What a command is. -/
inductive CommandKind where
  /-- A definition that makes a solid. -/
  | feature
  /-- `#cad` or `#sketch`. -/
  | shown
  /-- A theorem or an example. -/
  | statement
  /-- Another definition. -/
  | definition
  /-- `open`, `namespace`, `set_option` and their kin. -/
  | setting
  /-- The text of a module. -/
  | note
  /-- Any other command. -/
  | code
  deriving ToJson, BEq, Inhabited

/-- A command of the file. -/
structure Command where
  /-- Its place. -/
  span : Span
  /-- What it is. -/
  kind : CommandKind := .code
  /-- The name that it declares, or its first word. -/
  name : String := ""
  /-- The features that it is about. -/
  features : Array Nat := #[]
  deriving ToJson, Inhabited

/-- The answer of `list`. -/
structure Answer where
  /-- The commands that have a place. -/
  commands : Array Command := #[]
  /-- The features. -/
  features : Array Item := #[]
  deriving ToJson, Inhabited

/-- leancad's mark on a shape. -/
inductive ShapeMark where
  /-- By exact arithmetic alone. -/
  | exact
  /-- From numbers rounded on purpose. -/
  | rounded
  /-- With floating point in some part, or when that is not ruled out. -/
  | approximate
  deriving ToJson, BEq, Inhabited

/-- What the boundary of a feature says about the features that it uses. The boundaries are compared
part by part (`sameBoundary`), so everything but `untold` is certain. -/
inductive Effect where
  /-- Nothing is known, or it is another solid than each of them. -/
  | untold
  /-- It is the same solid as each of these features, which it uses. -/
  | sameAs (of : Array Name)
  /-- Its boundary is empty: nothing is left. -/
  | nothing
  /-- It has several bodies, and in each of these pairs the two are shown to have some volume in
  common. With `seems` that rests on recipes that are not exact. -/
  | overlap (pairs : Array (String × String)) (seems : Bool := false)
  /-- An incomplete overlap check, by position in the list of body names. `skipped` holds
  floating-point recipes, `pairs` the known overlaps, and `unresolved` the bodies in undecided
  pairs. With `limited`, there were too many such pairs to check their boxes. -/
  | mixed (skipped : Array Nat) (pairs : Array (Nat × Nat)) (seems : Bool)
      (unresolved : Array Nat := #[]) (limited : Bool := false)
  deriving ToJson, Inhabited

/-- The answer of `state`. -/
inductive Built where
  /-- leancad builds it. -/
  | built (mark : ShapeMark) (bodies : Array String) (effect : Effect)
  /-- leancad refuses it. -/
  | refused (why operation : String) (origin? : Option Name)
  /-- It has an error. -/
  | broken
  /-- It is not evaluated. -/
  | notEvaluated (why : String)
  deriving ToJson, Inhabited

/-! ### Types -/

/-- The type of several bodies. It is named by its text, as a file's leancad may have none. -/
def bodiesName : Name := `LeanKernel.Bodies

/-- The type of a sketch, whose package this one does not import. -/
def sketchName : Name := `Sketch

/-- What a value of the type `ty` is, `none` when it holds nothing that a view shows. -/
def kindOf? (ty : Expr) : MetaM (Option Kind) := do
  let ty ← whnfR ty
  let inner ← if ty.isAppOfArity ``Except 2 then whnfR ty.appArg! else pure ty
  if inner.isConstOf ``Solid then return some .solid
  if inner.isConstOf bodiesName then return some .bodies
  if inner.isConstOf sketchName then return some .sketch
  if inner.isConstOf ``Loft || inner.isConstOf ``Loft.Built then return some .loft
  let holds := ty.getUsedConstants.any fun c =>
    [``Solid, ``Loft, ``Loft.Built, bodiesName].contains c
  return if holds then some .group else none

/-- What a definition of the type `ty` is as a feature. -/
def featureKind? (ty : Expr) : MetaM (Option Kind) :=
  forallTelescopeReducing ty fun xs last => do
    let some k ← kindOf? last | return none
    return some (if xs.isEmpty then k else .function)

/-- True for a type of numbers. -/
def isNumber (ty : Expr) : Bool :=
  [``Nat, ``Int, ``Rat, ``Float, ``Surd, `Real].any ty.isConstOf

/-- True for pairs of numbers, also longer ones. -/
partial def isNumbers (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  if isNumber ty then return true
  if ty.isAppOfArity ``Prod 2 then
    return (← isNumbers ty.appFn!.appArg!) && (← isNumbers ty.appArg!)
  return false

/-- The namespace of the functions of a value of the type `ty`, results aside: `LeanKernel.Bodies`
for `Res Bodies`. -/
def headOf (ty : Expr) : MetaM Name := do
  let ty := ty.cleanupAnnotations
  let whole ← whnfR ty
  let inner := if whole.isAppOfArity ``Except 2 then whole.appArg!.cleanupAnnotations else ty
  return inner.getAppFn.constName?.getD .anonymous

/-- The kind of a parameter of the type `ty`. -/
partial def argKind (ty : Expr) : MetaM ArgKind := do
  let ty := ty.cleanupAnnotations
  if ty.isConstOf ``P3 then return .point
  let ty ← whnfR ty
  if isNumber ty then return .number
  if ty.isAppOf ``V3 || (← isNumbers ty) then return .point
  if ty.isConstOf ``Bool || ty.isProp then return .check
  if ty.isConstOf ``String || ty.isConstOf ``Name then return .text
  match ← kindOf? ty with
  | some .sketch => return .sketch
  | some .group => return .list
  | some _ => return .solid
  | none => pure ()
  if ty.isForall then
    return ← forallTelescopeReducing ty fun _ last => do
      let last ← whnfR last
      return if last.isConstOf ``Bool || last.isProp then .rule else .other
  let named := ty.getUsedConstants.filterMap fun c =>
    match c with
    | .str _ s => if c.getRoot == `LeanKernel then some s else none
    | _ => none
  if named.any (·.startsWith "Edge") then return .edges
  if named.any (·.startsWith "Face") then return .faces
  if ty.isAppOf ``List || ty.isAppOf ``Array then return .list
  if let .const c _ := ty.getAppFn then
    if let some (.inductInfo i) := (← getEnv).find? c then
      let bare ← i.ctors.allM fun k => return (← getConstInfoCtor k).numFields == 0
      if bare && i.ctors.length > 1 then return .choice
  return .other

/-! ### The reading of a body -/

/-- A parameter that a call can be given a value for. -/
structure Param where
  /-- Its name. -/
  name : String
  /-- Its kind. -/
  kind : ArgKind
  /-- The type's name, for the value before the dot of `x.f`. -/
  head : Name
  /-- True when the call may leave it out. -/
  optional : Bool
  /-- For a function: the namespace of the value that it takes first. -/
  takes : Name := .anonymous
  deriving Inhabited

/-- What is known of a function. -/
structure Callee where
  /-- Its explicit parameters. -/
  params : Array Param
  /-- True when it gives something that a view shows. -/
  makes : Bool
  /-- The namespace of the value that it gives (`headOf`). -/
  gives : Name := .anonymous
  deriving Inhabited

/-- What the reading of one file knows. -/
structure Ctx where
  /-- The text. -/
  map : FileMap
  /-- The features by their full names. -/
  features : NameMap Nat
  /-- The constant at each name in the text, by the bytes of its place. -/
  names : Std.HashMap (Nat × Nat) Name := {}
  /-- The namespace of the command. -/
  currNamespace : Name := .anonymous
  /-- The open namespaces of the command. -/
  openDecls : List OpenDecl := []
  /-- The names that `fun` gives to values inside the body, each with the namespace of its type. -/
  locals : NameMap Name := {}

/-- The state of the reading of one body. -/
structure State where
  /-- The calls so far. -/
  calls : Array Call := #[]
  /-- True when `suppressed` was passed. -/
  suppressed : Bool := false
  /-- The functions met, in the whole file. -/
  callees : NameMap Callee := {}

/-- The monad of the reading. -/
abbrev ReadM := ReaderT Ctx <| StateRefT State MetaM

/-- The range of `stx` as a span. -/
def spanOf (map : FileMap) (r : Lean.Syntax.Range) : Span :=
  let p := fun (i : String.Pos.Raw) =>
    let q := map.toPosition i; (⟨q.line - 1, q.column⟩ : Pos)
  ⟨p r.start, p r.stop⟩

/-- The place of `stx`, from its first token to its last. -/
def rangeOf? (stx : Syntax) : Option Lean.Syntax.Range := stx.getRange? (canonicalOnly := true)

/-- The constant and the fields after it that the identifier `stx` stands for. -/
def constAt? (stx : Syntax) : ReadM (Option (Name × List String)) := do
  let ctx ← read
  if ctx.locals.contains stx.getId.eraseMacroScopes then return none
  if stx.isIdent && ctx.features.contains stx.getId then return some (stx.getId, [])
  if let some r := rangeOf? stx then
    if let some c := ctx.names[(r.start.byteIdx, r.stop.byteIdx)]? then return some (c, [])
  let env ← getEnv
  let found := ResolveName.resolveGlobalName env (← getOptions) ctx.currNamespace ctx.openDecls
    stx.getId.eraseMacroScopes
  return found.find? (·.2.isEmpty) <|> found.head?

/-- What the function `c` takes and gives. -/
def callee (c : Name) : ReadM Callee := do
  if let some k := (← get).callees.find? c then return k
  let some info := (← getEnv).find? c | return default
  let k ← try
      forallTelescopeReducing info.type fun xs last => do
        let mut params := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isExplicit then
            let ty := d.type.cleanupAnnotations
            let inner := if ty.isAppOf ``List || ty.isAppOf ``Except then ty.appArg! else ty
            params := params.push
              { name := d.userName.eraseMacroScopes.toString (escape := false), kind := ← argKind ty
                head := inner.getAppFn.constName?.getD .anonymous
                optional := d.type.isOptParam || d.type.isAutoParam
                takes := ← if ty.isForall then headOf ty.bindingDomain! else pure .anonymous }
        return { params, makes := (← kindOf? last).isSome, gives := ← headOf last }
    catch _ => pure default
  modify fun s => { s with callees := s.callees.insert c k }
  return k

/-- A call as it is written: the function, the value before the dot of `x.f`, and the arguments. -/
structure Written where
  /-- The function. -/
  callee : Name
  /-- The value before the dot. -/
  receiver? : Option Syntax := none
  /-- The arguments. -/
  args : Array Syntax := #[]

/-- The functions that only hand on their last argument. -/
def wrappers : List Name := [``Except.ok, ``Pure.pure, `LeanKernel.feature]

/-- `suppressed input x`, which gives `input` in the place of `x`. -/
def suppressor : Name := `LeanKernel.suppressed

/-- The arguments of `args` that stand in their places, without those with names. -/
def placed (args : Array Syntax) : Array Syntax :=
  args.filter (·.getKind != ``Parser.Term.namedArgument)

/-- The function `field` in the namespace `head`, the type of the value before the dot. When that is
not known (`.anonymous`), it is the one type of a part that has such a function; where several have
one, as `split` of a solid and of bodies, there is no telling. -/
def fieldOf? (field : String) (head : Name) : ReadM (Option Name) := do
  let env ← getEnv
  let has (ns : Name) : Bool := env.contains (ns ++ field.toName)
  if !head.isAnonymous then return if has head then some (head ++ field.toName) else none
  match [``Solid, bodiesName, ``Loft, ``Loft.Built, sketchName].filter has with
  | [ns] => return some (ns ++ field.toName)
  | _ => return none

mutual

/-- The namespace of the type of the value `stx`, results aside: `LeanKernel.Bodies` for `(← two)`
when `two` is a `Res Bodies`. It is `.anonymous` when that is not known. -/
partial def typeAt (stx : Syntax) : ReadM Name := do
  let stx ← peel stx
  if [`«term_\_», `«term_∪_», `«term_∩_»].contains stx.getKind then return ``Solid
  if stx.isIdent then
    if let some head := (← read).locals.find? stx.getId.eraseMacroScopes then return head
    if let some (c, []) ← constAt? stx then return (← callee c).gives
  match ← written? stx with
  | some w => return (← callee w.callee).gives
  | none => return .anonymous

/-- The call that `stx` is, when its function is a constant. -/
partial def written? (stx : Syntax) : ReadM (Option Written) := do
  match stx.getKind with
  | ``Parser.Term.app =>
    let some w ← written? stx[0] | return none
    return some { w with args := w.args ++ stx[1].getArgs }
  | `«term_<|_» | `«term_$__» =>
    let some w ← written? stx[0] | return none
    return some { w with args := w.args.push stx[2] }
  | `«term_|>_» =>
    let some w ← written? stx[2] | return none
    return some { w with args := w.args.push stx[0] }
  | ``Parser.Term.proj | ``Parser.Term.pipeProj =>
    unless stx[2].isIdent do return none
    let field := stx[2].getId.eraseMacroScopes
    let ctx ← read
    let c? := (rangeOf? stx[2]).bind fun r => ctx.names[(r.start.byteIdx, r.stop.byteIdx)]?
    let c? ← if c?.isSome then pure c? else fieldOf? field.toString (← typeAt stx[0])
    let some c := c? | return none
    let args := if stx.getKind == ``Parser.Term.pipeProj then stx[4].getArgs else #[]
    return some { callee := c, receiver? := some stx[0], args }
  | ``Parser.Term.dotIdent =>
    let ctx ← read
    let known? := [stx, stx[1]].findSome? fun s => (rangeOf? s).bind fun r =>
      ctx.names[(r.start.byteIdx, r.stop.byteIdx)]?
    if let some c := known? then return some { callee := c }
    let id := stx[1].getId.eraseMacroScopes
    if id == `ok then return some { callee := ``Except.ok }
    return (← fieldOf? id.toString .anonymous).map ({ callee := · })
  | `ident =>
    let ctx ← read
    -- (`s.filletedOn` of a value `s` that `fun s => …` names)
    if let .str x f := stx.getId.eraseMacroScopes then
      if let some head := ctx.locals.find? x then
        return (← fieldOf? f head).map
          ({ callee := ·, receiver? := some (mkIdentFrom stx x) })
    let found ← constAt? stx
    -- `base.filleted`: the elaborator gives the function for the whole, the text the part before
    -- the dot
    let split := (ResolveName.resolveGlobalName (← getEnv) (← getOptions) ctx.currNamespace
      ctx.openDecls stx.getId.eraseMacroScopes)
    let found := if split.any (·.2.isEmpty) then found.map ((·.1, [])) else
      (split.find? (!·.2.isEmpty)).orElse fun _ => found
    match found with
    | some (c, []) =>
      -- (`s.shelledOn` of a value `s` of the body, as in `fun s => s.shelledOn …`)
      if let .str x f := stx.getId.eraseMacroScopes then
        if !x.isAnonymous && split.isEmpty && c.getString! == f then
          return some { callee := c, receiver? := some (mkIdentFrom stx x) }
      return some { callee := c }
    | some (c, fields) =>
      let whole? := (rangeOf? stx).bind fun r => ctx.names[(r.start.byteIdx, r.stop.byteIdx)]?
      let f? ← if whole?.isSome then pure whole? else
        fieldOf? (".".intercalate fields) (← callee c).gives
      let some f := f? | return none
      let some r := rangeOf? stx | return none
      let short := (".".intercalate fields).utf8ByteSize + 1
      let r : Lean.Syntax.Range := ⟨r.start, ⟨r.stop.byteIdx - short⟩⟩
      let x := mkIdentFrom (.ofRange r) c (canonical := true)
      return some { callee := f, receiver? := some x }
    | none => return none
  | _ => return none

/-- `stx` without what only wraps it. Two wrappers change what a term gives, and are passed over
only around the value of a feature (`whole`): `suppressed`, which `State.suppressed` says there, and
`feature`, which names the faces that a step makes. Around a step inside they stay calls. -/
partial def peel (stx : Syntax) (whole : Bool := false) : ReadM Syntax := do
  match stx.getKind with
  | ``Parser.Term.paren | ``Parser.Term.typeAscription | ``Parser.Term.nestedAction
  | ``Parser.Term.doExpr =>
    peel stx[if stx.getKind == ``Parser.Term.doExpr then 0 else 1] whole
  | ``Parser.Term.do =>
    let items := match stx[1].getKind with
      | ``Parser.Term.doSeqBracketed => stx[1][1].getArgs
      | _ => stx[1][0].getArgs
    match items with
    | #[item] => peel item[0] whole
    | _ => return stx
  | ``Parser.Term.doReturn => if stx[1].getNumArgs == 1 then peel stx[1][0] whole else return stx
  -- `open Sketch.Build in …`
  | ``Parser.Term.open => peel stx[3] whole
  | ``Parser.Term.app | `«term_<|_» | `«term_$__» | `«term_|>_» =>
    let some w ← written? stx | return stx
    let args := placed w.args
    if w.receiver?.isNone then
      if wrappers.contains w.callee && args.size == 1 &&
          (whole || w.callee != `LeanKernel.feature) then
        return ← peel args[0]! whole
      if whole && w.callee == suppressor && args.size == 2 then
        modify ({ · with suppressed := true })
        return ← peel args[1]! whole
    return stx
  | _ => return stx

end

/-- The feature that `stx` names, brackets and arrows aside. -/
def featureAt? (stx : Syntax) : ReadM (Option Nat) := do
  let stx ← peel stx
  unless stx.isIdent do return none
  match ← constAt? stx with
  | some (c, []) => return (← read).features.find? c
  | _ => return none

/-- The members of a list that is written out. -/
def members? (stx : Syntax) : Option (Array Syntax) :=
  match stx.getKind with
  | `«term[_]» | `«term#[_,]» => some stx[1].getSepArgs
  | _ => none

/-- True when the value `stx` is written out (`Ideil.Core.Cad.Arg.plain`). -/
partial def isPlain (stx : Syntax) : ReadM Bool := do
  match stx.getKind with
  | `num | `scientific | `str | `char | `name => return true
  | ``Parser.Term.paren | ``Parser.Term.nestedAction | ``Parser.Term.doExpr | ``Parser.Term.do
  | ``Parser.Term.doReturn =>
    let inner ← peel stx
    if inner == stx then return false
    isPlain inner
  | ``Parser.Term.namedArgument => isPlain stx[3]
  | `«term-_» => isPlain stx[1]
  | `«term_/_» => return isDigits stx[0] && isDigits stx[2]
  | `«term_\_» | `«term_∪_» | `«term_∩_» => return (← isPlain stx[0]) && (← isPlain stx[2])
  | ``Parser.Term.tuple | ``Parser.Term.anonymousCtor =>
    let parts := stx[1].getArgs.flatMap fun a => if a.getKind == nullKind then a.getArgs else #[a]
    (parts.filter (!·.isAtom)).allM isPlain
  | ``Parser.Term.dotIdent => return true
  | `ident =>
    match ← constAt? stx with
    | some (c, []) =>
      return (← read).features.contains c || (← getEnv).isConstructor c ||
        [`LeanKernel, `Sketch].contains c.getRoot
    | _ => return false
  | ``Parser.Term.app | ``Parser.Term.proj | ``Parser.Term.pipeProj | `«term_<|_» =>
    let some w ← written? stx | return false
    unless (← getEnv).isConstructor w.callee || [`LeanKernel, `Sketch].contains w.callee.getRoot ||
      (← read).features.contains w.callee || wrappers.contains w.callee do return false
    if let some r := w.receiver? then
      unless ← isPlain r do return false
    w.args.allM isPlain
  | _ =>
    if let some l := members? stx then l.allM isPlain else return false
where
  /-- True for a number, also with a sign or in brackets. -/
  isDigits (s : Syntax) : Bool :=
    match s.getKind with
    | `num | `scientific => true
    | `«term-_» | ``Parser.Term.paren => isDigits s[1]
    | _ => false

/-- The text of `r`. -/
def textAt (r : Lean.Syntax.Range) : ReadM String :=
  return String.Pos.Raw.extract (← read).map.source r.start r.stop

mutual

/-- Reads the value `stx` of the parameter `p`, which stands in the call `parent`. -/
partial def argOf (parent : Nat) (p : Param) (stx : Syntax) (named : Bool) : ReadM Arg := do
  let some r := rangeOf? stx | return { name := p.name, kind := p.kind }
  let mut out : Arg :=
    { name := p.name, kind := p.kind, span? := some (spanOf (← read).map r)
      text := ← textAt r, named, plain := ← isPlain stx }
  if p.kind == .rule || p.kind == .other || !p.takes.isAnonymous then
    -- a function that is written out: the call that it makes
    let fn ← peel stx
    if fn.getKind == ``Parser.Term.fun && fn[1].getKind == ``Parser.Term.basicFun then
      let bound := match fn[1][0].getArgs with
        | #[x] => if x.isIdent && !p.takes.isAnonymous then some x.getId.eraseMacroScopes else none
        | _ => none
      let i? ← withReader (fun c => match bound with
          | some x => { c with locals := c.locals.insert x p.takes }
          | none => c) do
        callOf (← peel fn[1][3]) (some parent)
      return { out with calls := i?.toArray }
  unless p.kind == .solid || p.kind == .list || p.kind == .other do return out
  out := { out with feature? := ← featureAt? stx }
  if out.feature?.isNone then
    let inner ← peel stx
    let parts := (members? inner).getD #[inner]
    for m in parts do
      if (← featureAt? m).isNone then
        if let some i ← callOf (← peel m) (some parent) then
          out := { out with calls := out.calls.push i }
  return out

/-- Reads the call that `stx` is, and gives its place in `State.calls`; `none` when it is none. -/
partial def callOf (stx : Syntax) (parent? : Option Nat) : ReadM (Option Nat) := do
  let some r := rangeOf? stx | return none
  let i := (← get).calls.size
  if i ≥ 256 then return none
  let put (operation : String) (callee : Name) (args : ReadM (Array Arg)) : ReadM (Option Nat) := do
    let call : Call :=
      { operation, callee := callee.toString, span := spanOf (← read).map r, parent? }
    modify fun s => { s with calls := s.calls.push call }
    let args ← args
    modify fun s => { s with calls := s.calls.modify i ({ · with args }) }
    return some i
  let two (operation : String) (callee : Name) := put operation callee do
    let p (n : String) : Param := { name := n, kind := .solid, head := ``Solid, optional := false }
    return #[← argOf i (p "a") stx[0] false, ← argOf i (p "b") stx[2] false]
  match stx.getKind with
  | `«term_\_» => two "diff" ``SDiff.sdiff
  | `«term_∪_» => two "union" ``Union.union
  | `«term_∩_» => two "inter" ``Inter.inter
  | _ =>
    let some w ← written? stx | return none
    let env ← getEnv
    if env.isConstructor w.callee && w.callee.getPrefix != ``Solid then return none
    let k ← callee w.callee
    -- (its type does not say that it gives a solid)
    unless k.makes || w.callee == suppressor do return none
    let isFeature := (← read).features.contains w.callee
    if isFeature && k.params.isEmpty then return none
    let known := !isFeature && [`LeanKernel, `Sketch].contains w.callee.getRoot
    put (if known then w.callee.componentsRev.head!.toString else "call") w.callee do
      let named := w.args.filterMap fun a =>
        if a.getKind == ``Parser.Term.namedArgument then some (a[1].getId.eraseMacroScopes, a[3])
        else none
      let mut out : Array (Option Arg) := .replicate k.params.size none
      if let some x := w.receiver? then
        let j := (k.params.findIdx? (·.head == w.callee.getPrefix)).getD 0
        if let some p := k.params[j]? then out := out.set! j (some (← argOf i p x false))
      let mut extra := #[]
      for (n, v) in named do
        let n := n.toString (escape := false)
        if let some j := k.params.findIdx? (·.name == n) then
          out := out.set! j (some (← argOf i k.params[j]! v true))
        else
          extra := extra.push (← argOf i
            { name := s!"argument {n}", kind := .other, head := .anonymous, optional := false }
            v true)
      for a in placed w.args do
        match out.findIdx? (·.isNone) with
        | some j => out := out.set! j (some (← argOf i k.params[j]! a false))
        | none =>
          extra := extra.push (← argOf i
            { name := s!"argument {out.size + extra.size + 1}", kind := .other
              head := .anonymous, optional := false } a false)
      let rest := (out.zip k.params).filterMap fun (a?, p) =>
        a? <|> if p.optional then some { name := p.name, kind := p.kind } else none
      return rest ++ extra

end

/-- Reads the body `stx` of a feature: its calls, and how much is understood. -/
def bodyOf (stx : Syntax) (kind : Kind) : ReadM (Array Call × Grade × Bool) := do
  modify ({ · with calls := #[], suppressed := false })
  let inner ← peel stx (whole := true)
  if let some f ← featureAt? inner then
    let some r := rangeOf? inner | return (#[], .code, false)
    let span := spanOf (← read).map r
    let arg : Arg := { name := "part", kind := .solid, span? := some span, text := ← textAt r
                       feature? := some f }
    return (#[{ operation := "same", span, args := #[arg] }], .full, (← get).suppressed)
  let found? ← callOf inner none
  let s ← get
  if found?.isNone then return (#[], .code, s.suppressed)
  let whole := s.calls.all fun c => c.operation != "call" && c.args.all (·.plain)
  return (s.calls, if whole && kind != .function then .full else .partly, s.suppressed)

/-! ### The commands -/

/-- The syntax of the command of the tree `t`, with its context. -/
partial def commandOf? (ctx? : Option ContextInfo) : InfoTree → Option (Syntax × ContextInfo)
  | .context i t => commandOf? (i.mergeIntoOuter? ctx?) t
  | .node (.ofCommandInfo c) _ => ctx?.map (c.stx, ·)
  | .node _ cs => cs.toArray.findSome? (commandOf? ctx?)
  | .hole _ => none

/-- The declarations in the command `stx`: itself, those of a `mutual` block, and the one that
follows `… in`. -/
partial def declarationsIn (stx : Syntax) : Array Syntax :=
  match stx.getKind with
  | ``Parser.Command.declaration => #[stx]
  | ``Parser.Command.mutual => stx[1].getArgs.flatMap declarationsIn
  | ``Parser.Command.in => declarationsIn stx[2]
  | _ => #[]

/-- The first word of `stx`. -/
partial def firstWord : Syntax → String
  | .atom _ v => v.trimAscii.toString
  | .ident _ raw _ _ => raw.toString
  | .node _ _ as => (as.findSome? fun a =>
      let w := firstWord a; if w.isEmpty then none else some w).getD ""
  | .missing => ""

/-- The words that start a command which only sets something for those after it. -/
def settings : List String :=
  ["open", "namespace", "section", "end", "variable", "universe", "set_option", "attribute",
    "noncomputable", "export", "local", "scoped", "public", "omit", "include"]

/-- The kind of the command `stx`, features aside. -/
partial def commandKind (stx : Syntax) : CommandKind :=
  match stx.getKind with
  | ``Parser.Command.moduleDoc => .note
  | ``Parser.Command.in => commandKind stx[2]
  | ``Parser.Command.declaration =>
    match stx[1].getKind with
    | ``Parser.Command.theorem | ``Parser.Command.example => .statement
    | ``Parser.Command.axiom => .code
    | _ => .definition
  | ``Parser.Command.mutual => .definition
  | _ =>
    let w := firstWord stx
    if w == "#cad" || w == "#sketch" then .shown
    else if settings.contains w then .setting else .code

/-- A definition of the file before its body is read. -/
structure Draft where
  /-- Its place among the commands. -/
  command : Nat
  /-- The declaration. -/
  stx : Syntax
  /-- The context of the command. -/
  ctx : ContextInfo
  /-- The tree of the command. -/
  tree : InfoTree
  /-- What is known now. -/
  item : Item

/-- True when the type written in `sig` names something that a view shows. -/
partial def namesShape (sig : Syntax)
    (types : List String := ["Solid", "Bodies", "Loft", "Built"]) : Bool :=
  match sig with
  | .ident _ _ n _ => types.contains n.getString!
  | .node _ _ as => as.any (namesShape · types)
  | _ => false

/-- The value written in the declaration `d` (`def …`), and its place. -/
def valueIn? (d : Syntax) : Option Syntax :=
  d.getArgs.find? fun a =>
    [``Parser.Command.declValSimple, ``Parser.Command.declValEqns,
      ``Parser.Command.whereStructInst].contains a.getKind

/-- True when the definition of `info` has an error: Lean put a `sorry` of its own into it. One that
the text writes is not an error. -/
def hasError (info : ConstantInfo) : Bool :=
  info.type.hasSyntheticSorry || (info.value? (allowOpaque := true)).any (·.hasSyntheticSorry)

/-- The feature that the declaration `stx` is, without its body. -/
def draft? (map : FileMap) (command : Nat) (whole : Syntax) (tree : InfoTree) (ctx : ContextInfo)
    (stx : Syntax) : MetaM (Option Draft) := do
  let d := stx[1]
  unless [``Parser.Command.definition, ``Parser.Command.abbrev, ``Parser.Command.opaque].contains
    d.getKind do return none
  let id := d[1][0]
  unless id.isIdent do return none
  let env ← getEnv
  let short := id.getId.eraseMacroScopes
  let full := if (`_root_).isPrefixOf short then short.replacePrefix `_root_ .anonymous
    else ctx.currNamespace ++ short
  let decl? := [full, mkPrivateName env full].find? fun n => env.contains n && Source.ofFile env n
  let decl := decl?.getD full
  let info? := decl?.bind env.find?
  let kind? ← match info? with
    | some info => try featureKind? info.type catch _ => pure none
    | none => pure (if namesShape d[2] then some .solid
        else if namesShape d[2] ["Sketch"] then some .sketch else none)
  let some kind := kind? | return none
  let some r := rangeOf? whole | return none
  let doc ← match decl? with
    | some n => (·.getD "") <$> findDocString? env n
    | none => pure ""
  let value? := valueIn? d
  let body? := value?.map fun v => if v.getKind == ``Parser.Command.declValSimple then v[1] else v
  let broken := match info? with
    | none => true
    | some info => hasError info
  return some { command, stx, ctx, tree, item := {
    decl, name := short.toString, kind, doc := doc.trimAscii.toString, span := spanOf map r
    nameSpan? := (rangeOf? id).map (spanOf map)
    bodySpan? := (body?.bind rangeOf?).map (spanOf map), broken } }

/-- The constants at the names in the text of the tree `t`. -/
partial def namesOf (t : InfoTree) (acc : Std.HashMap (Nat × Nat) Name) :
    Std.HashMap (Nat × Nat) Name :=
  match t with
  | .context _ t => namesOf t acc
  | .hole _ => acc
  | .node i cs =>
    let acc := match i with
      | .ofTermInfo ti =>
        match ti.expr.getAppFn.constName?, rangeOf? ti.stx with
        | some c, some r =>
          let one := ti.stx.isIdent || ti.stx.getKind == ``Parser.Term.dotIdent
          if one && !ti.isBinder then acc.insert (r.start.byteIdx, r.stop.byteIdx) c else acc
        | _, _ => acc
      | _ => acc
    cs.foldl (fun acc t => namesOf t acc) acc

/-- The features that the constants `cs` lead to: those among them, and those behind other
definitions of the file, but not those behind a feature. -/
def featuresIn (env : Environment) (features : NameMap Nat) (cs : Array Name) : Array Nat :=
  Id.run do
    let mut out := #[]
    let mut seen : NameSet := {}
    let mut todo := cs
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      if let some i := features.find? c then
        out := out.push i
      else if Source.ofFile env c then
        if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then
          todo := todo ++ v.getUsedConstants
    return out.qsort (· < ·)

/-- The commands and the features of the file of `trees`. -/
def read (map : FileMap) (trees : Array InfoTree) : MetaM Answer := do
  let env ← getEnv
  let mut commands : Array Command := #[]
  let mut drafts : Array Draft := #[]
  for t in trees do
    let some (stx, ctx) := commandOf? none t | continue
    let some r := rangeOf? stx | continue
    if r.start == r.stop || Parser.isTerminalCommand stx then continue
    let mine := declarationsIn stx
    let name := match mine[0]? with
      | some d => if d[1][1][0].isIdent then d[1][1][0].getId.eraseMacroScopes.toString
        else firstWord d[1]
      | none => firstWord stx
    for d in mine do
      if let some x ← draft? map commands.size stx t ctx d then drafts := drafts.push x
    commands := commands.push { span := spanOf map r, kind := commandKind stx, name }
  drafts := drafts.extract 0 4096
  let features : NameMap Nat := drafts.zipIdx.foldl (fun m (d, i) => m.insert d.item.decl i) {}
  let mut callees : NameMap Callee := {}
  let mut items : Array Item := #[]
  for (d, i) in drafts.zipIdx do
    commands := commands.modify d.command fun c =>
      { c with kind := .feature, features := c.features.push i }
    let mut item := d.item
    if let some v := valueIn? d.stx[1] then
      if v.getKind == ``Parser.Command.declValSimple && v[3].getNumArgs == 0 then
        let ctx : Ctx :=
          { map, features := features.erase item.decl, names := namesOf d.tree {}
            currNamespace := d.ctx.currNamespace, openDecls := d.ctx.openDecls }
        let ((calls, grade, suppressed), s) ← ((bodyOf v[1] item.kind).run ctx).run { callees }
        callees := s.callees
        item := { item with calls, grade, suppressed }
    let used := match (env.find? item.decl).bind (·.value? (allowOpaque := true)) with
      | some v => v.getUsedConstants
      | none => #[]
    -- (the text names features that a definition with an error may have lost)
    let named := item.calls.flatMap fun c => c.args.filterMap (·.feature?)
    let uses := (featuresIn env features used).filter (· != i)
    items := items.push { item with
      uses := (uses ++ named.filter (!uses.contains ·)).toList.eraseDups.toArray.qsort (· < ·) }
  -- the links of `cad_proves`
  for (thm, solid) in linkExt.getState env do
    let some i := solid.consumeMData.getAppFn.constName?.bind features.find? | continue
    let line? := if Source.ofFile env thm then
        (declRangeExt.find? env thm).map (·.selectionRange.pos.line - 1)
      else none
    let linked : LinkedTheorem :=
      { decl := thm.toString, name := (privateToUserName thm).componentsRev.head!.toString, line? }
    items := items.modify i fun x => { x with theorems := x.theorems.push linked }
    if let some l := line? then
      commands := commands.map fun c =>
        if c.kind == .statement && c.span.start.line ≤ l && l ≤ c.span.stop.line &&
          !c.features.contains i then { c with features := c.features.push i } else c
  -- the terms of `#cad`
  let shown := (records env).map fun r =>
    ((map.toPosition ⟨r.start⟩).line - 1,
      featuresIn env features ((env.find? r.decl).bind (·.value?) |>.elim #[] (·.getUsedConstants)))
  commands := commands.map fun c =>
    if c.kind != .shown then c else
      match shown.find? fun (l, _) => c.span.start.line ≤ l && l ≤ c.span.stop.line with
      | some (_, fs) => { c with features := fs }
      | none => c
  return { commands, features := items }

/-- Runs `x` in the environment `env`. -/
def inEnv {α : Type} (env : Environment) (opts : Options) (x : MetaM α) :
    BaseIO (Except String α) := do
  let ctx : Core.Context :=
    { fileName := "<cad>", fileMap := default, options := opts, maxRecDepth := 10000
      maxHeartbeats := 0 }
  match ← (x.run'.toIO ctx { env }).toBaseIO with
  | .ok (a, _) => return .ok a
  | .error e => return .error (toString e)

/-- The commands and the features of the file that `env` elaborates, as the JSON text of an
`Answer`. `trees` are the information trees of the commands of the file. It evaluates nothing. -/
def list (env : Environment) (opts : Options) (trees : Array (Option InfoTree)) :
    BaseIO (Except String String) := do
  let trees := trees.filterMap id
  let some map := Source.fileMapIn? trees | return .ok (toJson ({} : Answer)).compress
  return (← inEnv env opts (read map trees)).map fun a => (toJson a).compress

/-! ### The state of a feature -/

/-- What tells the edges between the same surfaces from each other: the points of `e` at its start,
in its middle and at its stop, or, of a closed curve, its middle and the points a quarter apart. -/
private def edgePoints (e : Edge) : Array F3 :=
  let at_ (x : Curve.At) : P3 := e.curve.point x
  (match e.tips.orElse fun _ => e.ends.map fun (p, q) => (at_ p, at_ q) with
    | some (p, q) => #[p, e.mark, q]
    | none => #[e.mark, at_ (.turn 1 0), at_ (.turn 0 1)]).map P3.float

/-- True when `a` and `b` have the same edges between the same surfaces, and the same whole surfaces
as faces: then they bound the same solid. Whether two surfaces are the same is asked of the kernel
(`Surf.same`), since one surface can be written in several ways; that and the sides of the faces are
exact. The points of an edge lie on its surfaces and only tell which of the curves between them it
is, so a millionth of the size of the solid is enough for them. Two boundaries of one solid that
part its faces in another way are not found to be the same. -/
def sameBoundary (a b : Brep) : Bool := Id.run do
  if a.edges.length != b.edges.length || a.whole.length != b.whole.length then return false
  -- each surface as the first one that is the same, and whether it faces the other way
  let mut firsts : Array Surf := #[]
  let mut numbers : Array (Array (Nat × Bool)) := #[]
  for x in #[a, b] do
    let mut own := #[]
    for s in x.surfs do
      match (Array.range firsts.size).findSome? fun i =>
          (firsts[i]?.bind (·.same s)).map fun turned => (i, turned) with
      | some n => own := own.push n
      | none => own := own.push (firsts.size, false); firsts := firsts.push s
    numbers := numbers.push own
  let faceOf (own : Array (Nat × Bool)) (i : Nat) (out : Bool) : Nat :=
    let (n, turned) := own.getD i (firsts.size, false)
    2 * n + (if out != turned then 1 else 0)
  let wholes (x : Brep) (own : Array (Nat × Bool)) : Array Nat :=
    (x.whole.toArray.map fun (i, out) => faceOf own i out).qsort (· < ·)
  let uses (e : Edge) (own : Array (Nat × Bool)) (back : Bool) : Array Nat :=
    (e.uses.toArray.map fun u =>
      2 * faceOf own u.surf u.out + (if u.fwd != back then 1 else 0)).qsort (· < ·)
  let (na, nb) := (numbers.getD 0 #[], numbers.getD 1 #[])
  if wholes a na != wholes b nb then return false
  let mut left := b.edges.toArray.map fun e =>
    (uses e nb false, uses e nb true, e.ends.isSome, edgePoints e)
  let size := left.foldl (init := 0) fun m (_, _, _, ps) =>
    ps.foldl (init := m) fun m p => max m (max p.x.abs (max p.y.abs p.z.abs))
  let near (ps qs : Array F3) : Bool := ps.size == qs.size && (ps.zip qs).all fun (p, q) =>
    (p.x - q.x).abs + (p.y - q.y).abs + (p.z - q.z).abs ≤ 1e-6 * size
  for e in a.edges do
    let (us, ps, isOpen) := (uses e na false, edgePoints e, e.ends.isSome)
    -- (an edge can run the other way)
    let some i := left.findIdx? fun (vs, back, o, qs) => o == isOpen &&
        (us == vs && near ps qs || isOpen && us == back && near ps qs.reverse)
      | return false
    left := left.eraseIdxIfInBounds i
  return true

/-- The mark of a checked boundary, weakened when the defining term is not clear. -/
private def boundaryMark (clear : Bool) (b : Brep) : ShapeMark :=
  let word := kernelWord b
  if word.exact && clear then .exact
  else if word.mark == .rounded then .rounded else .approximate

/-- What leancad gives for the solid of `r`: its mark and its boundary, or its refusal. -/
def markOf (clear : Bool) (r : Res Solid) : Except (String × String) (ShapeMark × Brep) := do
  let told (e : Refusal) := (e.why, e.operation.getD "")
  let s ← r.mapError told
  let b ← (boundary? s).mapError told
  return (boundaryMark clear b, b)

/-- What leancad gives for the bodies of `r`: the weakest of their marks and their names, or its
refusal. -/
def bodiesMarkOf (clear : Bool) (r : Res Bodies) :
    Except (String × String) (ShapeMark × Array String) := do
  let part ← r.mapError fun e => (e.why, e.operation.getD "")
  let mut mark := ShapeMark.exact
  for x in part.list do
    if let some b := x.shown then
      discard <| (b.mesh (1 / 16)).mapError fun e => (e.why, e.operation.getD "")
      mark := .approximate
      continue
    -- Body.boundary_eq identifies this thunk with Brep.make x.solid. As in boundary?,
    -- refuse a malformed number before forcing it, even for a body already drawn.
    if let some e := badNumber? x.solid then throw (e.why, e.operation.getD "")
    let b ← x.boundary.get.mapError fun e => (e.why, e.operation.getD "")
    match boundaryMark clear b with
    | .exact => pure ()
    | .rounded => if mark == .exact then mark := .rounded
    | .approximate => mark := .approximate
  return (mark, part.list.toArray.map (·.name))

/-- The most pairs of bodies that overlap that a state has. -/
def maxOverlaps : Nat := 6

/-- The most pairs of bodies whose boxes a state looks at. -/
def maxPairs : Nat := 40

/-- Pairs for which a feature cannot rule out overlap, and whether there were too many to try
their boxes. The recipe check alone leaves all its remaining pairs undecided. -/
def quickCheck (b : Bodies) : List Overlap × Bool :=
  let candidates := b.overlaps (boxed := false)
  if candidates.length > maxPairs then (candidates, true)
  else (b.overlaps (boundaries := 0) (cells := 2048), false)

/-- The positions in file order of bodies satisfying a condition. -/
private def positions (b : Bodies) (p : Body → Bool) : Array Nat :=
  let xs := b.list.toArray
  (Array.range xs.size).filter fun i => xs[i]?.any p

private theorem mem_positions (b : Bodies) (p : Body → Bool) (i : Nat) :
    i ∈ positions b p ↔ ∃ x, b.list[i]? = some x ∧ p x := by
  simp only [positions, Array.mem_filter, Array.mem_range, List.size_toArray,
    List.getElem?_toArray]
  cases h : b.list[i]? with
  | none => simp
  | some x =>
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
    simp [hi]

/-- A feature warns about the first known overlaps and names every body that was left out
or belongs to an undecided pair. Only those left out are also skipped by an implicit split. -/
private def effectOf (b : Bodies) (pairs : List Overlap) (limited : Bool) : Effect :=
  let skipped := positions b fun x => x.shown.isSome
  let pending := undecidedBodies pairs limited
  let unknown := positions b fun x => x.shown.isNone && pending.contains x.name
  let sure := if limited then #[] else ((pairs.filter (·.sure)).take maxOverlaps).toArray
  let seems := sure.any (·.mark != .exact)
  if skipped.isEmpty && unknown.isEmpty then
    if sure.isEmpty then .untold else .overlap (sure.map fun p => (p.one, p.other)) seems
  else
    let xs := b.list.toArray
    let index (n : String) := xs.findIdx fun x => x.shown.isNone && x.name == n
    let found := sure.map fun p => (index p.one, index p.other)
    .mixed skipped found seems unknown limited

/-- What the quick overlap check found, including bodies it cannot test. -/
def bodyEffect : Res Bodies → Effect
  | .error _ => .untold
  | .ok b =>
    if b.list.length < 2 then .untold else
    let result := quickCheck b
    effectOf b result.1 result.2

/-- Exactly the floating-point recipes are excluded, independently of the overlap budget. -/
theorem bodyEffect_skipped {b : Bodies} (h2 : 2 ≤ b.list.length) (i : Nat) :
    (∃ x, b.list[i]? = some x ∧ x.shown.isSome) ↔
      ∃ s p m u l, bodyEffect (.ok b) = .mixed s p m u l ∧ i ∈ s := by
  rw [← mem_positions b (fun x => x.shown.isSome)]
  simp only [bodyEffect, ite_eq_right (Nat.not_lt.mpr h2), effectOf]
  split
  · rename_i h
    have hs := (Bool.and_eq_true_iff.mp h).1
    constructor
    · intro hi
      simp [Array.isEmpty_iff.mp hs] at hi
    · rintro ⟨s, p, m, u, l, he, _⟩
      split at he <;> first | contradiction | (split at he <;> contradiction)
  · constructor
    · exact fun hi => ⟨_, _, _, _, _, rfl, hi⟩
    · rintro ⟨s, p, m, u, l, he, hi⟩
      cases he
      exact hi

/-- The second list gives the positions of solid recipes whose names occur in undecided pairs.
As in `#cad`, a name identifies one body when the names are distinct. -/
theorem bodyEffect_unresolved {b : Bodies} (h2 : 2 ≤ b.list.length) (i : Nat) :
    (∃ x, b.list[i]? = some x ∧ x.shown.isNone ∧ ∃ o ∈ (quickCheck b).1,
      ((quickCheck b).2 = true ∨ o.sure = false) ∧ (x.name = o.one ∨ x.name = o.other)) ↔
      ∃ s p m u, bodyEffect (.ok b) = .mixed s p m u (quickCheck b).2 ∧ i ∈ u := by
  have hu : i ∈ positions b (fun x =>
      x.shown.isNone && (undecidedBodies (quickCheck b).1 (quickCheck b).2).contains x.name) ↔
      ∃ x, b.list[i]? = some x ∧ x.shown.isNone ∧ ∃ o ∈ (quickCheck b).1,
        ((quickCheck b).2 = true ∨ o.sure = false) ∧ (x.name = o.one ∨ x.name = o.other) := by
    simp only [mem_positions, Bool.and_eq_true, undecidedBodies_contains]
  rw [← hu]
  simp only [bodyEffect, ite_eq_right (Nat.not_lt.mpr h2), effectOf]
  split
  · rename_i h
    have hs := (Bool.and_eq_true_iff.mp h).2
    constructor
    · intro hi
      simp [Array.isEmpty_iff.mp hs] at hi
    · rintro ⟨s, p, m, u, he, _⟩
      split at he <;> first | contradiction | (split at he <;> contradiction)
  · constructor
    · exact fun hi => ⟨_, _, _, _, rfl, hi⟩
    · rintro ⟨s, p, m, u, he, hi⟩
      cases he
      exact hi

/-- Above the budget every pair left by the recipe check contributes both body names. -/
theorem bodyEffect_limited {b : Bodies} (h2 : 2 ≤ b.list.length)
    (h : maxPairs < (b.overlaps (boxed := false)).length) (i : Nat) :
    (∃ x, b.list[i]? = some x ∧ x.shown.isNone ∧ ∃ o ∈ b.overlaps (boxed := false),
      x.name = o.one ∨ x.name = o.other) ↔
      ∃ s p m u, bodyEffect (.ok b) = .mixed s p m u true ∧ i ∈ u := by
  simpa [quickCheck, h] using bodyEffect_unresolved h2 i

/-- The states found so far. An entry belongs to the environment in which it was found, so it stays
true for as long as the text up to the feature stays. -/
private initialize known : IO.Ref (Array (Environment × Name × Built)) ← IO.mkRef #[]

/-- The boundaries of the last solids that were built, each with its definition. An entry holds for
every environment with this definition, thus also for those of the features below it. -/
private initialize boundaries : IO.Ref (Array (Expr × Name × Brep)) ← IO.mkRef #[]

private unsafe def sameValueUnsafe (a b : Expr) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

/-- True when `a` and `b` are one object: the value of one definition, elaborated once. A definition
that is elaborated again has another one, also when its text is the same. -/
@[implemented_by sameValueUnsafe]
private opaque sameValue (a b : Expr) : Bool

/-- The most states that are kept. -/
def maxKnown : Nat := 512

/-- The state of the feature `decl` in `env`. -/
partial def stateOf (env : Environment) (opts : Options) (decl : Name) : BaseIO Built := do
  if let some (_, _, b) := (← known.get).find? fun (e, d, _) => d == decl && sameEnv e env then
    return b
  let b ← find
  known.modify fun a =>
    (if a.size ≥ maxKnown then a.extract (maxKnown / 2) a.size else a).push (env, decl, b)
  return b
where
  /-- Keeps the boundary `b` of the solid `c` with the value `value`. -/
  keep (c : Name) (value : Expr) (b : Brep) : BaseIO Unit :=
    boundaries.modify fun a =>
      (if a.size ≥ maxKnown then a.extract (maxKnown / 2) a.size else a).push (value, c, b)
  /-- The boundary of the solid `c` of `env`, when it has one. It is built when it is not kept. -/
  boundaryIn (c : Name) : BaseIO (Option Brep) := do
    let some value := (env.find? c).bind (·.value? (allowOpaque := true)) | return none
    if let some (_, _, b) := (← boundaries.get).find? fun (v, d, _) =>
        d == c && sameValue v value then return some b
    let .ok o ← View.openedAs env opts c | return none
    if o.record.refused?.isSome then return none
    let .ok (.ok (_, b)) := evalWith o.env opts o.record.decl o.record.result (markOf o.clear)
      | return none
    keep c value b
    return some b
  /-- What the boundary `b` of a definition with the value `value` says about the features of the
  file that it uses. Only a definition that joins, cuts or takes what is common is compared. -/
  effect (b : Brep) (value : Expr) : BaseIO Effect := do
    let used := value.getUsedConstants
    unless [``Union.union, ``SDiff.sdiff, ``Inter.inter].any used.contains do return .untold
    if b.edges.isEmpty && b.whole.isEmpty then return .nothing
    let mut same := #[]
    for c in used do
      if c == decl || !Source.ofFile env c then continue
      let some ty := (env.find? c).map (·.type) | continue
      let .ok (some .solid) ← inEnv env opts (featureKind? ty) | continue
      if (← boundaryIn c).any (sameBoundary b) then same := same.push c
    return if same.isEmpty then .untold else .sameAs same
  /-- The state, computed. -/
  find : BaseIO Built := do
    let some info := env.find? decl | return .broken
    if hasError info then
      return .broken
    match ← View.openedAs env opts decl with
    | .error why => return .notEvaluated why
    | .ok o =>
      if let some why := o.record.refused? then return .notEvaluated why
      let r := o.record
      -- (the picture of a part of several bodies has evaluated it, with the boundaries)
      let kept? ← if r.bodies then SeveralView.evaluated? o.env opts r else pure none
      let part := kept?.getD (evalBodies o.env opts r.decl r.result id)
      let found : Except String
          (Except (String × String)
            (ShapeMark × Array String × Option Brep × Effect)) :=
        if r.bodies then part.map fun b =>
          (bodiesMarkOf o.clear b).map fun (m, names) => (m, names, none, bodyEffect b)
        else if r.built then
          evalBuilt o.env opts r.decl r.result fun b => do
            if let some why := b.no then throw (why.why, why.operation.getD "")
            discard <| (View.builtBytesOf b 8).mapError (·, "")
            return (.approximate, #[], none, .untold)
        else if r.loft then
          evalLoft o.env opts r.decl r.result fun t =>
            t.mapError (fun e => (e.why, e.operation.getD ""))
              |>.map fun _ => (.approximate, #[], none, .untold)
        else evalWith o.env opts r.decl r.result fun s =>
          (markOf o.clear s).map fun (m, b) => (m, #[], some b, .untold)
      match found with
      | .error why => return .notEvaluated why
      | .ok (.ok (mark, bodies, boundary?, found)) =>
        let (some b, some value) := (boundary?, info.value? (allowOpaque := true))
          | return .built mark bodies found
        keep decl value b
        return .built mark bodies (← effect b value)
      | .ok (.error (why, operation)) =>
        -- the first feature that this one uses and that is refused in the same words
        let used := match info.value? (allowOpaque := true) with
          | some v => v.getUsedConstants.filter fun c => c != decl && Source.ofFile env c
          | none => #[]
        for c in used do
          let some ty := (env.find? c).map (·.type) | continue
          let .ok (some k) ← inEnv env opts (featureKind? ty) | continue
          unless k == .solid || k == .bodies || k == .loft do continue
          if let .refused w _ first? ← stateOf env opts c then
            if w == why then return .refused why operation (some (first?.getD c))
        return .refused why operation none

/-- The state of the feature `decl` of the file that `env` elaborates, as the JSON text of a
`Built`. It is evaluated only when `#cad` would evaluate it. -/
def state (env : Environment) (opts : Options) (decl : Name) : BaseIO (Except String String) := do
  return .ok (toJson (← stateOf env opts decl)).compress

end CadView.Cad.Feature
