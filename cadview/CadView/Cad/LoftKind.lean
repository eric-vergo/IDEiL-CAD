/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import LeanKernel

/-!
# The kinds of a loft, as code actions

Every kind of loft is one call, `LeanKernel.Loft.through`, with four arguments that have names and
defaults: `skin`, `matching`, `below` and `above`. With the cursor on such a call, the code actions
(Quick Fix) offer each choice. Each rewrites one argument of the call and nothing else; the default
takes the argument away. The choice that is in force is unavailable, with that reason, also when it
is a default. What does not fit the outlines is refused by leancad, and `#cad` shows its reason.

## Main definitions

* `CadView.Cad.LoftKind.choices`: the table of the choices.
* `CadView.Cad.LoftKind.rewrite`: the new text of the arguments.
* `CadView.Cad.LoftKind.provider`: the code action provider.

## Tags

CAD, loft, code action
-/

namespace CadView.Cad.LoftKind

open Lean Elab Server Lsp RequestM

/-- The start of the title of each of these code actions. The command "CAD: Change the Loft's
Kind…" of IDEiL finds them by it. -/
def titlePrefix : String := "Loft "

/-- The parameters of `LeanKernel.Loft.through` in their order. -/
def params : Array Name := #[`l, `skin, `matching, `below, `above]

/-- One choice for the parameter `param`, with its title in the menu and its text. -/
structure Choice where
  /-- The parameter's name. -/
  param : Name
  /-- What the menu shows after `titlePrefix`. -/
  title : String
  /-- The text of the value. -/
  text : String
  /-- True for the value that the call has without the argument. -/
  default : Bool := false
  /-- Why the choice cannot be made, when that is known. -/
  why? : Option String := none

/-- One argument of the call as it is written: the text before it (from the end of what comes
before), its own text, the parameter that it is for, and whether it is written with the name. -/
structure Arg where
  /-- The space, or comments, before the argument. -/
  gap : String
  /-- The argument. -/
  text : String
  /-- The parameter. -/
  param : Name
  /-- True for `(name := value)`. -/
  named : Bool

/-- The arguments `args` with `text` for the parameter `param`; `none` stands for the default. An
argument that was given by its place stays in its place, with the text `dflt` for the default. -/
def rewrite (args : Array Arg) (param : Name) (text? : Option String) (dflt : String) :
    Array Arg :=
  match args.findIdx? (·.param == param), text? with
  | some i, some t => args.modify i fun a =>
      { a with text := if a.named then s!"({param} := {t})" else
        if t.contains ' ' then s!"({t})" else t }
  | some i, none =>
    if (args[i]?.map (·.named)).getD true then args.eraseIdxIfInBounds i
    else args.modify i ({ · with text := dflt })
  | none, some t => args.push ⟨" ", s!"({param} := {t})", param, true⟩
  | none, none => args

/-- The text of the arguments. -/
def textOf (args : Array Arg) : String :=
  args.foldl (fun s a => s ++ a.gap ++ a.text) ""

/-- The choices for the directions at an end. -/
def endChoices (param : Name) (title : String) (straight : Bool) : Array Choice :=
  let why? := if straight then some "only a smooth skin can take a direction at an end" else none
  #[(".free", "free"), (".square", "square to the outline"),
    (".square (hold := 5)", "square to the outline, held for 5"),
    (".leaning 15", "leaning by 15 degrees"),
    (".leaning 15 (hold := 5)", "leaning by 15 degrees, held for 5")].map fun (text, t) =>
      { param, title := s!"{title}: {t}", text, default := text == ".free"
        why? := if text == ".free" then none else why? }

/-- The table of the choices. `corners` has the number of corners of each outline, when it is
known, and `straight` says that the skin is straight now. -/
def choices (corners? : Option (Array Nat)) (straight : Bool) : Array Choice :=
  let unknown := "the outlines are not written out here, so the corners are yours to number"
  let starting : Choice := { param := `matching, title := "matching: from the corners you number"
                             text := "", why? := some unknown }
  let byHand : Choice := { param := `matching, title := "matching: by hand", text := ""
                           why? := some unknown }
  let numbered := match corners? with
    | none => #[starting, byHand]
    | some cs =>
      let list (l : List String) := "[" ++ ", ".intercalate l ++ "]"
      let n := cs[0]?.getD 0
      let places := list ((List.range n).map toString)
      #[{ starting with text := s!".starting {list (cs.toList.map fun _ => "0")}", why? := none },
        if cs.all (· == n) && 0 < n && n ≤ 24 then
          { byHand with text := s!".byHand {list (cs.toList.map fun _ => places)}", why? := none }
        else { byHand with why? := some "the outlines have different numbers of corners, or many, \
                                         so the places are yours to write" }]
  #[{ param := `skin, title := "skin: smooth", text := ".smooth", default := true },
    { param := `skin, title := "skin: straight", text := ".straight" },
    { param := `matching, title := "matching: least twist", text := ".leastTwist"
      default := true },
    { param := `matching, title := "matching: by direction", text := ".byDirection" },
    { param := `matching, title := "matching: in order", text := ".inOrder" }] ++ numbered ++
  endChoices `below "lower end" straight ++ endChoices `above "upper end" straight

/-- The text of the default of `param`. -/
def defaultOf (param : Name) : String :=
  match param with
  | `skin => ".smooth"
  | `matching => ".leastTwist"
  | _ => ".free"

/-- The length of the list `e`, by unfolding, and `f` of its members. -/
partial def members {α : Type} (e : Expr) (f : Expr → MetaM (Option α)) (most : Nat := 64) :
    MetaM (Option (Array α)) := go e #[]
where
  /-- The members of `e` after those in `acc`. -/
  go (e : Expr) (acc : Array α) : MetaM (Option (Array α)) := do
    let e ← Meta.whnf e
    if e.isAppOf ``List.nil then return some acc
    unless e.isAppOfArity ``List.cons 3 && acc.size < most do return none
    let some a ← f (e.getArg! 1) | return none
    go (e.getArg! 2) (acc.push a)

/-- The number of legs of each outline of the list `l`, when unfolding shows it. -/
def cornersOf (l : Expr) : MetaM (Option (Array Nat)) := do
  try
    members l fun s => do
      let legs ← Meta.mkAppM ``LeanKernel.Loft.Outline.legs #[s]
      return (← members legs fun _ => pure (some ())).map (·.size)
  catch _ => return none

/-- A short text of the value `e`, to compare it with a choice: the constructor's name with its
numbers, `none` when unfolding does not show it. The number of a hold comes last. -/
def valueText (e : Expr) : MetaM (Option String) := do
  try
    let e ← Meta.whnf e
    let .const n _ := e.getAppFn | return none
    let .str _ s := n | return none
    match n with
    | ``LeanKernel.Loft.End.square | ``LeanKernel.Loft.End.leaning =>
      -- (compared by definition with the values that the menu writes)
      let rat (k : Nat) := Meta.mkNumeral (mkConst ``Rat) k
      let holdIs (k : Nat) := do Meta.isDefEq e.appArg! (← rat k)
      let hold ← if ← holdIs 0 then pure (some "") else
        if ← holdIs 5 then pure (some " (hold := 5)") else pure none
      let some hold := hold | return none
      if n == ``LeanKernel.Loft.End.square then return some s!".square{hold}"
      unless e.getAppNumArgs == 2 do return none
      if ← Meta.isDefEq (e.getArg! 0) (← rat 15) then return some s!".leaning 15{hold}"
      return none
    | _ => if e.getAppNumArgs == 0 then return some s!".{s}" else return none
  catch _ => return none

/-- A call of `LeanKernel.Loft.through` in the text. -/
structure Call where
  /-- Where its arguments start (the end of the function's name) and end, in bytes. -/
  range : Lean.Syntax.Range
  /-- The arguments as they are written. -/
  args : Array Arg
  /-- The context of the elaborated term. -/
  ctx : ContextInfo
  /-- The term. -/
  info : TermInfo

/-- The arguments of the application `stx`, or `none` for another form of a call. -/
def argsOf (src : String) (stx : Syntax) : Option (Lean.Syntax.Range × Array Arg) := do
  guard (stx.getKind == ``Parser.Term.app)
  let text (a b : String.Pos.Raw) := String.Pos.Raw.extract src a b
  let start ← stx[0].getTailPos? (canonicalOnly := true)
  let mut last := start
  let mut free := params
  -- (an argument by its place is for the first parameter that no name takes)
  for a in stx[1].getArgs do
    if a.getKind == ``Parser.Term.namedArgument then free := free.erase a[1].getId.eraseMacroScopes
  let mut out := #[]
  for a in stx[1].getArgs do
    let r ← a.getRange? (canonicalOnly := true)
    let named := a.getKind == ``Parser.Term.namedArgument
    let param ← if named then some a[1].getId.eraseMacroScopes else free[0]?
    unless named do free := free.eraseIdxIfInBounds 0
    out := out.push ⟨text last r.start, text r.start r.stop, param, named⟩
    last := r.stop
  return (⟨start, last⟩, out)

/-- The smallest call of `LeanKernel.Loft.through` in `t` that shares a place with `range`. -/
def call? (src : String) (range : Lean.Syntax.Range) (t : InfoTree) : Option Call := do
  let found := t.deepestNodes fun ctx i _ => do
    let .ofTermInfo ti := i | none
    guard (ti.expr.getAppFn.isConstOf ``LeanKernel.Loft.through && ti.expr.getAppNumArgs == 5)
    let r ← ti.stx.getRange? (canonicalOnly := true)
    guard (r.start ≤ range.stop && range.start ≤ r.stop)
    let (range, args) ← argsOf src ti.stx
    return { range, args, ctx, info := ti : Call }
  let size (c : Call) := c.range.stop.byteIdx - c.range.start.byteIdx
  found.foldl (init := none) fun best c =>
    match best with
    | some b => if size c < size b then some c else best
    | none => some c

/-- The choices at the call `c`, each with the new text of the arguments or the reason why it
cannot be made. -/
def offers (c : Call) : MetaM (Array (String × Except String String)) := do
  let e ← instantiateMVars c.info.expr
  let some l := e.getAppArgs[0]? | return #[]
  let mut now : Array (Name × Option String) := #[]
  for (p, a) in params.zip e.getAppArgs do
    unless p == `l do now := now.push (p, ← valueText a)
  let nowOf (p : Name) := (now.find? (·.1 == p)).bind (·.2)
  let straight := nowOf `skin == some ".straight"
  let mut out := #[]
  for x in choices (← cornersOf l) straight do
    let title := titlePrefix ++ x.title
    if nowOf x.param == some x.text then
      out := out.push (title, .error "it is the choice now")
    else if let some why := x.why? then
      out := out.push (title, .error why)
    else
      let new := rewrite c.args x.param (if x.default then none else some x.text)
        (defaultOf x.param)
      let ends := [`below, `above].filter fun p => nowOf p != some ".free"
      if x.text == ".straight" && !ends.isEmpty then
        let bare := ends.foldl (fun a p => rewrite a p none (defaultOf p)) new
        out := out.push (title, .error "only a smooth skin can take the direction at an end that \
          is given here")
        out := out.push (title ++ ", and both ends free", .ok (textOf bare))
      else out := out.push (title, .ok (textOf new))
  return out

/-- The code actions at a call of `LeanKernel.Loft.through`: its kinds. -/
@[code_action_provider]
def provider : CodeActionProvider := fun ps snap => do
  let doc ← readDoc
  let text := doc.meta.text
  let range : Lean.Syntax.Range :=
    ⟨text.lspPosToUtf8Pos ps.range.start, text.lspPosToUtf8Pos ps.range.end⟩
  let some c := call? text.source range snap.infoTree | return #[]
  let offers ← try c.info.runMetaM c.ctx (offers c) catch _ => return #[]
  return offers.map fun (title, new) =>
    let action : CodeAction := { title, kind? := "refactor.rewrite" }
    match new with
    | .error reason => { eager := { action with disabled? := some { reason } } }
    | .ok newText => { eager := { action with
        edit? := some <| .ofTextEdit doc.versionedIdentifier
          { range := text.utf8RangeToLspRange c.range, newText } } }

end CadView.Cad.LoftKind
