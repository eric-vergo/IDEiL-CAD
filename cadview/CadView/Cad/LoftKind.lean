/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Source

/-!
# The kinds of a loft: the code actions, and the choices of the CAD view

Every kind of loft is one call, `LeanKernel.Loft.through`, with four arguments that have names and
defaults: `skin`, `matching`, `below` and `above`. With the cursor on such a call, the code actions
(Quick Fix) offer each choice. Each rewrites one argument of the call and nothing else; the default
takes the argument away. The choice that is in force is unavailable, with that reason, also when it
is a default. What does not fit the outlines is refused by leancad, and `#cad` shows its reason.

The CAD view offers the same choices for the solid it shows (`view`). It finds the call from the
solid: in the term of its `#cad` command, or in the nearest definition of the file that the term
uses. There each choice is also tried on the outlines, and what leancad refuses is unavailable, with
leancad's reason. The trials decide nothing but that: `#cad` judges the text that a choice writes.

## Main definitions

* `CadView.Cad.LoftKind.choices`: the table of the choices.
* `CadView.Cad.LoftKind.rewrite`: the new text of the arguments.
* `CadView.Cad.LoftKind.provider`: the code action provider.
* `CadView.Cad.LoftKind.view`: the entry point of the CAD worker.

## Tags

CAD, loft, code action
-/

namespace CadView.Cad.LoftKind

open Lean Elab Server Lsp RequestM LeanKernel

/-- The start of the title of each of these code actions. The command "CAD: Change the Loft's
Kind…" of IDEiL finds them by it. -/
def titlePrefix : String := "Loft "

/-- The parameters of `LeanKernel.Loft.through` in their order. -/
def params : Array Name := #[`l, `skin, `matching, `below, `above]

/-- One choice for the parameter `param`, with its title in the menu and its text. -/
structure Choice where
  /-- The name by which the CAD view knows the choice: `skin.straight`, `below.square`. -/
  id : String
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
  /-- The arguments with the choice made. -/
  on : Measure.LoftRecipe → Measure.LoftRecipe := fun r => r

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
  let one (key text words : String) (e : Loft.End) : Choice :=
    { id := s!"{param}.{key}", param, title := s!"{title}: {words}", text
      default := key == "free", why? := if key == "free" then none else why?
      on := fun r => if param == `below then { r with below := e } else { r with above := e } }
  #[one "free" ".free" "free" .free,
    one "square" ".square" "square to the outline" .square,
    one "squareHeld" ".square (hold := 5)" "square to the outline, held for 5" (.square 5),
    one "leaning" ".leaning 15" "leaning by 15 degrees" (.leaning 15),
    one "leaningHeld" ".leaning 15 (hold := 5)" "leaning by 15 degrees, held for 5"
      (.leaning 15 5)]

/-- The table of the choices. `corners` has the number of corners of each outline, when it is
known, and `straight` says that the skin is straight now. -/
def choices (corners? : Option (Array Nat)) (straight : Bool) : Array Choice :=
  let unknown := "the outlines are not written out here, so the corners are yours to number"
  let skin (key words : String) (k : Loft.Skin) (default : Bool) : Choice :=
    { id := s!"skin.{key}", param := `skin, title := s!"skin: {words}", text := s!".{key}", default
      on := ({ · with skin := k }) }
  let matching (key words : String) (m : Loft.Matching) (default := false) : Choice :=
    { id := s!"matching.{key}", param := `matching, title := s!"matching: {words}"
      text := s!".{key}", default, on := ({ · with matching := m }) }
  let starting := matching "starting" "from the corners you number" (.starting [])
  let byHand := matching "byHand" "by hand" (.byHand [])
  let numbered := match corners? with
    | none => #[{ starting with why? := some unknown }, { byHand with why? := some unknown }]
    | some cs =>
      let list (l : List String) := "[" ++ ", ".intercalate l ++ "]"
      let n := cs[0]?.getD 0
      let places := List.range n
      #[{ starting with
          text := s!".starting {list (cs.toList.map fun _ => "0")}"
          on := ({ · with matching := .starting (cs.toList.map fun _ => 0) }) },
        if cs.all (· == n) && 0 < n && n ≤ 24 then
          { byHand with
            text := s!".byHand {list (cs.toList.map fun _ => list (places.map toString))}"
            on := ({ · with matching := .byHand (cs.toList.map fun _ =>
              places.map fun (k : Nat) => (k : Rat)) }) }
        else { byHand with why? := some "the outlines have different numbers of corners, or many, \
                                         so the places are yours to write" }]
  #[skin "smooth" "smooth" .smooth true, skin "straight" "straight" .straight false,
    matching "leastTwist" "least twist" .leastTwist true,
    matching "byDirection" "by direction" .byDirection,
    matching "inOrder" "in order" .inOrder] ++ numbered ++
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
      let legs ← Meta.mkAppM ``Loft.Outline.legs #[s]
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
    | ``Loft.End.square | ``Loft.End.leaning =>
      -- (compared by definition with the values that the menu writes)
      let rat (k : Nat) := Meta.mkNumeral (mkConst ``Rat) k
      let holdIs (k : Nat) := do Meta.isDefEq e.appArg! (← rat k)
      let hold ← if ← holdIs 0 then pure (some "") else
        if ← holdIs 5 then pure (some " (hold := 5)") else pure none
      let some hold := hold | return none
      if n == ``Loft.End.square then return some s!".square{hold}"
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
    guard (ti.expr.getAppFn.isConstOf ``Loft.through && ti.expr.getAppNumArgs == 5)
    let r ← ti.stx.getRange? (canonicalOnly := true)
    guard (r.start ≤ range.stop && range.start ≤ r.stop)
    let (range, args) ← argsOf src ti.stx
    return { range, args, ctx, info := ti : Call }
  let size (c : Call) := c.range.stop.byteIdx - c.range.start.byteIdx
  found.foldl (init := none) fun best c =>
    match best with
    | some b => if size c < size b then some c else best
    | none => some c

/-- A choice at a call. -/
structure Offer where
  /-- `Choice.id`. -/
  id : String
  /-- The title, with `titlePrefix`. -/
  title : String
  /-- True for the choice that is in force. -/
  now : Bool := false
  /-- The new text of the arguments, or the reason why the choice cannot be made. -/
  new : Except String String

/-- The choices at the call `c`. `refusal?` says why leancad refuses a choice, where that is
known. -/
def offers (c : Call) (refusal? : Choice → Option String := fun _ => none) :
    MetaM (Array Offer) := do
  let e ← instantiateMVars c.info.expr
  let some l := e.getAppArgs[0]? | return #[]
  let mut now : Array (Name × Option String) := #[]
  let mut matching := Name.anonymous
  for (p, a) in params.zip e.getAppArgs do
    unless p == `l do now := now.push (p, ← valueText a)
    if p == `matching then
      matching := (← try Meta.whnf a catch _ => pure a).getAppFn.constName?.getD .anonymous
  let nowOf (p : Name) := (now.find? (·.1 == p)).bind (·.2)
  let straight := nowOf `skin == some ".straight"
  let numbered (x : Choice) : Bool :=
    x.id == "matching.starting" && matching == ``Loft.Matching.starting ||
      x.id == "matching.byHand" && matching == ``Loft.Matching.byHand
  let mut out := #[]
  for x in choices (← cornersOf l) straight do
    let offer : Offer := { id := x.id, title := titlePrefix ++ x.title, new := .error "" }
    if numbered x then
      out := out.push { offer with
        now := true, new := .error "it is the choice now, and its numbers are yours to change in \
          the text" }
    else if nowOf x.param == some x.text then
      out := out.push { offer with now := true, new := .error "it is the choice now" }
    else if let some why := x.why? then
      out := out.push { offer with new := .error why }
    else
      let new := rewrite c.args x.param (if x.default then none else some x.text)
        (defaultOf x.param)
      let made (x : Choice) (args : Array Arg) : Except String String :=
        match refusal? x with
        | some why => .error why
        | none => .ok (textOf args)
      let ends := [`below, `above].filter fun p => nowOf p != some ".free"
      if x.id == "skin.straight" && !ends.isEmpty then
        let bare := ends.foldl (fun a p => rewrite a p none (defaultOf p)) new
        out := out.push { offer with new := .error "only a smooth skin can take the direction at \
          an end that is given here" }
        let both := { x with on := fun r => { x.on r with below := .free, above := .free } }
        out := out.push { offer with
          id := "skin.straightFree", title := offer.title ++ ", and both ends free"
          new := made both bare }
      else out := out.push { offer with new := made x new }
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
  return offers.map fun o =>
    let action : CodeAction := { title := o.title, kind? := "refactor.rewrite" }
    match o.new with
    | .error reason => { eager := { action with disabled? := some { reason } } }
    | .ok newText => { eager := { action with
        edit? := some <| .ofTextEdit doc.versionedIdentifier
          { range := text.utf8RangeToLspRange c.range, newText } } }

/-! ### The choices of the CAD view -/

/-- The calls of `LeanKernel.Loft.through` in `trees`, one for each place. -/
def callsIn (src : String) (trees : Array InfoTree) : Array Call := Id.run do
  let mut out : Array Call := #[]
  for t in trees do
    let found := t.deepestNodes fun ctx i _ => do
      let .ofTermInfo ti := i | none
      guard (ti.expr.getAppFn.isConstOf ``Loft.through && ti.expr.getAppNumArgs == 5)
      let (range, args) ← argsOf src ti.stx
      return { range, args, ctx, info := ti : Call }
    for c in found do
      unless out.any (·.range == c.range) do out := out.push c
  return out

/-- The call that made the loft of `r`: the one in the term of the command, else the one in the
nearest definitions of this file that the term uses. -/
def callOf (env : Environment) (r : Record) (calls : Array Call) : Except String Call := do
  let one (cs : Array Call) : Except String Call :=
    match cs with
    | #[c] => .ok c
    | _ => .error "this solid has more than one loft: change the one you mean in the text"
  let own := calls.filter fun c => r.start ≤ c.range.start.byteIdx && c.range.stop.byteIdx ≤ r.stop
  unless own.isEmpty do return ← one own
  let usedBy (ns : Array Name) : Array Name := ns.flatMap fun n =>
    (((env.find? n).bind (·.value? (allowOpaque := true))).elim #[] (·.getUsedConstants)).filter
      fun c => (env.getModuleIdxFor? c).isNone
  let mut seen : NameSet := {}
  let mut level := usedBy #[r.decl]
  while !level.isEmpty do
    let here := calls.filter fun c => c.ctx.parentDecl?.any level.contains
    unless here.isEmpty do return ← one here
    for n in level do seen := seen.insert n
    level := (usedBy level).foldl (init := #[]) fun a n =>
      if seen.contains n || a.contains n then a else a.push n
  throw "this loft is not written in this file"

/-- How long the choices are tried, in milliseconds; the rest are offered untried. -/
def trialMs : Nat := 800

/-- Why leancad refuses each of `xs` for the outlines and the other choices of the call `e`: its
arguments, evaluated when no variable is in them, else those that the loft of `r` has by
definition. A choice that is not in the result is not refused, or was not tried. -/
def refusals (r : Record) (e : Expr) (xs : Array Choice) : MetaM (Std.HashMap String String) := do
  let whole := mkConst r.decl
  let call? ← if !e.hasFVar && !e.hasMVar then pure (some e) else
    if r.built then pure none else Meta.whnfUntil whole ``Loft.through
  let some call := call? | return {}
  unless call.getAppNumArgs == 5 && !call.hasFVar && !call.hasMVar do return {}
  let recipe ← withoutModifyingEnv do
    let n ← temporaryName (← getEnv) `_cadLoftKind
    addSolidDecl n (mkConst ``Measure.LoftRecipe)
      (mkAppN (mkConst ``Measure.LoftRecipe.mk) call.getAppArgs)
    ofExcept (evalRecipe (← getEnv) (← getOptions) n)
  let start ← IO.monoMsNow
  let mut out := {}
  for x in xs do
    if (← IO.monoMsNow) - start > trialMs then break
    if let .error why := (x.on recipe).loft then out := out.insert x.id why.why
  return out

/-- The choices for the loft of the solid `decl`: the place of the call that made it, the start and
the end of the call's arguments, their text now, and each choice: its name (`Choice.id`), its title,
whether it is in force, why it cannot be made, and the new text of the arguments. A place is a line
and a column, both from 0. `trees` are the information trees of the commands of the file. The type
is written out because the engine compares it as it stands here. -/
def view (env : Environment) (opts : Options) (trees : Array (Option InfoTree)) (decl : Name) :
    BaseIO (Except String ((Nat × Nat) × (Nat × Nat) × (Nat × Nat) × String ×
      Array (String × String × Bool × Option String × String))) := do
  match ← View.shapeOf env opts decl with
  | .error e => return .error e
  | .ok (env, r) =>
    if !r.loft then return .error "this solid is not a loft"
    let trees := trees.filterMap id
    let some map := Source.fileMapIn? trees
      | return .error "the text of the file is not known"
    match callOf env r (callsIn map.source trees) with
    | .error e => return .error e
    | .ok c =>
      let act : IO (Array Offer) := c.info.runMetaM c.ctx do
        let e ← instantiateMVars c.info.expr
        let corners? ← (e.getAppArgs[0]?).elim (pure none) cornersOf
        -- (the choices as for a smooth skin: what a straight one refuses, leancad says itself)
        let tried := withEnv env <| withOptions (fun _ => opts) <|
          refusals r e (choices corners? false)
        let refused ← try tried catch _ => pure {}
        offers c fun x => refused[x.id]?
      match ← act.toBaseIO with
      | .error e => return .error (toString e)
      | .ok os =>
        let place (p : String.Pos.Raw) : Nat × Nat :=
          let q := map.toPosition p; (q.line - 1, q.column)
        let start := (c.info.stx.getPos? (canonicalOnly := true)).getD c.range.start
        return .ok (place start, place c.range.start, place c.range.stop, textOf c.args,
          os.map fun o =>
          match o.new with
          | .ok text => (o.id, o.title, o.now, none, text)
          | .error why => (o.id, o.title, o.now, some why, ""))

end CadView.Cad.LoftKind
