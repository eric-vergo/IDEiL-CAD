/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadFeature
import Ideil.Core.CodeWords
import Ideil.Lang.LeanDecl
import Ideil.Lang.Lex
import Ideil.UI.CadLinks

/-!
# The rows of a part, and how a row, the picture and the text find each other

A CAD document is shown as rows: one for each feature, and one for each other piece of the file.
`rows` gives every line of the text to exactly one row, so that nothing of the file is hidden. The
rows are made from the commands that the CAD worker read (`Ideil.Core.Cad.Features`) when they are
of this very text. While they are not, because the text was edited, does not elaborate, or has no
worker, the rows come from the commands that the text itself shows (`scan`); a feature is then
known by its name only.

Blank lines belong to the row above them, and a comment directly above a command to that command. A
comment that stands alone is a row of its own.

A feature is linked to the faces that its text made (`Links.ofSpan`), and a face to the feature
whose text made it (`featureOfFace?`), by the links of the scene shown (`Ideil.UI.Cad.Links`).

## Main definitions

* `Ideil.UI.Cad.Row`, `Ideil.UI.Cad.rows`, `Ideil.UI.Cad.rowAt?`.
* `Ideil.UI.Cad.scan`: the commands that a text shows.
* `Ideil.UI.Cad.Links.ofSpan`, `Ideil.UI.Cad.featureOfFace?`, `Ideil.UI.Cad.featureAt?`.

## References

* `docs/design/cad-features.md`: how the features are read and shown.
-/

namespace Ideil.UI.Cad

open Ideil.Core.Cad (Built Command CommandKind Feature Features Span)

/-! ### The commands that a text shows -/

/-- The words that start a command which only sets something for those after it. -/
def settingWords : Array String :=
  #["open", "namespace", "section", "end", "variable", "universe", "set_option", "attribute",
    "export", "omit", "include"]

/-- What starts at the first column of a line. -/
private inductive Start where
  /-- Nothing: the line goes on with what is above it. -/
  | goesOn
  /-- A blank line. -/
  | blank
  /-- A comment. -/
  | comment
  /-- A docstring or an attribute, which belongs to the command after it. -/
  | before
  /-- A command. -/
  | command (kind : CommandKind) (name : String)
  deriving BEq

/-- What starts on the line `l`, whose first character is code. -/
private def startOf (l : String) : Start :=
  if l.trimAscii.isEmpty then .blank else
  if l.startsWith " " || l.startsWith "\t" then .goesOn else
  if l.startsWith "/-!" then .command .note "" else
  if l.startsWith "/--" then .before else
  if l.startsWith "--" || l.startsWith "/-" then .comment else
  let word := (l.trimAscii.toString.splitOn " ").headD ""
  match Ideil.Lang.LeanDecl.head? l with
  | some (kw, name?) =>
    let kind := match kw with
      | "theorem" | "lemma" | "example" => .statement
      | "axiom" => .code
      | _ => .definition
    .command kind (name?.getD kw)
  | none =>
    if l.startsWith "@[" then .before else
    if ["#cad", "#sketch"].any fun w => (Ideil.Core.codeWords l).contains w then
      .command .shown (if (Ideil.Core.codeWords l).contains "#cad" then "#cad" else "#sketch") else
    if word == "import" || word == "module" || l.startsWith "public import" ||
        l.startsWith "meta import" then .command .header "import" else
    if settingWords.contains word || Ideil.Lang.LeanDecl.modifiers.contains word then
      .command .setting word else
    if word.startsWith "#" || word == "mutual" || word == "macro" || word == "syntax" ||
        word == "notation" || word == "elab" || word == "run_cmd" || word == "initialize" ||
        word == "cad_proves" || word == "deriving" || word == "macro_rules" then
      .command .code word else .goesOn

/-- The length of the line `l` without the blanks at its end. -/
private def width (l : String) : Nat := l.trimAsciiEnd.toString.length

/-- The commands that the text of `lines` shows, by the words at the starts of its lines. It reads
no syntax beyond comments and strings, so it has an answer for a text that Lean does not read. -/
def scan (lines : Array String) : Array Command := Id.run do
  let mut out : Array Command := #[]
  let mut st := Ideil.Lang.Lex.State.normal
  -- the first line of comments, docstrings and attributes that wait for their command, and whether
  -- they are comments only
  let mut waiting : Option (Nat × Bool) := none
  let mut open_ := false
  let note (a b : Nat) : Command :=
    { span := ⟨⟨a, 0⟩, ⟨b, width (lines.getD b "")⟩⟩, kind := .note }
  for h : i in [0:lines.size] do
    let l := lines[i]
    let start := if st == .normal then startOf l else
      if l.trimAscii.isEmpty then .blank else .goesOn
    st := (Ideil.Lang.Lex.scanLine st l).2
    let extend (out : Array Command) : Array Command :=
      out.modify (out.size - 1) fun c =>
        { c with span := { c.span with stop := ⟨i, width l⟩ } }
    match start with
    | .blank =>
      -- a comment with a blank line under it stands alone
      if let some (a, true) := waiting then
        if st == .normal then
          out := out.push (note a (i - 1))
          waiting := none
          open_ := false
    | .goesOn =>
      if waiting.isSome then pure ()
      else if open_ then out := extend out
      else
        out := out.push { span := ⟨⟨i, 0⟩, ⟨i, width l⟩⟩, kind := .code
                          name := (l.trimAscii.toString.splitOn " ").headD "" }
        open_ := true
    | .comment => waiting := waiting <|> some (i, true)
    | .before => waiting := some ((waiting.map (·.1)).getD i, false)
    | .command kind name =>
      if kind == .header && out.back?.any (·.kind == .header) && waiting.isNone then
        out := extend out
      else
        let a := (waiting.map (·.1)).getD i
        out := out.push { span := ⟨⟨a, 0⟩, ⟨i, width l⟩⟩, kind, name }
      waiting := none
      open_ := true
  if let some (a, _) := waiting then out := out.push (note a (lines.size - 1))
  return out

/-! ### The rows -/

/-- A row: some lines of the text, and what they are. -/
structure Row where
  /-- The first line. -/
  first : Nat
  /-- The line after the last. -/
  stop : Nat
  /-- What the lines are. -/
  kind : CommandKind
  /-- The name that they declare, or the word that they start with. -/
  name : String := ""
  /-- The features that they are about, by their places in `Features.features`; for a row of the
  kind `feature` the ones that they define. Empty when the row is made from the text alone. -/
  features : Array Nat := #[]
  deriving Repr, BEq, Inhabited

/-- True when `f` can be the features of a text with `lines`: every command lies in it. The caller
has compared the versions. -/
private def fits (lines : Array String) (f : Features) : Bool :=
  f.commands.all fun c => c.span.stop.line < lines.size

/-- The rows of the text `lines`: in the order of the text, each line in exactly one. `f?` are the
features of this very text, when the worker gave them. -/
def rows (lines : Array String) (f? : Option Features) : Array Row := Id.run do
  if lines.isEmpty then return #[]
  let shown := scan lines
  let known := ((f?.filter (fits lines)).map (·.commands)).getD #[]
  -- the commands of the worker, and those of the text on lines that none of them holds
  let covered := known.foldl (init := Array.replicate lines.size false) fun a c =>
    (List.range' c.span.start.line (c.span.stop.line + 1 - c.span.start.line)).foldl
      (·.setIfInBounds · true) a
  let mut rest : Array Command := #[]
  for c in shown do
    let mut from? : Option Nat := none
    for l in [c.span.start.line : c.span.stop.line + 2] do
      let free := l ≤ c.span.stop.line && !covered.getD l true
      match from?, free with
      | none, true => from? := some l
      | some a, false =>
        -- the rest of a piece that the worker has in part, comments mostly
        let whole := a == c.span.start.line && l == c.span.stop.line + 1
        rest := rest.push { span := ⟨⟨a, 0⟩, ⟨l - 1, 0⟩⟩, name := if whole then c.name else ""
                            kind := if whole then c.kind else .note }
        from? := none
      | _, _ => pure ()
  let all := (known ++ rest).qsort fun a b => compare a.span.start b.span.start == .lt
  let mut out : Array Row := #[]
  for c in all do
    let (a, b) := (c.span.start.line, c.span.stop.line + 1)
    match out.back? with
    | none => out := out.push { first := 0, stop := b, kind := c.kind, name := c.name
                                features := c.features }
    | some r =>
      -- two commands on one line are one row, with the features of both
      if a < r.stop then
        out := out.modify (out.size - 1) fun r =>
          let r := { r with stop := max r.stop b, features := r.features ++ c.features }
          if r.kind == .feature || c.kind != .feature then r
          else { r with kind := .feature, name := c.name }
      -- a comment directly above a command belongs to it
      else if r.kind == .note && r.stop == a && r.name.isEmpty && c.kind != .note &&
          !(lines.getD r.first "").startsWith "/-!" && c.kind != .header then
        out := out.set! (out.size - 1)
          { r with stop := b, kind := c.kind, name := c.name, features := c.features }
      else
        -- blank lines belong to the row above
        out := (out.modify (out.size - 1) ({ · with stop := a })).push
          { first := a, stop := b, kind := c.kind, name := c.name, features := c.features }
  match out.back? with
  | none => return #[{ first := 0, stop := lines.size, kind := .code }]
  | some _ => return out.modify (out.size - 1) ({ · with stop := lines.size })

/-- The row that holds the line `l`. -/
def rowAt? (rs : Array Row) (l : Nat) : Option Nat := rs.findIdx? fun r => r.first ≤ l && l < r.stop

/-! ### What a view knows of the features -/

/-- The state of one feature, with the version of the text that it was asked for. -/
structure KnownState where
  /-- The version. -/
  version : Nat
  /-- The feature. -/
  decl : Lean.Name
  /-- The answer. -/
  built : Built
  deriving Repr, BEq, Inhabited

/-- The features of a CAD view's document, as the view keeps them. -/
structure Parts where
  /-- The last list; its version says of which text. -/
  list? : Option Features := none
  /-- The last state of each feature asked for. -/
  states : Array KnownState := #[]
  /-- The features whose states are to be asked for: those whose rows are on the screen. -/
  wanted : Array Lean.Name := #[]
  /-- The feature up to which the part is shown, in the place of the solid of a `#cad` command. -/
  upTo? : Option Lean.Name := none
  deriving Repr, Inhabited

namespace Parts

/-- The features of the text at `version`. -/
def of? (p : Parts) (version : Nat) : Option Features := p.list?.filter (·.version == version)

/-- The feature `decl` in the last list. -/
def find? (p : Parts) (decl : Lean.Name) : Option Feature :=
  p.list?.bind (·.features.find? (·.decl == decl))

/-- What is known of the feature `decl` for the text at `version`. An answer about another text is
`outOfDate`, whatever it said; a definition with an error is known from the list alone. -/
def stateOf (p : Parts) (version : Nat) (decl : Lean.Name) : Built :=
  if (((p.of? version).bind (·.features.find? (·.decl == decl))).map (·.broken)).getD false then
    .broken
  else match p.states.find? (·.decl == decl) with
    | none => .notChecked
    | some k => if k.version == version then k.built else .outOfDate

/-- The feature whose state is to be asked for next at `version`: that of the feature shown first,
then the wanted ones in their order. A feature without a shape of its own has no state. -/
def nextState? (p : Parts) (version : Nat) : Option Lean.Name := do
  let f ← p.of? version
  (p.upTo?.toArray ++ p.wanted).find? fun d =>
    f.features.any (fun x => x.decl == d && x.shows && !x.broken) &&
      !p.states.any fun k => k.decl == d && k.version == version

/-- `p` with the state `built` of `decl` at `version`. -/
def withState (p : Parts) (version : Nat) (decl : Lean.Name) (built : Built) : Parts :=
  { p with states := (p.states.filter (·.decl != decl)).push { version, decl, built } }

/-- `p` with the list `f`. The states of features that are gone are dropped, and so is the end of
the part shown when its feature is gone. -/
def withList (p : Parts) (f : Features) : Parts :=
  let has (d : Lean.Name) : Bool := f.features.any (·.decl == d)
  { p with list? := some f, states := p.states.filter fun k => has k.decl
           upTo? := p.upTo?.filter has }

end Parts

/-! ### A feature, its text and its faces -/

/-- The feature whose command holds the line `l`. -/
def featureAt? (f : Features) (l : Nat) : Option Nat :=
  f.features.findIdx? fun x => x.span.start.line ≤ l && l ≤ x.span.stop.line

/-- True when the piece `i` of `l` lies in `s`. -/
private def Links.inSpan (l : Links) (s : Span) (i : Nat) : Bool :=
  match l.parts[i]? with
  | some { module? := none, range? := some (a, b), .. } =>
    s.holds ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩⟩
  | _ => false

/-- The faces of `s` that the text in `span` made. When it made none itself, as a call of a function
of the file does not, the faces that went through it. -/
def Links.ofSpan (l : Links) (s : Shape) (span : Span) : Array Part :=
  let faces := Array.range s.faces.size
  let made := faces.filter fun f => (l.makers f).any (l.inSpan span)
  let some_ := if made.isEmpty then faces.filter fun f => (l.faces.getD f #[]).any (l.inSpan span)
    else made
  some_.map .face

/-- The feature whose text made the face `face`: of its makers, the first that lies in one. -/
def featureOfFace? (f : Features) (l : Links) (face : Nat) : Option Nat :=
  (l.makers face).findSome? fun i => f.features.findIdx? fun x => l.inSpan x.span i

end Ideil.UI.Cad
