/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Sketch

/-!
# Where the statements of a sketch are

A sketch written as a `sketch do` block has one statement for each entity, each constraint and each
place. `SketchView.readBlock` finds the statements in the syntax, and `SketchView.Block.match?`
pairs them with the parts of the evaluated sketch, so that a message, or an edit from a view, goes
to the right one. The pairing is checked: each statement must add the kind of part that stands at
its place in the sketch, and a name written as text must be the part's name. Statements that this
module does not know (a loop, a function of the user's) add an unknown number of parts, so only the
statements before the first and after the last of them are paired. When anything does not agree,
nothing is paired.

## Main definitions

* `SketchView.Block`: the statements of a block, and where new ones are written.
* `SketchView.readBlock`, `SketchView.blockOf`: the block of a syntax, and of a definition of the
  file.
* `SketchView.Block.match?`: the statement of each part of a sketch.
-/

namespace SketchView

open Lean

/-- A range of the text that Lean reads, as the offsets of its first byte and one past its last. -/
structure Span where
  /-- The offset of the first byte. -/
  start : Nat
  /-- The offset one past the last byte. -/
  stop : Nat
deriving Inhabited, Repr, BEq

/-- What a statement of a `sketch do` block adds to the sketch. -/
inductive Adds where
  /-- An entity, by the function of `Sketch.Build` that adds it. -/
  | entity (head : String)
  /-- A constraint, by the function of `Sketch.Build` that adds it. -/
  | constraint (head : String)
  /-- `count` constraints of one kind about one number (`Statement.parts`), each as the function
  `head` of `Sketch.Build` adds it. -/
  | constraints (head : String) (count : Nat)
  /-- A place. -/
  | place
  /-- That an entity is construction. -/
  | construction
  /-- An edge of a part with all that comes with it (`Statement.parts`), by the function of
  `Sketch.Build` that takes it. -/
  | reference (head : String)
  /-- A choice, or nothing. -/
  | nothing
  /-- A number of parts that the statement alone does not tell. -/
  | unknown
deriving Inhabited, Repr, BEq

/-- One statement of a `sketch do` block. -/
structure Statement where
  /-- What it adds. -/
  adds : Adds
  /-- Its range. -/
  range : Span
  /-- The variable that it binds. -/
  var : String := ""
  /-- The name that it gives its entity, when written as text. -/
  name? : Option String := none
  /-- The numbers in it that are written out: the dimension of a constraint, the two of a place. -/
  numbers : Array Span := #[]
  /-- True for a part of what a statement takes from the solid that the sketch lies on. -/
  taken : Bool := false
  /-- True for one of several constraints that a statement adds with one number. -/
  shares : Bool := false
deriving Inhabited, Repr, BEq

/-- The `sketch do` block of a sketch. -/
structure Block where
  /-- Its statements, in order. -/
  statements : Array Statement
  /-- The line before which a new entity is written, the line before which a new constraint is, and
  the column of their indentation, counted from zero; `none` when the statements do not each stand
  on lines of their own. -/
  insert? : Option (Nat × Nat × Nat) := none
  /-- The plane of the sketch where the block writes one. -/
  plane? : Option Span := none
deriving Inhabited, Repr, BEq

/-- The functions of `Sketch.Build` that add an entity. -/
def entityHeads : List String := ["point", "line", "segment", "circle", "arc"]

/-- The functions of `Sketch.Build` that add a constraint, each with the place of its dimension
among its arguments, if it has one. -/
def constraintHeads : List (String × Option Nat) :=
  [("fix", none), ("coincident", none), ("distance", some 2), ("distanceTo", some 2),
   ("radius", some 1), ("angle", some 2), ("parallel", none), ("perpendicular", none),
   ("horizontal", none), ("vertical", none), ("equalLength", none), ("equalRadius", none),
   ("onLine", none), ("onCircle", none), ("tangent", none), ("touches", none)]

/-- The functions of `Sketch.Build` that add a choice. -/
def choiceHeads : List String :=
  ["left", "right", "ahead", "behind", "east", "west", "north", "south"]

/-- What `edgeOf` and `circleOf` add, in order: the entities, each with the function that adds one
of its kind and the field of the value that it is, the constraints by their functions, and one mark
of construction. -/
def references : List (String × List (String × String) × List String) :=
  [("edgeOf", [("point", "start"), ("point", "stop"), ("segment", "line")], ["fix", "fix"]),
   ("circleOf", [("point", "centre"), ("circle", "round")], ["fix", "radius"])]

/-- `s` itself, or for a statement that adds several parts the statements that would add the same,
each with the range of `s`. For an edge of a part, a variable of `s` becomes the field of it that the
entity is. -/
def Statement.parts (s : Statement) : Array Statement :=
  match s.adds with
  | .constraints head n => .replicate n { s with adds := .constraint head, shares := true }
  | .reference head =>
    let (_, entities, constraints) := (references.find? (·.1 == head)).getD ("", [], [])
    let part : Statement := { adds := .construction, range := s.range, taken := true }
    (entities.map fun (h, field) => { part with
      adds := .entity h, var := if s.var.isEmpty then "" else s!"{s.var}.{field}"
      name? := s.name?.map fun n =>
        if field == "line" || field == "round" then n else s!"{n}.{field}" }).toArray ++
      (constraints.map fun h => { part with adds := .constraint h }).toArray ++ #[part]
  | _ => #[s]

/-- The range of a syntax. -/
def spanOf? (stx : Syntax) : Option Span :=
  stx.getRange?.map fun r => ⟨r.start.byteIdx, r.stop.byteIdx⟩

/-- The last part of a name, as text. -/
def lastOf (n : Name) : String :=
  match n.eraseMacroScopes with
  | .str _ s => s
  | _ => ""

/-- Whether a number is written out: it uses no name but `root`. (Parentheses hold an identifier
without a name.) -/
partial def isWritten : Syntax → Bool
  | .ident _ _ n _ => n.eraseMacroScopes.isAnonymous || lastOf n == "root"
  | .node _ _ args => args.all isWritten
  | .atom .. => true
  | .missing => false

/-- The function of an application and its arguments without the named ones. -/
def headOf (stx : Syntax) : String × Array Syntax :=
  if stx.isOfKind ``Parser.Term.app then
    (if stx[0].isIdent then lastOf stx[0].getId else "",
      stx[1].getArgs.filter (!·.isOfKind ``Parser.Term.namedArgument))
  else (if stx.isIdent then lastOf stx.getId else "", #[])

/-- What the term `stx` of a statement adds, the name it writes, and its numbers. -/
def readTerm (stx : Syntax) : Adds × Option String × Array Span :=
  let (head, args) := headOf stx
  let written := fun (x : Syntax) => if isWritten x then (spanOf? x).toArray else #[]
  if entityHeads.contains head then (.entity head, args[0]?.bind (·.isStrLit?), #[])
  else if let some (_, at?) := constraintHeads.find? (·.1 == head) then
    (.constraint head, none, ((at?.bind (args[·]?)).map written).getD #[])
  else if head == "across" then
    -- one constraint for each line of a list that is written out
    match args[1]? with
    | some l =>
      if l.isOfKind `«term[_]» then
        (.constraints "distanceTo" l[1].getSepArgs.size, none, ((args[2]?).map written).getD #[])
      else (.unknown, none, #[])
    | none => (.unknown, none, #[])
  else if head == "place" then
    let xs := (args.extract 1 3).map written
    (.place, none, if args.size == 3 && xs.all (·.size == 1) then xs.flatten else #[])
  else if head == "construction" then (.construction, none, #[])
  else if references.any (·.1 == head) then (.reference head, args[0]?.bind (·.isStrLit?), #[])
  else if choiceHeads.contains head then (.nothing, none, #[])
  else (.unknown, none, #[])

/-- One statement from the element `elem` of a `do` block. -/
def readStatement (elem : Syntax) : Option Statement := do
  let range ← spanOf? elem
  if elem.isOfKind ``Parser.Term.doExpr then
    let (adds, name?, numbers) := readTerm elem[0]
    return { adds, range, name?, numbers }
  else if elem.isOfKind ``Parser.Term.doLetArrow then
    let decl := elem.getArgs.back?.getD .missing
    let var := if decl.isOfKind ``Parser.Term.doIdDecl && decl[0].isIdent then
      decl[0].getId.eraseMacroScopes.toString else ""
    let value := decl.getArgs.find? (·.isOfKind ``Parser.Term.doExpr)
    let (adds, name?, numbers) := (value.map fun v => readTerm v[0]).getD (.unknown, none, #[])
    return { adds, range, var, name?, numbers }
  else if elem.isOfKind ``Parser.Term.doLet then
    -- a pure `let`
    return { adds := .nothing, range }
  else return { adds := .unknown, range }

/-- The block of `stx` when it is `sketch do …` itself, with a plane or without, in parentheses or
behind `open … in` or not. -/
partial def readBlock (map : FileMap) (stx : Syntax) : Option Block := do
  if stx.isOfKind ``Parser.Term.paren then return ← readBlock map stx[1]
  if stx.isOfKind ``Parser.Term.open then return ← readBlock map stx[3]
  let (head, args) := headOf stx
  guard (head == "sketch" && args.size == 1)
  let block := args[0]!
  guard (block.isOfKind ``Parser.Term.do)
  let seq := block[1]
  guard (seq.isOfKind ``Parser.Term.doSeqIndent)
  let items := seq[0].getArgs
  let statements ← items.mapM fun i => readStatement i[0]
  let place := fun (offset : Nat) => map.toPosition ⟨offset⟩
  -- the lines that each statement takes, and where it begins
  let lines := statements.map fun s => ((place s.range.start).line, (place s.range.stop).line)
  let columns := statements.map fun s => (place s.range.start).column
  let doLine := (place (← spanOf? block[0]).stop).line
  let apart := lines.size > 0 && columns.all (· == columns[0]!) &&
    (lines.foldl (init := (true, doLine)) fun (ok, last) (a, b) => (ok && last < a, b)).1 &&
    items.all fun i => i[1].isNone
  let entity := (statements.zip lines).foldl (init := doLine) fun at_ (s, _, b) =>
    if s.adds matches .entity _ | .reference _ then b else at_
  -- a line of `FileMap` counts from one, so the line after it has its number counted from zero
  let insert? := if apart then some (entity, (lines.back?.getD (0, 0)).2, columns[0]!) else none
  let plane? := stx[1].getArgs.findSome? fun a => do
    guard (a.isOfKind ``Parser.Term.namedArgument && lastOf a[1].getId == "plane")
    spanOf? a[3]
  return { statements, insert?, plane? }

/-- The first part of `stx` that `pick` takes, from the outside in. -/
partial def firstIn {α : Type} (pick : Syntax → Option α) (stx : Syntax) : Option α :=
  (pick stx).orElse fun _ => stx.getArgs.findSome? (firstIn pick)

/-- The block that defines the constant `c`, when `c` is a definition of the file that is being
elaborated and its body is a `sketch do` block. The definition is parsed again from the text. -/
def blockOf (c : Name) : CoreM (Option Block) := do
  let env ← getEnv
  if (env.getModuleIdxFor? c).isSome then return none
  let some ranges ← findDeclarationRanges? c | return none
  let map ← getFileMap
  let start := map.ofPosition ranges.range.pos
  let input := Parser.mkInputContext map.source (← getFileName)
  let ctx := { env, options := ← getOptions, currNamespace := ← getCurrNamespace,
               openDecls := ← getOpenDecls }
  let (stx, _, log) := Parser.parseCommand input ctx { pos := start } {}
  if log.hasErrors then return none
  return do
    let body ← firstIn (fun x =>
      if x.isOfKind ``Parser.Command.declValSimple then some x[1] else none) stx
    readBlock map body

/-- The function of `Sketch.Build` that adds an entity of this kind. -/
def headOfEntity : Sketch.Entity → String
  | .point .. => "point"
  | .line .. => "line"
  | .segment .. => "segment"
  | .circle .. => "circle"
  | .arc .. => "arc"

/-- Whether the function `head` of `Sketch.Build` adds a constraint of the kind of `c` in `s`. -/
def fitsConstraint (s : Sketch) (c : Sketch.Constraint) (head : String) : Bool :=
  match c with
  | .fixed .. => head == "fix"
  | .coincident .. => head == "coincident"
  | .distance _ q _ => head == if s.isPoint q then "distance" else "distanceTo"
  | .radius .. => head == "radius"
  | .angle .. => head == "angle"
  | .parallel .. => head == "parallel"
  | .perpendicular .. => head == "perpendicular"
  | .horizontal .. => head == "horizontal"
  | .vertical .. => head == "vertical"
  | .equal a _ => head == if s.isRound a then "equalRadius" else "equalLength"
  | .onObject _ o => head == if s.isRound o then "onCircle" else "onLine"
  | .tangent a _ _ => head == if s.isRound a then "touches" else "tangent"

/-- The statement of each entity, each constraint, each place and each mark of construction of a
sketch. -/
structure Matched where
  /-- The statement of each entity. -/
  entities : Array (Option Statement)
  /-- The statement of each constraint. -/
  constraints : Array (Option Statement)
  /-- The statement of each place. -/
  places : Array (Option Statement)
  /-- The statement of each entry of `Sketch.construction`. -/
  construction : Array (Option Statement)
deriving Inhabited, Repr

/-- `n` places with the statements of `before` at the front and those of `after` at the back; `none`
when there are more statements than places. Without unknown statements in between (`whole`) the
numbers must agree. -/
def pair (n : Nat) (before after : Array Statement) (whole : Bool) :
    Option (Array (Option Statement)) := do
  let k := before.size + after.size
  guard (if whole then k == n else k ≤ n)
  return before.map some ++ Array.replicate (n - k) none ++ after.map some

/-- The statements of a block paired with the parts of the sketch that it evaluates to, or `none`
when they do not agree. -/
def Block.match? (b : Block) (s : Sketch) : Option Matched := do
  let all := b.statements.flatMap (·.parts)
  let first := all.findIdx? (·.adds == .unknown)
  let last := all.size - (all.reverse.findIdx? (·.adds == .unknown)).getD 0
  let before := all.extract 0 (first.getD all.size)
  let after := if first.isSome then all.extract last all.size else #[]
  let parts := fun (n : Nat) (p : Adds → Bool) =>
    pair n (before.filter (p ·.adds)) (after.filter (p ·.adds)) first.isNone
  let entities ← parts s.entities.length (· matches .entity _)
  let constraints ← parts s.constraints.length (· matches .constraint _)
  let places ← parts s.places.length (· == .place)
  let construction ← parts s.construction.length (· == .construction)
  guard <| (entities.toList.zip s.entities).all fun (st?, e) => st?.all fun st =>
    st.adds == .entity (headOfEntity e) && st.name?.all (· == e.name)
  guard <| (constraints.toList.zip s.constraints).all fun (st?, c) => st?.all fun st =>
    match st.adds with
    | .constraint head => fitsConstraint s c head
    | _ => false
  return { entities, constraints, places, construction }

end SketchView
