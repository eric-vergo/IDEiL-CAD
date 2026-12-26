/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CodeWords
import Ideil.UI.CadSketch
import Ideil.UI.Nav

/-!
# The changes that sketch mode writes into the source

A sketch is its source text, so each gesture in a CAD view is a change of the document. These
functions compute the changes from the sketch that the CAD worker read (`Cad.SketchData`) and the
lines of the same text. They change no state: `Ideil.UI.RunSketch` gives the changes to the editor.

* A number that comes from the pointer is rounded to a step that fits the zoom (`digitsFor`), and
  that decimal is written (`written`).
* A new variable is a word that the document does not have (`fresh`).
* A deletion takes with it every statement that names a variable of what goes (`deletion`).

## Main definitions

* `Ideil.UI.Cad.Gesture`: the changes of one gesture, or `Except` a sentence that says why not.
* `Ideil.UI.Cad.SketchData.drawing`, `moved`, `constraining`, `dimensioned`, `deletion`.
* `Ideil.UI.Cad.ConstraintKind.order?`: how a constraint takes the entities selected.

## References

* `docs/design/cad-view.md`: the CAD view.
* `docs/design/sketcher.md`: the statements of a sketch.
-/

namespace Ideil.UI.Cad

open Ideil.Core

/-- The changes that one gesture makes in the document. -/
abbrev Gesture := Array UITextEdit

/-! ## Numbers -/

/-- The digits after the point for a place in a view where one window point is `size` long: the
largest power of ten that is not longer than one point, at most six digits. -/
def digitsFor (size : Float) : Nat := Id.run do
  let mut step : Float := 1
  let mut n := 0
  while step > size && n < 6 do
    step := step / 10
    n := n + 1
  return n

/-- `x` rounded to `digits` digits after the point as an argument in Lean source: a decimal without
zeros at its end, in parentheses when it is negative. `none` when `x` is not finite or is too large
to be rounded to one unit. -/
def written (x : Float) (digits : Nat) : Option String := do
  guard (x.isFinite && x.abs < 1e9)
  let one := 10 ^ digits
  let n := (x.abs * Float.ofNat one + 0.5).floor.toUInt64.toNat
  let frac := toString (n % one)
  let frac := String.ofList (List.replicate (digits - frac.length) '0') ++ frac
  let frac := String.ofList (frac.toList.reverse.dropWhile (· == '0')).reverse
  let text := if n % one == 0 then toString (n / one) else s!"{n / one}.{frac}"
  return if x < 0 && n != 0 then s!"(-{text})" else text

/-! ## Names -/

/-- `base` with the first number from 1 that makes a word which `words` does not have. -/
def fresh (words : List String) (base : String) : String := Id.run do
  for k in [1:words.length + 2] do
    let name := s!"{base}{k}"
    unless words.contains name do return name
  return s!"{base}{words.length + 2}"

/-- The letters that the variables of a kind begin with. -/
def EntityKind.base : EntityKind → String
  | .point => "p"
  | .line => "l"
  | .segment => "s"
  | .circle => "c"
  | .arc => "a"

/-- The function of `Sketch.Build` that adds an entity of the kind. -/
def EntityKind.head : EntityKind → String
  | .point => "point"
  | .line => "line"
  | .segment => "segment"
  | .circle => "circle"
  | .arc => "arc"

/-- How many points a gesture places for an entity of the kind: a segment and a line have two, a
circle has its centre, an arc its centre, its start and its end. -/
def EntityKind.points : EntityKind → Nat
  | .point | .circle => 1
  | .line | .segment => 2
  | .arc => 3

/-! ## The constraints that fit -/

/-- The function of `Sketch.Build` that adds the constraint. -/
def ConstraintKind.head : ConstraintKind → String
  | .fix => "fix"
  | .coincident => "coincident"
  | .distance => "distance"
  | .distanceTo => "distanceTo"
  | .radius => "radius"
  | .angle => "angle"
  | .parallel => "parallel"
  | .perpendicular => "perpendicular"
  | .horizontal => "horizontal"
  | .vertical => "vertical"
  | .equalLength => "equalLength"
  | .equalRadius => "equalRadius"
  | .onLine => "onLine"
  | .onCircle => "onCircle"
  | .tangent => "tangent"
  | .touches => "touches"

/-- True when the constraint asks for one number. -/
def ConstraintKind.asks : ConstraintKind → Bool
  | .distance | .distanceTo | .radius | .angle => true
  | _ => false

/-- The three sorts of arguments of the constraints. -/
private inductive Sort_ where
  /-- A point. -/
  | point
  /-- A line or a segment. -/
  | straight
  /-- A circle or an arc. -/
  | round
  deriving BEq

private def EntityKind.sort : EntityKind → Sort_
  | .point => .point
  | .line | .segment => .straight
  | .circle | .arc => .round

private def ConstraintKind.takes : ConstraintKind → List Sort_
  | .fix => [.point]
  | .coincident | .distance => [.point, .point]
  | .distanceTo | .onLine => [.point, .straight]
  | .radius => [.round]
  | .angle | .parallel | .perpendicular | .equalLength => [.straight, .straight]
  | .horizontal | .vertical => [.straight]
  | .equalRadius | .touches => [.round, .round]
  | .onCircle => [.point, .round]
  | .tangent => [.straight, .round]

/-- What the constraint needs selected, in words. -/
def ConstraintKind.needs (k : ConstraintKind) : String :=
  match k.takes with
  | [.point] => "a point"
  | [.straight] => "a line or a segment"
  | [.round] => "a circle or an arc"
  | [.point, .point] => "two points"
  | [.straight, .straight] => "two lines or segments"
  | [.round, .round] => "two circles or arcs"
  | [.point, .straight] => "a point and a line or a segment"
  | [.point, .round] => "a point and a circle or an arc"
  | _ => "a line or a segment, and a circle or an arc"

/-- The entities `picked` in the order that the constraint `k` takes them, or `none` when it does
not fit them. A constraint of two different sorts takes them picked in either order; the two ends of
a picked segment stand for it where the constraint takes two points. -/
def ConstraintKind.order? (k : ConstraintKind) (es : Array SketchEntity) (picked : Array Nat) :
    Option (Array Nat) := do
  let sorts ← picked.toList.mapM fun i => es[i]?.map (·.kind.sort)
  if sorts == k.takes then return picked
  if sorts.reverse == k.takes then return picked.reverse
  if k == .distance then
    let #[i] := picked | none
    let e ← es[i]?
    guard (e.kind == .segment && e.points.size == 2)
    return e.points
  none

/-- The constraints that fit the entities `picked`, in the order of the menus. -/
def SketchData.fitting (d : SketchData) (picked : Array Nat) : Array ConstraintKind :=
  ConstraintKind.all.filter fun k => (k.order? d.entities picked).isSome

/-! ## Places of numbers -/

/-- Where the numbers of each entity begin in `SketchData.values`. -/
def SketchData.offsets (d : SketchData) : Array Nat :=
  (d.entities.foldl (init := (#[], 0)) fun (out, n) e =>
    (out.push n, n + match e.kind with
      | .point => 2
      | .circle | .arc => 1
      | .line | .segment => 0)).1

/-- Where the point `i` is, when the sketch has a finite place for it. -/
def SketchData.at? (d : SketchData) (i : Nat) : Option (Float × Float) := do
  guard ((← d.entities[i]?).kind == .point)
  let k ← d.offsets[i]?
  guard (k + 1 < d.values.size)
  let (x, y) := (d.values.get! k, d.values.get! (k + 1))
  guard (x.isFinite && y.isFinite)
  return (x, y)

/-- The radius of the circle or arc `i`, when the sketch has a finite one. -/
def SketchData.radius? (d : SketchData) (i : Nat) : Option Float := do
  let e ← d.entities[i]?
  guard (e.kind == .circle || e.kind == .arc)
  let k ← d.offsets[i]?
  guard (k < d.values.size)
  let r := d.values.get! k
  guard (r.isFinite && r > 0)
  return r

/-! ## The changes -/

/-- Why a sketch cannot be changed from the view, when it cannot. -/
def SketchData.locked? (d : SketchData) : Option String :=
  if d.insert?.isSome then none else
  some "This sketch is not a sketch do block of this file with one statement on each line, so it \
    can be looked at here and not changed"

/-- The change that writes `t` at the range `r`. -/
def change (r : (Nat × Nat) × (Nat × Nat)) (newText : String) : UITextEdit :=
  { start := ⟨r.1.1, r.1.2⟩, stop := ⟨r.2.1, r.2.2⟩, newText }

/-- New lines before the line `line`, each with the indentation `col`. Past the last line they go
to its end. -/
def newLines (lines : Array String) (line col : Nat) (texts : Array String) :
    Gesture :=
  if texts.isEmpty then #[] else
  let pad := String.ofList (List.replicate col ' ')
  if line < lines.size then
    #[{ start := ⟨line, 0⟩, stop := ⟨line, 0⟩,
        newText := texts.foldl (fun s t => s ++ pad ++ t ++ "\n") "" }]
  else
    let last := lines.size - 1
    let p : Pos := ⟨last, (lines.getD last "").length⟩
    #[{ start := p, stop := p, newText := texts.foldl (fun s t => s ++ "\n" ++ pad ++ t) "" }]

/-- The words of the document, which no new name may be, with the parts of those that have full
stops in them: a pick by `pad.s1.top` whose `s1` is deleted from the sketch must not find the next
edge that is drawn. -/
def wordsOf (lines : Array String) : List String :=
  lines.toList.flatMap codeWords |>.flatMap fun w =>
    match w.splitOn "." with
    | [_] => [w]
    | parts => w :: parts.filter (!·.isEmpty)

/-- The field that the entity `e` is of the value of `edgeOf` or `circleOf`, which adds it. -/
def SketchEntity.takenField (e : SketchEntity) : String :=
  match e.kind with
  | .point => (e.name.splitOn ".").getLastD ""
  | .circle => "round"
  | _ => "line"

/-- The variable of the entity `i`, with the change that names it when its statement is
`let _ ← …`. -/
private def nameOf (d : SketchData) (lines : Array String) (words : List String) (i : Nat) :
    Except String (String × Gesture) := do
  let some e := d.entities[i]? | throw "The sketch has no such entity"
  unless e.var.isEmpty do return (e.var, #[])
  let nameless := s!"The {e.kind.word.toLower} {e.name.quote} has no variable in the source, so no \
    statement can name it"
  let some ((l, c), _) := e.range? | throw nameless
  let rest := (((lines.getD l "").toList.drop c).dropWhile (· == ' '))
  unless rest.take 5 == "let _".toList && !(rest[5]?.any continuesName) do throw nameless
  let at_ := c + (((lines.getD l "").toList.drop c).takeWhile (· == ' ')).length + 4
  let v := fresh words (if e.taken then "e" else e.kind.base)
  let own := if e.taken then s!"{v}.{e.takenField}" else v
  return (own, #[change ((l, at_), (l, at_ + 1)) v])

/-- The variables of `is`, each different entity named once. -/
def namesOf (d : SketchData) (lines : Array String) (is : Array Nat) :
    Except String (Array String × Gesture × List String) := do
  let mut words := wordsOf lines
  let mut known : Array (Nat × String) := #[]
  let mut edits : Gesture := #[]
  for i in is do
    if known.any (·.1 == i) then continue
    -- the ends and the line of an edge of the part come from one statement, which has one name
    if let some e := d.entities[i]?.filter fun e => e.taken && e.var.isEmpty then
      if let some (_, v) := known.find? fun (j, _) =>
          d.entities[j]?.any fun o => o.taken && o.range? == e.range? then
        known := known.push (i, s!"{(v.splitOn ".").headD ""}.{e.takenField}")
        continue
    let (v, e) ← nameOf d lines words i
    known := known.push (i, v)
    words := (v.splitOn ".").headD "" :: words
    edits := edits ++ e
  return (is.map fun i => ((known.find? (·.1 == i)).map (·.2)).getD "", edits, words)

/-- A place of a gesture: a point that the sketch has, or a new one at a place in its plane. -/
inductive Spot where
  /-- The point with this place among the entities. -/
  | old (i : Nat)
  /-- A new point. -/
  | new (x y : Float)
  deriving Repr, BEq, Inhabited

/-- The statements for a new entity of kind `kind` on `spots`: its new points, itself, and the
places of the new points. Segments can go through more than two spots, and back to the first one
when `closed`. A circle also gets the radius `radius?`, as a constraint, because no other statement
says how large it is. -/
def SketchData.drawing (d : SketchData) (lines : Array String) (kind : EntityKind)
    (spots : Array Spot) (digits : Nat) (radius? : Option Float := none)
    (closed : Bool := false) : Except String Gesture := do
  if let some why := d.locked? then throw why
  let some (entityLine, lastLine, col) := d.insert? | throw "The sketch cannot be changed"
  let chain := kind == .segment && spots.size ≥ 2
  if spots.size != kind.points && !chain then throw "The entity needs other points"
  let old := spots.filterMap fun | .old i => some i | .new .. => none
  let (names, edits, words) ← namesOf d lines old
  let mut words := words
  let mut entities := #[]
  let mut places := #[]
  let mut args := #[]
  let mut seen := 0
  for s in spots do
    match s with
    | .old _ =>
      args := args.push names[seen]!
      seen := seen + 1
    | .new x y =>
      let some tx := written x digits | throw "The place is too far away to be written"
      let some ty := written y digits | throw "The place is too far away to be written"
      let v := fresh words "p"
      words := v :: words
      args := args.push v
      entities := entities.push s!"let {v} ← point {v.quote}"
      places := places.push s!"place {v} {tx} {ty}"
  if chain then
    let ends := if closed && args.size > 2 then args.push args[0]! else args
    for k in [1:ends.size] do
      if ends[k - 1]! == ends[k]! then throw "The two ends of a segment are different points"
      let v := fresh words kind.base
      words := v :: words
      entities := entities.push s!"let _ ← segment {v.quote} {ends[k - 1]!} {ends[k]!}"
  else if kind != .point then
    if args.toList.eraseDups.length != args.size then throw "The points of an entity are different"
    let v := fresh words kind.base
    let bound := if radius?.isSome then v else "_"
    entities := entities.push
      s!"let {bound} ← {kind.head} {v.quote} {" ".intercalate args.toList}"
    if let some r := radius? then
      let some t := written r digits | throw "The radius is too large to be written"
      if t == "0" then throw "The radius is too small for this zoom"
      places := places.push s!"radius {v} {t}"
  if entities.isEmpty then throw "There is a point here already"
  if entityLine == lastLine then
    return edits ++ newLines lines lastLine col (entities ++ places)
  return edits ++ newLines lines entityLine col entities ++ newLines lines lastLine col places

/-- The new numbers of the points of `d` when the point `p` is pulled: `values` are the numbers of
the sketch after the move. The `place` of `p` is written, or added when it has none, and every
other place of a point that moved. -/
def SketchData.moved (d : SketchData) (lines : Array String) (p : Nat) (values : FloatArray)
    (digits : Nat) : Except String Gesture := do
  if let some why := d.locked? then throw why
  let some (_, lastLine, col) := d.insert? | throw "The sketch cannot be changed"
  let after := { d with values }
  let text (i : Nat) : Except String (String × String) := do
    let some (x, y) := after.at? i | throw "The solver gave no place for the point"
    let some tx := written x digits | throw "The place is too far away to be written"
    let some ty := written y digits | throw "The place is too far away to be written"
    return (tx, ty)
  let mut edits : Gesture := #[]
  for pl in d.places do
    let same := d.at? pl.point == after.at? pl.point
    if same && pl.point != p then continue
    match pl.x?, pl.y? with
    | some rx, some ry =>
      let (tx, ty) ← text pl.point
      edits := (edits.push (change rx tx)).push (change ry ty)
    | _, _ =>
      if pl.point == p then
        throw "The place of this point is not written as two numbers, so dragging cannot change it"
  if d.places.any (·.point == p) then return edits
  let (names, named, _) ← namesOf d lines #[p]
  let (tx, ty) ← text p
  return edits ++ named ++ newLines lines lastLine col #[s!"place {names[0]!} {tx} {ty}"]

/-- True when `text` can stand as a number of a sketch: one line without a comment, a string or a
command, its brackets closed. What it means is for Lean to say. -/
def dimensionOk (text : String) : Bool := Id.run do
  let t := text.trimAscii.toString
  if t.isEmpty || t.length > 200 then return false
  if t.any fun c => c == '\n' || c == '\r' || c == '"' || c == '#' || c == ';' || c == '←' then
    return false
  if (t.splitOn "--").length > 1 || (t.splitOn "/-").length > 1 then return false
  let mut depth := 0
  for c in t.toList do
    if c == '(' then depth := depth + 1
    if c == ')' then
      if depth == 0 then return false
      depth := depth - 1
  return depth == 0

/-- `text` with each root sign as the sketch language writes it: `√2` is `root 2`, and `3√2` is
`3 * root 2`. -/
private def rooted (text : String) : String := Id.run do
  let mut out := ""
  for c in text.toList do
    if c != '√' then out := out.push c; continue
    let before := out.trimAsciiEnd.toString
    let times := before.toList.getLast?.any fun c => c.isDigit || c == ')'
    out := if times then before ++ " * root " else out ++ "root "
  return out

/-- `text` as one argument: a number as it is, anything else in parentheses, a root sign in the
words of the sketch language. -/
def argument (text : String) : String :=
  let t := rooted text.trimAscii.toString
  if t.all fun c => c.isDigit || c == '.' then t else
  if t.startsWith "(" && t.endsWith ")" && !((t.drop 1).dropEnd 1).contains '(' &&
      !((t.drop 1).dropEnd 1).contains ')' then t
  else s!"({t})"

/-! ## Angles

A sketch counts the angle from its first line to its second one counter-clockwise, up to a half
turn. A person sees two lines and the angle between them, without a sign. -/

/-- The angle in degrees between the lines `i` and `j` as they are drawn. Its size is what a person
sees: between two segments with a common end it is the angle there, up to 180; else it is the
smaller angle of the two lines. Its sign says on which side of the first line the second one lies.
The second part is true for a common end. -/
def SketchData.angleSeen? (d : SketchData) (i j : Nat) : Option (Float × Bool) := do
  let (e, f) := (← d.entities[i]?, ← d.entities[j]?)
  let (a, b) := (← d.at? (← e.points[0]?), ← d.at? (← e.points[1]?))
  let (p, q) := (← d.at? (← f.points[0]?), ← d.at? (← f.points[1]?))
  let far (x y : Float × Float) : Float := ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2).sqrt
  let least := min (far a b) (far p q)
  guard (least > 0)
  let one (x y : Float × Float) : Bool := far x y < 1e-6 * least
  let turn (a b p q : Float × Float) : Float :=
    let (ux, uy, vx, vy) := (b.1 - a.1, b.2 - a.2, q.1 - p.1, q.2 - p.2)
    Float.atan2 (ux * vy - uy * vx) (ux * vx + uy * vy) * 180 / 3.141592653589793
  let whole := e.kind == .segment && f.kind == .segment
  if whole && one a p then return (turn a b p q, true)
  if whole && one a q then return (turn a b q p, true)
  if whole && one b p then return (turn b a p q, true)
  if whole && one b q then return (turn b a q p, true)
  let t := turn a b p q
  return (if t > 90 then t - 180 else if t ≤ -90 then t + 180 else t, false)

/-- `text` without white space at its ends and without the parentheses round a number. -/
def bare (text : String) : String :=
  let t := text.trimAscii.toString
  if t.startsWith "(" && t.endsWith ")" && !((t.drop 1).contains '(') then
    ((t.drop 1).dropEnd 1).trimAscii.toString
  else t

/-- The number that `text` writes with digits only, as a fraction in lowest terms without its sign:
`72`, `-72.1`, `1/3`. `none` for anything longer, which is for Lean to read. -/
def plain? (text : String) : Option (Nat × Nat) :=
  let t := bare text
  let t := if t.startsWith "-" then (t.drop 1).trimAscii.toString else t
  let digits (s : String) : Option Nat :=
    if !s.isEmpty && s.length ≤ 20 && s.all Char.isDigit then s.toNat? else none
  let lowest (n m : Nat) : Option (Nat × Nat) :=
    if m == 0 then none else some (n / Nat.gcd n m, m / Nat.gcd n m)
  match t.splitOn "/", t.splitOn "." with
  | [a, b], [_] => do lowest (← digits a.trimAscii.toString) (← digits b.trimAscii.toString)
  | [_], [a, b] => do lowest (← digits (a ++ b)) (10 ^ b.length)
  | [_], [a] => do lowest (← digits a) 1
  | _, _ => none

/-- `text` with the other sign. -/
def negated (text : String) : String :=
  let t := bare text
  if t.startsWith "-" && (plain? t).isSome then ((t.drop 1).trimAscii).toString
  else if (plain? t).isSome then s!"(-{t})"
  else s!"(-{argument t})"

/-- Two lengths, the longer one from 10 to 20, whose right triangle has an angle near `deg` degrees
between 0 and 90, in tenths, and `none` where the shorter one would be too short to come near. -/
private def triangle? (deg : Float) : Option (Nat × Nat) := do
  guard (0 < deg && deg < 90)
  let flat := deg ≤ 45
  let tan := ((if flat then deg else 90 - deg) * 3.141592653589793 / 180).tan
  let short (n : Nat) : Nat := (n.toFloat * tan + 0.5).floor.toUInt64.toNat
  let off (n : Nat) : Float := ((short n).toFloat / n.toFloat - tan).abs
  let n := (List.range 101).foldl (init := 100) fun n k =>
    if off (100 + k) < off n then 100 + k else n
  guard (off n * 20 < tan)
  return if flat then (n, short n) else (short n, n)

/-- Why a sketch cannot take the angle `text`, with what to do in its place, short enough for the
title of the field; `none` when it can, or when `text` is not a plain number. The solver writes the
cosine and the sine of the multiples of 3°, halved up to four times, with square roots, and refuses
a sketch with any other angle. -/
def angleRefused? (text : String) : Option String := do
  let (n, m) ← plain? text
  if n % 3 == 0 && [1, 2, 4, 8, 16].contains m then none
  let deg := n.toFloat / m.toFloat
  let turn := deg - 180 * (deg / 180).floor
  let told (n : Nat) : String := if n % 10 == 0 then s!"{n / 10}" else s!"{n / 10}.{n % 10}"
  let t := bare text
  let t := if t.startsWith "-" then (t.drop 1).copy else t
  let how := match triangle? (if turn ≤ 90 then turn else 180 - turn) with
    | some (x, y) => s!"two lengths: {told x} {if turn ≤ 90 then "along" else "back along"} \
        the first line, {told y} square to it"
    | none => "two lengths"
  return s!"{t}° is not exact here. Use {how}"

/-- The angle `text`, which a person typed for the lines `i` and `j` as they see them, as the sketch
counts it: on the side of the first line on which the second one lies. A minus means the other
side. -/
def SketchData.angleMeant (d : SketchData) (i j : Nat) (text : String) : String :=
  match d.angleSeen? i j with
  | none => text
  | some (seen, common) =>
    let back : Bool :=
      if common then decide (seen < 0) else
      match plain? text with
      | none => decide (seen < 0)
      | some (n, m) =>
        -- of the two directions, the one nearer to the line as it is drawn
        let v := n.toFloat / m.toFloat
        let off (x : Float) : Float :=
          let t := (x - seen) - 180 * ((x - seen) / 180).floor
          min t (180 - t)
        if off v == off (-v) then decide (seen < 0) else decide (off (-v) < off v)
    if back then negated text else text

/-- What the constraint `k` of the entities `picked` measures now: the first number to offer. -/
def SketchData.measure? (d : SketchData) (k : ConstraintKind) (picked : Array Nat) :
    Option Float := do
  let is ← k.order? d.entities picked
  let ends (i : Nat) : Option ((Float × Float) × (Float × Float)) := do
    let e ← d.entities[i]?
    return (← d.at? (← e.points[0]?), ← d.at? (← e.points[1]?))
  match k with
  | .distance =>
    let (a, b) := (← d.at? is[0]!, ← d.at? is[1]!)
    return ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2).sqrt
  | .distanceTo =>
    let p ← d.at? is[0]!
    let (a, b) ← ends is[1]!
    let (ux, uy) := (b.1 - a.1, b.2 - a.2)
    let n := (ux ^ 2 + uy ^ 2).sqrt
    guard (n > 0)
    return ((ux * (p.2 - a.2) - uy * (p.1 - a.1)) / n).abs
  | .radius => d.radius? is[0]!
  | .angle => return (← d.angleSeen? is[0]! is[1]!).1.abs
  | _ => none

/-- The obvious dimension of the entities `picked`: its kind, and what it is about. A line gets its
length, a circle or an arc its radius, two points their distance, two lines their angle, or their
distance when they are parallel. Nothing is offered where the constraints fix everything already. -/
def SketchData.obvious (d : SketchData) (picked : Array Nat) :
    Except String (ConstraintKind × Array Nat) := do
  let round (e : SketchEntity) : Bool := e.kind == .circle || e.kind == .arc
  let es := picked.filterMap (d.entities[·]?)
  let (k, is) ← match es, picked with
    | #[e], #[i] =>
      if e.kind == .point then
        throw "Select a second point, or a line, for the distance from this point"
      else if round e then pure (.radius, #[i]) else pure (.distance, e.points)
    | #[a, b], #[i, j] =>
      -- a circle stands for its centre
      let centre (e : SketchEntity) (i : Nat) : Nat := if round e then e.points.getD 0 i else i
      let straight (e : SketchEntity) : Bool := e.kind == .segment || e.kind == .line
      if straight a && straight b then
        if (d.angleSeen? i j).any fun (m, _) => m.abs < 1e-7 || (m.abs - 180).abs < 1e-7 then
          pure (.distanceTo, #[a.points.getD 0 i, j])
        else pure (.angle, #[i, j])
      else if straight a then pure (.distanceTo, #[centre b j, i])
      else if straight b then pure (.distanceTo, #[centre a i, j])
      else pure (.distance, #[centre a i, centre b j])
    | _, _ => throw "Select a line, a circle, an arc, two points or two lines for a dimension, \
        or a number to change it"
  if (k.order? d.entities is).isNone then throw s!"{k.word}: select {k.needs}"
  if is.all fun i => (d.entities[i]?).any (·.state == .fixed) then
    throw "The constraints fix this already. Change a number of theirs, or delete one of them first"
  return (k, is)

/-- The statement for the constraint `k` of the entities `picked`, with the number `number` where
it takes one. A fixed point is fixed where it is. -/
def SketchData.constraining (d : SketchData) (lines : Array String) (k : ConstraintKind)
    (picked : Array Nat) (number : String) (digits : Nat) : Except String Gesture := do
  if let some why := d.locked? then throw why
  let some (_, lastLine, col) := d.insert? | throw "The sketch cannot be changed"
  let some is := k.order? d.entities picked | throw s!"{k.word}: select {k.needs}"
  let (names, edits, _) ← namesOf d lines is
  let numbers ← do
    if k == .fix then
      let some (x, y) := d.at? is[0]! | throw "The sketch has no place for this point"
      let some tx := written x digits | throw "The place is too far away to be written"
      let some ty := written y digits | throw "The place is too far away to be written"
      pure s!" {tx} {ty}"
    else if k.asks then
      unless dimensionOk number do throw "This is not a number that a sketch can take"
      if k == .angle then
        if let some why := angleRefused? number then throw why
      let number := if k == .angle then d.angleMeant is[0]! is[1]! number else number
      pure s!" {argument number}"
    else pure ""
  let line := s!"{k.head} {" ".intercalate names.toList}{numbers}"
  return edits ++ newLines lines lastLine col #[line]

/-- The choices that keep the sketch as it is drawn, as statements after the others. -/
def SketchData.keeping (d : SketchData) (lines : Array String) : Except String Gesture := do
  if let some why := d.locked? then throw why
  let some (_, lastLine, col) := d.insert? | throw "The sketch cannot be changed"
  let points := d.keep.foldl (init := #[]) fun acc (_, ps) =>
    ps.foldl (init := acc) fun acc i => if acc.contains i then acc else acc.push i
  let (names, edits, _) ← namesOf d lines points
  let word (i : Nat) : String := names.getD ((points.idxOf? i).getD points.size) "_"
  return edits ++ newLines lines lastLine col (d.keep.map fun (w, ps) =>
    s!"{w} {" ".intercalate (ps.map word).toList}")

/-- The number of the constraint `c` as the source writes it, when it is on one line of `lines`. -/
def SketchConstraint.number? (c : SketchConstraint) (lines : Array String) : Option String := do
  let ((l, a), (l', b)) ← c.dimension?
  guard (l == l' && a < b)
  return String.ofList (((← lines[l]?).toList.take b).drop a)

/-- True for a constraint that sets the angle between two lines. -/
def SketchData.isAngle (d : SketchData) (c : SketchConstraint) : Bool :=
  c.dimension?.isSome && c.entities.size == 2 && c.entities.all fun i =>
    (d.entities[i]?).any fun e => e.kind == .segment || e.kind == .line

/-- The number of the constraint `c` changed to `number`. An angle is typed without the sign that
says from which side the source counts it, and keeps that side. -/
def SketchData.dimensioned (d : SketchData) (lines : Array String) (c : Nat) (number : String) :
    Except String Gesture := do
  if let some why := d.locked? then throw why
  let some r := d.constraints[c]?.bind (·.dimension?)
    | throw "This constraint has no number that can be changed here"
  unless dimensionOk number do throw "This is not a number that a sketch can take"
  if !((d.constraints[c]?).any d.isAngle) then return #[change r (argument number)]
  if let some why := angleRefused? number then throw why
  let old := ((d.constraints[c]?).bind (·.number? lines)).getD ""
  let number := if (bare old).startsWith "-" then negated number else number
  return #[change r (argument number)]

/-- The entities that go when `picked` do: each one that stands on a point that goes too, and all
that one statement takes from the part. -/
def SketchData.goes (d : SketchData) (picked : Array Nat) : Array Nat :=
  -- one statement takes an edge of the part with its ends
  let ranges := (picked.filterMap (d.entities[·]?)).filter (·.taken) |>.map (·.range?)
  let picked := (Array.range d.entities.size).filter fun i =>
    picked.contains i || (d.entities[i]!.taken && ranges.contains d.entities[i]!.range?)
  (Array.range d.entities.size).filter fun i =>
    picked.contains i || (d.entities[i]!.points.any picked.contains)

/-- What to say when the edges `gone` leave an open chain of the sketch, and nothing when no chain
turns. A cut by an open chain has its inside to the left of the chain, as the first of its edges in
the text is drawn; so when that one goes, the next one can turn the two sides. -/
def SketchData.sidesNote (d : SketchData) (gone : Array Nat) : String :=
  let turned := d.opens.any fun chain =>
    let left := chain.filter (!gone.contains ·.1)
    match left[0]? with
    | none => false
    | some e => !(left.foldl (init := e) fun m e => if e.1 < m.1 then e else m).2
  if turned then ". The open chain runs the other way now: the inside and the outside of a cut by \
    it change places" else ""

/-- The whole lines of the statement `r`. Outside a statement there must be only white space. -/
def wholeLines (lines : Array String) (r : (Nat × Nat) × (Nat × Nat)) :
    Except String (Nat × Nat) := do
  let ((l0, c0), (l1, c1)) := r
  let before := (lines.getD l0 "").toList.take c0
  let after := (lines.getD l1 "").toList.drop c1
  unless before.all (·.isWhitespace) && (codeOfLine (String.ofList after)).trimAscii.isEmpty do
    throw "A statement to be deleted shares its line with other text"
  return (l0, l1)

/-- The deletion of the entities `picked` and of the constraints `cs`: their statements, the
entities on a deleted point, and the constraints, places and choices that name one of them. The
second part says what goes, in words. A sketch of which nothing would stay keeps its lines, because
a `do` block without a statement does not parse. -/
def SketchData.deletion (d : SketchData) (lines : Array String) (picked cs : Array Nat) :
    Except String (Gesture × String) := do
  if let some why := d.locked? then throw why
  let some (_, lastLine, _) := d.insert? | throw "The sketch cannot be changed"
  let gone := d.goes picked
  let cs := (Array.range d.constraints.size).filter fun k =>
    cs.contains k || d.constraints[k]!.entities.any gone.contains
  if gone.isEmpty && cs.isEmpty then throw "Nothing is selected"
  let mut spans : Array (Nat × Nat) := #[]
  let missing := "A statement to be deleted was not found in the source"
  for i in gone do
    let some r := d.entities[i]!.range? | throw missing
    spans := spans.push (← wholeLines lines r)
  for k in cs do
    let some r := d.constraints[k]!.range? | throw missing
    spans := spans.push (← wholeLines lines r)
  for p in d.places do
    if gone.contains p.point then
      let some r := p.range? | throw missing
      spans := spans.push (← wholeLines lines r)
  -- the choices are not among the parts of the sketch that the view has: they are read by their
  -- lines, as the marks of construction are, and any other line that names what goes stops the
  -- deletion
  let vars := (gone.map (d.entities[·]!.var)).filter (!·.isEmpty)
  let first := d.entities.foldl (init := lastLine) fun m e =>
    match e.range? with
    | some r => min m r.1.1
    | none => m
  let choices := ["left", "right", "ahead", "behind", "east", "west", "north", "south",
    "construction"]
  for l in [first:min lastLine lines.size] do
    if spans.any fun (a, b) => a ≤ l && l ≤ b then continue
    let words := codeWords lines[l]!
    unless words.any vars.contains do continue
    unless words.head?.any choices.contains do
      throw s!"Line {l + 1} still uses what would be deleted"
    spans := spans.push (l, l)
  let rows := (Array.range lines.size).filter fun l => spans.any fun (a, b) => a ≤ l && l ≤ b
  let others := (Array.range lines.size).any fun l => first ≤ l && l < lastLine &&
    !rows.contains l && !(codeWords lines[l]!).isEmpty
  unless others do throw "A sketch needs at least one statement, so the last ones stay"
  let edits := rows.map fun l =>
    if l + 1 < lines.size then
      ({ start := ⟨l, 0⟩, stop := ⟨l + 1, 0⟩, newText := "" } : UITextEdit)
    else
      { start := ⟨l - 1, (lines.getD (l - 1) "").length⟩, stop := ⟨l, lines[l]!.length⟩,
        newText := "" }
  let count (n : Nat) (one many : String) : String := s!"{n} {if n == 1 then one else many}"
  let said := if gone.isEmpty then
      match cs with
      | #[k] => s!"the constraint \"{(d.constraints[k]!).text}\", and nothing else"
      | _ => count cs.size "constraint" "constraints"
    else
      let said := count gone.size "entity" "entities"
      if cs.isEmpty then said else said ++ " and " ++ count cs.size "constraint" "constraints"
  return (edits, s!"Deleted {said}{d.sidesNote gone}. Undo brings {
    if gone.size + cs.size == 1 then "it" else "all of it"} back")

end Ideil.UI.Cad
