/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.SketchEdit

/-!
# Gestures of sketch mode that write several statements

A rectangle is four segments with their directions, an arc through three points is an arc about the
centre that they give, and an edge of the part is one statement that takes it. The functions compute
the changes of the source, as those of `Ideil.UI.SketchEdit` do.

## Main definitions

* `Ideil.UI.Cad.SketchData.rectangle`, `Ideil.UI.Cad.SketchData.arcThrough`.
* `Ideil.UI.Cad.SketchData.marking`: sets and clears the mark of construction.
* `Ideil.UI.Cad.SketchData.taking`: an edge of the part as a line of the sketch.

## References

* `docs/design/sketcher.md`: the statements of a sketch.
-/

namespace Ideil.UI.Cad

open Ideil.Core

/-- What a gesture writes. -/
private structure Written where
  /-- The words that no new name may be. -/
  words : List String
  /-- The changes that name what has no variable. -/
  edits : Gesture := #[]
  /-- The statements that add entities. -/
  entities : Array String := #[]
  /-- The other statements. -/
  rest : Array String := #[]

/-- A new name that begins with `base`. -/
private def Written.name (w : Written) (base : String) : String × Written :=
  let v := fresh w.words base
  (v, { w with words := v :: w.words })

/-- The decimals of the place `p`. -/
private def placeText (p : Float × Float) (digits : Nat) : Except String String := do
  let some x := written p.1 digits | throw "The place is too far away to be written"
  let some y := written p.2 digits | throw "The place is too far away to be written"
  return s!"{x} {y}"

/-- A new point at `p`. -/
private def Written.point (w : Written) (p : Float × Float) (digits : Nat) :
    Except String (String × Written) := do
  let (v, w) := w.name "p"
  return (v, { w with
    entities := w.entities.push s!"let {v} ← point {v.quote}"
    rest := w.rest.push s!"place {v} {← placeText p digits}" })

/-- The variables of `spots`, new points among them. -/
private def spotted (d : SketchData) (lines : Array String) (spots : Array Spot) (digits : Nat) :
    Except String (Array String × Written) := do
  let (names, edits, words) ← namesOf d lines (spots.filterMap fun | .old i => some i | _ => none)
  let mut w : Written := { words, edits }
  let mut out := #[]
  let mut seen := 0
  for s in spots do
    match s with
    | .old _ =>
      out := out.push names[seen]!
      seen := seen + 1
    | .new x y =>
      let (v, w') ← w.point (x, y) digits
      out := out.push v
      w := w'
  if out.toList.eraseDups.length != out.size then throw "The points of an entity are different"
  return (out, w)

/-- The change that writes `w` into `d`. -/
private def Written.gesture (w : Written) (d : SketchData) (lines : Array String) :
    Except String Gesture := do
  if let some why := d.locked? then throw why
  let some (entityLine, lastLine, col) := d.insert? | throw "The sketch cannot be changed"
  if entityLine == lastLine then
    return w.edits ++ newLines lines lastLine col (w.entities ++ w.rest)
  return w.edits ++ newLines lines entityLine col w.entities ++ newLines lines lastLine col w.rest

/-- The place of a spot of `d`. -/
def SketchData.spotAt? (d : SketchData) : Spot → Option (Float × Float)
  | .old i => d.at? i
  | .new x y => some (x, y)

/-- A rectangle with its sides along the axes and the opposite corners `a` and `c`: four points,
four segments, and the direction of each. -/
def SketchData.rectangle (d : SketchData) (lines : Array String) (a c : Spot) (digits : Nat) :
    Except String Gesture := do
  let (some (x0, y0), some (x1, y1)) := (d.spotAt? a, d.spotAt? c)
    | throw "The sketch has no place for this point"
  if written x0 digits == written x1 digits || written y0 digits == written y1 digits then
    throw "The corners of a rectangle do not lie on one line along an axis"
  let (ps, w) ← spotted d lines #[a, .new x1 y0, c, .new x0 y1] digits
  let mut w := w
  for k in [0:4] do
    let (v, w') := w.name "s"
    w := { w' with
      entities := w'.entities.push
        s!"let {v} ← segment {v.quote} {ps[k]!} {ps[(k + 1) % 4]!}"
      rest := w'.rest.push s!"{if k % 2 == 0 then "horizontal" else "vertical"} {v}" }
  w.gesture d lines

/-- The centre of the circle through `a`, `b` and `m`, and true when it runs from `a` over `m` to
`b` counter-clockwise. `none` when the three lie on one line. -/
def circleThrough? (a b m : Float × Float) : Option ((Float × Float) × Bool) := do
  let (bx, by_, mx, my) := (b.1 - a.1, b.2 - a.2, m.1 - a.1, m.2 - a.2)
  let cross := bx * my - by_ * mx
  let (b2, m2) := (bx * bx + by_ * by_, mx * mx + my * my)
  guard (cross.abs > 1e-6 * (b2 + m2))
  let x := (my * b2 - by_ * m2) / (2 * cross)
  let y := (bx * m2 - mx * b2) / (2 * cross)
  guard (x.isFinite && y.isFinite)
  return ((a.1 + x, a.2 + y), cross < 0)

/-- The number of straight pieces for a turn of `turn` radians on a circle of radius `r`, when a
point of the window is `unit` long: 96 for a circle, and as many more as it takes for no piece to
leave the curve by a tenth of a point, up to 4096. -/
def turnSteps (r turn unit : Float) : Nat :=
  let near := if unit > 0 && r > 0 then 3.141592653589793 * (r / (0.2 * unit)).sqrt else 0
  let whole := min 4096 (max 96 near)
  max 8 (turn.abs / 6.283185307179586 * whole).ceil.toUInt64.toNat

/-- The arc from `a` over `m` to `b` as points joined by straight lines (`turnSteps`). -/
def arcCurve (a b m : Float × Float) (unit : Float := 0) : Option (Array (Float × Float)) := do
  let (c, ccw) ← circleThrough? a b m
  let r := ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2).sqrt
  let full := 6.283185307179586
  let s := Float.atan2 (a.2 - c.2) (a.1 - c.1)
  let t := Float.atan2 (b.2 - c.2) (b.1 - c.1) - s
  let t := if ccw then (if t ≤ 0 then t + full else t) else (if t ≥ 0 then t - full else t)
  let n := turnSteps r t unit
  return (Array.range (n + 1)).map fun k =>
    let x := s + t * k.toFloat / n.toFloat
    (c.1 + r * x.cos, c.2 + r * x.sin)

/-- An arc from `a` to `b` over the place `m`, with a new point for its centre. -/
def SketchData.arcThrough (d : SketchData) (lines : Array String) (a b : Spot) (m : Float × Float)
    (digits : Nat) : Except String Gesture := do
  let (some p, some q) := (d.spotAt? a, d.spotAt? b)
    | throw "The sketch has no place for this point"
  let some (c, ccw) := circleThrough? p q m
    | throw "The three places lie on one line, so no arc goes through them"
  let (ps, w) ← spotted d lines #[a, b, .new c.1 c.2] digits
  let (v, w) := w.name "a"
  let (from_, to) := if ccw then (ps[0]!, ps[1]!) else (ps[1]!, ps[0]!)
  { w with entities := w.entities.push s!"let _ ← arc {v.quote} {ps[2]!} {from_} {to}" }.gesture
    d lines

/-- The entities `picked` marked as construction, or no more when all of them are. The second part
says what was done. -/
def SketchData.marking (d : SketchData) (lines : Array String) (picked : Array Nat) :
    Except String (Gesture × String) := do
  if let some why := d.locked? then throw why
  let some (_, lastLine, col) := d.insert? | throw "The sketch cannot be changed"
  let curves := picked.filter fun i =>
    (d.entities[i]?).any fun e => e.kind != .point && e.kind != .line
  if curves.isEmpty then throw "Select segments, circles or arcs to mark as construction"
  if curves.any fun i => d.entities[i]!.taken then
    throw "What is taken from the part is always construction"
  let clear := curves.all fun i => d.entities[i]!.construction
  if !clear then
    let (names, edits, _) ← namesOf d lines (curves.filter fun i => !d.entities[i]!.construction)
    return (edits ++ newLines lines lastLine col (names.map (s!"construction {·}")),
      "Marked as construction: it is no edge of the outline" ++ d.sidesNote curves)
  let mut edits : Gesture := #[]
  for i in curves do
    let some r := d.entities[i]!.marked? | throw "The mark was not found in the source"
    let (a, b) ← wholeLines lines r
    if b + 1 < lines.size then
      edits := edits.push { start := ⟨a, 0⟩, stop := ⟨b + 1, 0⟩, newText := "" }
    else
      edits := edits.push { start := ⟨a - 1, (lines.getD (a - 1) "").length⟩
                            stop := ⟨b, (lines.getD b "").length⟩, newText := "" }
  return (edits, "An edge of the outline again")

/-- The edge `pick` of the part, a term of the kernel, taken into the sketch: a line with its two
ends, or the circle of a `round` one. -/
def SketchData.taking (d : SketchData) (lines : Array String) (pick : String) (round : Bool) :
    Except String Gesture := do
  let (name, w) := ({ words := wordsOf lines } : Written).name "e"
  let head := if round then "circleOf" else "edgeOf"
  { w with entities := #[s!"let _ ← {head} {name.quote} ({pick})"] }.gesture d lines

end Ideil.UI.Cad
