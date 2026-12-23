/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPart

/-!
# Which source text made a part

The CAD worker says for each face of a scene which pieces of the source made it (`Links`). The
ranges are of the version of the document that the scene shows, so nothing uses them while the view
is out of date (`Pane.outOfDate`).

After an edit a piece is told again by its range, carried through the change of the text
(`Change.ranges`). Its key alone does not tell it, because the key counts the pieces of a
definition, and one put in before it moves the count. A change that takes the whole piece or cuts an
end of it gives no piece.

## Main definitions

* `Ideil.UI.Cad.LinkPart`, `Ideil.UI.Cad.Links`: the pieces and the faces they made.
* `Ideil.UI.Cad.Links.sources`, `Ideil.UI.Cad.Links.at`: from a part to its pieces, and back.
* `Ideil.UI.Cad.Change`, `Ideil.UI.Cad.Links.carried?`: a piece of source told again after an edit.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- A piece of source, as the view keeps it. -/
structure LinkPart where
  /-- A key that an edit elsewhere in the file does not change: the definition that holds the piece
  and the place of the piece among those of that definition. -/
  key : String := ""
  /-- The module that holds it, `none` for the view's document. -/
  module? : Option Lean.Name := none
  /-- Its start and end, line and column in characters from 0. -/
  range? : Option ((Nat × Nat) × (Nat × Nat)) := none
  /-- The piece around it. -/
  parent? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- The links of one scene. -/
structure Links where
  /-- `Shape.sceneHash` of the scene. -/
  sceneHash : String := ""
  /-- The pieces. -/
  parts : Array LinkPart := #[]
  /-- For each face, places in `parts`: those that made it, then those that the made part went
  through. -/
  faces : Array (Array Nat) := #[]
  /-- For each face, how many of its pieces, at the start of its list, made it; `0` when it was made
  somewhere inside the first. -/
  made : Array Nat := #[]
  deriving Repr, BEq, Inhabited

/-- True when the piece `i` lies around the piece `j`. A parent has a smaller place than its child,
and a parent that has not ends the search. -/
def Links.around (l : Links) (i j : Nat) : Bool := Id.run do
  let mut j := j
  for _ in [0:l.parts.size] do
    match (l.parts[j]?.bind (·.parent?)).filter (· < j) with
    | none => return false
    | some k =>
      if k == i then return true
      j := k
  return false

/-- The pieces that made the face `f`: more than one when parts share it. When all that is known is
that the face was made somewhere inside a piece, that piece. -/
def Links.makers (l : Links) (f : Nat) : Array Nat :=
  (l.faces.getD f #[]).extract 0 (max 1 (l.made.getD f 0))

/-- The pieces that made the part `p`, what the view marks in the text for it: a face's makers; for
an edge a piece that made both its faces, or, when there is none, the first maker of each. -/
def Links.sources (l : Links) (s : Shape) (p : Part) : Array Nat :=
  match p with
  | .face f => l.makers f
  | .edge e =>
    let own := (s.edgeParts.getD e {}).faces.map l.makers
    match (own.getD 0 #[]).find? fun i => own.all (·.contains i) with
    | some i => #[i]
    | none => own.foldl (fun out ps => match ps[0]? with
        | some i => if out.contains i then out else out.push i
        | none => out) #[]

/-- The innermost piece of the view's document at the text position `(line, column)`, its two ends
included. -/
def Links.pieceAt? (l : Links) (line col : Nat) : Option Nat := Id.run do
  let le (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let mut best : Option (Nat × ((Nat × Nat) × (Nat × Nat))) := none
  for h : i in [0:l.parts.size] do
    let p := l.parts[i]
    if p.module?.isSome then continue
    let some (a, b) := p.range? | continue
    if !(le a (line, col) && le (line, col) b) then continue
    if best.all fun (_, a', b') => le a' a && le b b' then best := some (i, a, b)
  return best.map (·.1)

/-- The parts of `s` made by the innermost piece at the text position `(line, column)`. A piece that
only puts others together made no face of its own, and gives none. -/
def Links.at (l : Links) (s : Shape) (line col : Nat) : Array Part :=
  match l.pieceAt? line col with
  | none => #[]
  | some i => (Array.range s.faces.size).filterMap fun f =>
    if (l.makers f).contains i then some (.face f) else none

/-- The faces of `s` that the innermost piece at the text position or a piece inside it made. -/
def Links.within (l : Links) (s : Shape) (line col : Nat) : Array Part :=
  match l.pieceAt? line col with
  | none => #[]
  | some i => (Array.range s.faces.size).filterMap fun f =>
    if (l.faces.getD f #[]).any fun j => j == i || l.around i j then some (.face f) else none

/-- For each face, the key of its first piece (`FaceRef.home`). -/
def Links.homes (l : Links) : Array String :=
  l.faces.map fun ps => ((ps[0]?.bind (l.parts[·]?)).map (·.key)).getD ""

/-! ## A piece of source after an edit -/

/-- A range of a text: its start and its end, line and column in characters from 0. -/
abbrev TextRange := (Nat × Nat) × (Nat × Nat)

/-- What an edit changed: the text between `start` and `oldStop` became the text between `start` and
`newStop`. Two edits count as one from the start of the first to the end of the last. -/
structure Change where
  /-- Where the texts begin to differ. -/
  start : Nat × Nat
  /-- The end of the changed text before the edit. -/
  oldStop : Nat × Nat
  /-- Its end after it. -/
  newStop : Nat × Nat
  deriving Repr, BEq, Inhabited

/-- The change from `old` to `new`, `none` when the texts are equal. -/
def Change.between (old new : String) : Option Change := Id.run do
  if old == new then return none
  let (a, b) := ((old.splitOn "\n").toArray, (new.splitOn "\n").toArray)
  let short := min a.size b.size
  let mut p := 0
  for i in [0:short] do
    if a[i]! != b[i]! then break
    p := i + 1
  -- whole lines put in or taken out: the change starts and ends at the starts of lines
  let mut same := 0
  for i in [0:short - p] do
    if a[a.size - 1 - i]! != b[b.size - 1 - i]! then break
    same := i + 1
  if p + same == short then
    return some { start := (p, 0), oldStop := (a.size - same, 0), newStop := (b.size - same, 0) }
  -- the last line of the shorter text can be a line with more after it in the other
  if p == short then p := p - 1
  let mut q := 0
  for i in [0:short - p - 1] do
    if a[a.size - 1 - i]! != b[b.size - 1 - i]! then break
    q := i + 1
  -- the lines `p … size - 1 - q` of each text differ
  let (ea, eb) := (a.size - 1 - q, b.size - 1 - q)
  let (first, first') := (a[p]!.toList.toArray, b[p]!.toList.toArray)
  let mut c := 0
  for i in [0:min first.size first'.size] do
    if first[i]! != first'[i]! then break
    c := i + 1
  let (last, last') := (a[ea]!.toList.toArray, b[eb]!.toList.toArray)
  -- on a line where both ends of the change lie, the two common parts do not overlap
  let room := min (last.size - (if ea == p then c else 0)) (last'.size - (if eb == p then c else 0))
  let mut d := 0
  for i in [0:room] do
    if last[last.size - 1 - i]! != last'[last'.size - 1 - i]! then break
    d := i + 1
  return some { start := (p, c), oldStop := (ea, last.size - d), newStop := (eb, last'.size - d) }

/-- `x` comes before `y` in a text. -/
private def before (x y : Nat × Nat) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

/-- The places after the change where the place `x` of the text before it can be: none inside the
changed text, and two where text was put in at `x` itself. -/
def Change.places (c : Change) (x : Nat × Nat) : Array (Nat × Nat) :=
  if before x c.start then #[x]
  else if x == c.start && c.start == c.oldStop then
    if c.newStop == c.start then #[x] else #[c.start, c.newStop]
  else if x == c.start then #[x]
  else if before x c.oldStop then #[]
  else if x.1 == c.oldStop.1 then #[(c.newStop.1, x.2 - c.oldStop.2 + c.newStop.2)]
  else #[(x.1 - c.oldStop.1 + c.newStop.1, x.2)]

/-- The ranges that the piece of source at `r` can have after the change. None when the change took
the whole piece or cut one of its ends, so that nothing says which piece it is now. -/
def Change.ranges (c : Change) (r : TextRange) : Array TextRange :=
  let whole := c.start != c.oldStop && !before r.1 c.start && !before c.oldStop r.2
  if whole then #[] else
  (c.places r.1).flatMap fun a => (c.places r.2).filterMap fun b =>
    if before a b then some (a, b) else none

/-- The pieces of the view's document at the range `r`: more than one when a definition is read at
several uses. -/
def Links.piecesOn (l : Links) (r : TextRange) : Array LinkPart :=
  l.parts.filter fun p => p.module?.isNone && p.range? == some r

/-- The piece of `l` that was at `r` in the document's text before the change, under the key `key`,
one of `uses` pieces there; `none` when nothing can be told for certain. -/
def Links.carried? (l : Links) (c? : Option Change) (r : TextRange) (key : String) (uses : Nat) :
    Option LinkPart :=
  let rs := match c? with
    | some c => c.ranges r
    | none => #[r]
  match rs.filterMap fun r => let ps := l.piecesOn r; if ps.isEmpty then none else some ps with
  | #[ps] =>
    if ps.size != uses then none else
    if uses == 1 then ps[0]? else
    match ps.filter (·.key == key) with
    | #[p] => some p
    | _ => none
  | _ => none

end Ideil.UI.Cad
