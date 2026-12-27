/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadPane

/-!
# What is pointed at and selected in a CAD view, in words

A face is named by the names that the recipe gives it and by the kind of its surface, an edge by its
faces. The words say where the source is that made a selected part, and whether two pieces made it.
They are the view's own; the names in them are the recipe's, made visible-safe where the scene is
read.

## Main definitions

* `Ideil.UI.Cad.Shape.partName`: a part in words.
* `Ideil.UI.Cad.Pane.partText?`: what the view's status says of the selection.
* `Ideil.UI.Cad.Pane.facts?`, `Ideil.UI.Cad.Pane.selectionBox?`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- `a`, `a and b`, `a, b and c`. -/
def listText : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | a :: rest => s!"{a}, {listText rest}"

/-- The most names of a face that its words give. -/
def namesMax : Nat := 3

/-- The names of `f`, at most `namesMax`; empty without one. -/
def FacePart.nameText (f : FacePart) : String :=
  let names := f.tags.toList
  let shown := names.take namesMax
  listText (if names.length > shown.length then shown ++ ["others"] else shown)

/-- The kind of the surface of `f`. -/
def FacePart.kindText (f : FacePart) : String := if f.surface.isEmpty then "face" else f.surface

/-- The part `p` in words: `bore (cylinder)`, `plane`, `edge between bore and top`; in a part of
several bodies with its body, `bore (cylinder) of the body "lid"`. -/
def Shape.partName (s : Shape) (p : Part) : String :=
  let own := match p with
  | .face i =>
    let f := s.faces.getD i {}
    if f.tags.isEmpty then f.kindText else
    if f.surface.isEmpty then f.nameText else s!"{f.nameText} ({f.surface})"
  | .edge e =>
    let short (i : Nat) : String :=
      let f := s.faces.getD i {}
      if f.tags.isEmpty then f.kindText else f.nameText
    match (s.edgeParts.getD e {}).faces.toList with
    | [] => "edge"
    | [a] => s!"edge of {short a}"
    | fs => s!"edge between {listText (fs.map short)}"
  match (s.bodyOf? p).bind (s.bodies[·]?) with
  | some b => s!"{own} of the body \"{b.shown}\""
  | none => own

namespace Pane

/-- What the selection reads of the scene shown. -/
def facts? (p : Pane) : Option SceneFacts := do
  guard (!p.outOfDate)
  let sc ← p.shownScene?
  let hash := sc.scene.sceneHash
  return { id := sc.id, version := sc.version, decl := sc.decl, shape := sc.scene,
           text := if sc.version == p.version then p.text else "",
           links? := p.links.filter fun l => !l.sceneHash.isEmpty && l.sceneHash == hash,
           linksDue := p.wantLinks && (p.failure? (.links sc.version sc.decl hash)).isNone }

/-- A visible tagged face that one local piece made, when it made just that face. The piece
and the line containing it must both be unique. -/
private def faceSource? (p : Pane) (gen : Nat × Nat) (i : Nat) : Option FaceSource := do
  let sc ← p.shownScene?
  guard (sc.version == p.version && sc.scene.coming == 0 && sc.scene.faceShown i)
  let f ← sc.scene.faces[i]?
  guard (!f.tags.isEmpty && f.tags.all (!·.isEmpty))
  let l ← p.shownLinks?
  guard (l.faces.size == sc.scene.faces.size && l.made[i]? == some 1)
  let #[j] := l.makers i | none
  let part ← l.parts[j]?
  guard (part.module?.isNone && !part.key.isEmpty)
  let span ← part.range?
  guard (span.1.1 == span.2.1 && span.1.2 < span.2.2)
  guard ((l.piecesOn span).size == 1 && (l.parts.filter (·.key == part.key)).size == 1)
  guard (((Array.range l.faces.size).filter fun k => (l.makers k).contains j).size == 1)
  let lines := p.text.splitOn "\n"
  let line ← lines[span.1.1]?
  guard (span.2.2 ≤ line.length && lines.count line == 1)
  -- A change outside the maker can turn a cut into a boss. Check the oriented triangles
  -- of this face only. Give up on a large face, a missing vertex or any difference.
  guard (f.triCount > 0 && f.triCount ≤ 4096)
  let mut corners := #[]
  for k in [3 * f.firstTri : 3 * (f.firstTri + f.triCount)] do
    let idx ← sc.scene.tris[k]?
    guard (6 * idx.toNat + 2 < sc.scene.verts.size)
    let v := Pick.vert sc.scene idx
    corners := corners.push (v.x.toBits, v.y.toBits, v.z.toBits)
  return { gen, decl := sc.decl, body := sc.scene.bodyName f, tags := f.names,
           surface := f.surface, key := part.key, span, line, corners }

/-- At an ordinary edit, keep only the source of a single directly picked face, if unique.
A second edit before the answer cancels the request. -/
def seekAfter? (p : Pane) (gen : Nat × Nat) : Option FaceSource := do
  if p.dueGen == some gen then return ← p.seek?
  let (uid, n) ← p.srcGen
  guard (gen == (uid, n + 1) && !p.sel.ofRow && p.sel.linked)
  guard (p.sel.version == p.version && p.shownScene?.any (·.id == p.sel.scene))
  let #[.face i] := p.sel.shown | none
  p.faceSource? gen i

/-- Only try to restore a pick across a change of digits elsewhere. A change of operation
outside the maker can give its result another use. Even a change of a number has to pass
the checks on the new scene and source. -/
def afterSourceEdit (p : Pane) (text : String) : Pane := Id.run do
  let some x := p.seek? | return p
  let some c := Change.between p.text text | return p
  let digits (s : String) (stop : Nat × Nat) : Bool :=
    let line := (s.splitOn "\n").getD c.start.1 ""
    let delta := ((line.take stop.2).drop c.start.2).toString
    stop.1 == c.start.1 && !delta.isEmpty && delta.all Char.isDigit
  if c.start.1 != x.span.1.1 && digits p.text c.oldStop && digits text c.newStop then
    return p
  return { p with seek? := none, sel := { note := lostText 1 0 } }

/-- Pick afresh by an unchanged source, with no fallback to the place of a face or its name. -/
def findSource? (p : Pane) (x : FaceSource) : Option Part := do
  guard (p.srcGen == some x.gen)
  let l ← p.shownLinks?
  let j ← l.parts.findIdx? (·.key == x.key)
  let i ← (Array.range l.faces.size).find? fun k => (l.makers k).contains j
  guard ((← p.faceSource? x.gen i) == x)
  return .face i

/-- The place of the source at the line `l` (0-based), in words: in the CAD layout the feature whose
definition it is in, `split1`, and else its line. -/
def placeOf (p : Pane) (l : Nat) : String :=
  let feature? := if !p.inLayout then none else
    (p.parts.of? p.version).bind fun fs => fs.features.find? fun f =>
      f.span.start.line ≤ l && l ≤ f.span.stop.line
  match feature? with
  | some f => Ideil.Term.Screen.safeText f.name
  | none => s!"line {l + 1}"

/-- Where the source is that made the parts `ps`, in words; empty while that is not known. -/
def sourceText (p : Pane) (sh : Shape) (ps : Array Part) : String := Id.run do
  let some l := p.shownLinks? | return ""
  let mut places : Array String := #[]
  for q in ps do
    for i in l.sources sh q do
      let some part := l.parts[i]? | continue
      let t := match part.module?, part.range? with
        | some m, _ => s!"module {Ideil.Term.Screen.safeText m.toString}"
        | none, some r => p.placeOf r.1.1
        | none, none => "a place with no range"
      unless places.contains t do places := places.push t
  let two : Bool := match ps with
    | #[q] => (l.sources sh q).size > 1
    | _ => false
  if places.isEmpty then return ""
  let shown := places.toList.take 4
  let text := listText (if places.size > 4 then shown ++ ["more"] else shown)
  -- (several pieces of the text of one feature are one place)
  let two := two && !(p.inLayout && places.size == 1)
  return if two then s!", made by {(l.sources sh ps[0]!).size} pieces of source: {text}"
    else s!", made by {text}"

/-- What the view's status says while a part is pointed at or selected, or when a selection was
given up; `none` without any of these. -/
def partText? (p : Pane) : Option String := do
  let sc ← p.shownScene?
  let sel := p.sel
  let sh := sc.scene
  let selected :=
    if sel.waits sc.id then "Looking for the selected part in the new solid" else
    match sel.shown with
    | #[] => ""
    | #[q] => s!"Selected: {sh.partName q}{p.sourceText sh sel.shown}"
    | qs =>
      let names := (qs.toList.take 3).map sh.partName
      let names := if qs.size > 3 then names ++ ["more"] else names
      s!"Selected {qs.size} parts: {"; ".intercalate names}{p.sourceText sh qs}"
  let pointed := match sel.pointed with
    | some q => if sel.shown.contains q then "" else s!"Pointing at: {sh.partName q}"
    | none => ""
  let cut := if p.gpuShown?.any (·.marksCut) then " Not all marked parts are shown." else ""
  match [sel.note, selected, pointed].filter (!·.isEmpty) with
  | [] => none
  | ts => some (". ".intercalate ts ++ "." ++ cut)

/-- The box of the parts selected, `none` without one that has points. -/
def selectionBox? (p : Pane) : Option Box := do
  let sh := (← p.shownScene?).scene
  let boxes := p.sel.shown.flatMap fun
    | .face i =>
      let f := sh.faces.getD i {}
      (Array.range f.triCount).flatMap fun k =>
        if 3 * (f.firstTri + k) + 2 ≥ sh.tris.size then #[] else
        let (a, b, c) := Pick.corners sh (f.firstTri + k)
        #[a, b, c]
    | .edge e =>
      let pts := sh.edges.getD e .empty
      (Array.range (pts.size / 3)).map (Pick.point pts)
  let first ← boxes[0]?
  return boxes.foldl (fun b q => Pick.join b ⟨q, q⟩) ⟨first, first⟩

end Pane

end Ideil.UI.Cad
