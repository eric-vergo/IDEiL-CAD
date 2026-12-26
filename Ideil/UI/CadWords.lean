/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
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
  let sc ← p.shownScene?
  let hash := sc.scene.sceneHash
  return { id := sc.id, version := sc.version, shape := sc.scene,
           text := if sc.version == p.version then p.text else "",
           links? := p.links.filter fun l => !l.sceneHash.isEmpty && l.sceneHash == hash,
           linksDue := p.wantLinks && (p.failure? (.links sc.version sc.decl hash)).isNone }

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
