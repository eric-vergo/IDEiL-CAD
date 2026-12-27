/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadLinks
import Ideil.UI.CadPick

/-!
# The selection of a CAD view

A selected part is kept by what tells it again (`PartRef`), because its place changes when the
solid does. `Shape.find` looks for it in a new scene. When it cannot tell which part it is, the
selection of that part ends, and the view says so.

A face is told again by the piece of source that made it, carried through the change of the text
(`Links.carried?`), or by the names that the recipe gives it, with the kind of its surface and its
place among the faces that share these, and only while as many share them as before. Its direction
and its centre must agree with that place. A face with neither a name nor a known piece is found
only where its centre has not moved.

`Selection.settle` does this once for each scene. While the links of a new scene are not there, the
selection waits: nothing is shown as selected.

## Main definitions

* `Ideil.UI.Cad.PartRef`, `Ideil.UI.Cad.FaceRef`: what tells a part again.
* `Ideil.UI.Cad.Selection`: the parts selected and pointed at.
* `Ideil.UI.Cad.Shape.refOf`, `Ideil.UI.Cad.Shape.find`, `Ideil.UI.Cad.Selection.follow`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- What tells a face again in another scene of the same solid. -/
structure FaceRef where
  /-- The name of its body, in a part of several bodies. -/
  body : String := ""
  /-- Its names, sorted. -/
  tags : Array String := #[]
  /-- The key of the source part that made it (`LinkPart.key`); empty when not known. -/
  home : String := ""
  /-- The kind of its surface. -/
  surface : String := ""
  /-- Its place among the faces with the same three, and how many those were. -/
  place : Nat × Nat := (0, 1)
  /-- The centre of its triangles, for a face with neither a name nor a home. -/
  centre : Vec3 := ⟨0, 0, 0⟩
  /-- The sum of its triangles' directions, each by its area, over the sum of the areas: a unit
  vector for a plane, nearly zero for a full cylinder. -/
  normal : Vec3 := ⟨0, 0, 0⟩
  /-- Its place among the faces with the same names and kind, whatever made them. -/
  tagPlace : Nat × Nat := (0, 1)
  /-- The range of that source part in the document's text of its scene; `none` for one of another
  module, and when it is not known. -/
  range? : Option TextRange := none
  /-- How many pieces have that range (`Links.piecesOn`). -/
  uses : Nat := 0
  deriving Repr, Inhabited

/-- What tells a part again in another scene of the same solid. -/
inductive PartRef where
  /-- A face. -/
  | face (f : FaceRef)
  /-- An edge: the faces that meet in it, its place among the edges between them, how many those
  were, and whether that place was steady. -/
  | edge (faces : Array FaceRef) (nth count : Nat) (steady : Bool)
  deriving Repr, Inhabited

/-- What a reference names in a scene. -/
inductive Found where
  /-- This part. -/
  | one (p : Part)
  /-- No part. -/
  | none
  /-- More than one part fits, so none is taken. -/
  | several (n : Nat)
  deriving Repr, BEq, Inhabited

/-- A press under way in the view, or the place of the last event of a gesture. -/
structure Hold where
  /-- Window points from the left. -/
  x : Float
  /-- Window points from the top. -/
  y : Float
  /-- The point of the scene that a turn leaves where it is. -/
  pivot : Vec3 := ⟨0, 0, 0⟩
  /-- True once the pointer went too far for a click. -/
  moved : Bool := false
  deriving Repr, Inhabited

/-- The marked faces as the picture of the CPU shows them: runs of cells of a square grid over the
view, each cell where a marked face is in front. -/
structure Fill where
  /-- The scene (`SceneData.id`), `0` for none. -/
  scene : Nat := 0
  /-- The camera, its `half` that of the view's square. -/
  camera : Camera := {}
  /-- The marked parts, `true` for a selected one. -/
  marks : Array (Part × Bool) := #[]
  /-- The cells of a side. -/
  cells : Nat := 0
  /-- The runs: `true` for a selected face, the row from the top, the first column, and the column
  after the last. -/
  runs : Array (Bool × Nat × Nat × Nat) := #[]
  deriving Inhabited

/-- The selection of a CAD view. -/
structure Selection where
  /-- The parts selected, in the order they were picked. -/
  picked : Array PartRef := #[]
  /-- What they are in the scene shown; made again for each new scene and for new links. -/
  shown : Array Part := #[]
  /-- The part under the pointer, in the scene shown. -/
  pointed : Option Part := none
  /-- The parts of the source under the text cursor, in the scene shown. -/
  fromText : Array Part := #[]
  /-- What the view says of the selection, in its own words, such as a part it cannot find. -/
  note : String := ""
  /-- The scene (`SceneData.id`) that `shown`, `pointed` and `fromText` count in. -/
  scene : Nat := 0
  /-- The version of the document's text that `picked` speaks of. -/
  version : Nat := 0
  /-- That text. -/
  text : String := ""
  /-- True when `picked` was made with the links of its scene. -/
  linked : Bool := false
  /-- True when the parts were selected by the row of their feature, and not by clicks on them. -/
  ofRow : Bool := false
  /-- The place of the text cursor that `fromText` belongs to. -/
  cursor? : Option (Nat × Nat) := none
  /-- The pointer when it was last over the picture, in window points. -/
  pointer? : Option (Nat × Nat) := none
  /-- The press or gesture under way. -/
  hold : Option Hold := none
  /-- The marked faces over the picture of the CPU. -/
  fill : Fill := {}
  deriving Inhabited

/-! ## Telling a part -/

/-- The centre and the mean direction of the triangles of the face `f`, each triangle by its area.
-/
def Shape.faceMiddle (s : Shape) (f : FacePart) : Vec3 × Vec3 := Id.run do
  let mut area : Float := 0
  let mut centre : Vec3 := ⟨0, 0, 0⟩
  let mut normal : Vec3 := ⟨0, 0, 0⟩
  for t in [f.firstTri:f.firstTri + f.triCount] do
    if 3 * t + 2 ≥ s.tris.size then break
    let (a, b, c) := Pick.corners s t
    let n := V.cross (V.sub b a) (V.sub c a)
    let w := V.norm n
    area := area + w
    centre := V.add centre (V.smul (w / 3) (V.add a (V.add b c)))
    normal := V.add normal n
  if area > 0 then return (V.smul (1 / area) centre, V.smul (1 / area) normal)
  return (centre, normal)

/-- The name of the body of the face `f`, empty in a single solid. -/
def Shape.bodyName (s : Shape) (f : FacePart) : String := (s.bodies[f.body]?.map (·.name)).getD ""

/-- The names of `f` in an order of their own. -/
def FacePart.names (f : FacePart) : Array String := f.tags.qsort (· < ·)

/-- The place of the face `i` among the faces of `s` for which `same` holds, and how many those
are. -/
private def placeOf (s : Shape) (i : Nat) (same : Nat → Bool) : Nat × Nat := Id.run do
  let mut at_ := 0
  let mut n := 0
  for k in [0:s.faces.size] do
    if same k then
      if k < i then at_ := at_ + 1
      n := n + 1
  return (at_, n)

/-- The reference to the face `i`. -/
def Shape.faceRef? (s : Shape) (homes : Array String) (i : Nat) : Option FaceRef := do
  let f ← s.faces[i]?
  let (tags, home, surface) := (f.names, homes.getD i "", f.surface)
  let alike (k : Nat) : Bool := let g := s.faces[k]!
    g.surface == surface && g.body == f.body && g.names == tags
  let (centre, normal) := s.faceMiddle f
  return { body := s.bodyName f, tags, home, surface, centre, normal,
           tagPlace := placeOf s i alike,
           place := placeOf s i fun k => homes.getD k "" == home && alike k }

/-- The places of the edges of `s` between the faces `fs`, in the order of the scene. -/
def Shape.edgesBetween (s : Shape) (fs : Array Nat) : Array Nat :=
  (Array.range s.edgeParts.size).filter fun e =>
    let own := s.edgeParts[e]!.faces
    own.size == fs.size && own.all fs.contains && fs.all own.contains

/-- The reference to `p`, `none` for a place outside `s`. -/
def Shape.refOf (s : Shape) (homes : Array String) (p : Part) : Option PartRef :=
  match p with
  | .face i => (s.faceRef? homes i).map .face
  | .edge e => do
    let part ← s.edgeParts[e]?
    let faces ← part.faces.mapM (s.faceRef? homes)
    let all := s.edgesBetween part.faces
    return .edge faces ((all.findIdx? (· == e)).getD 0) all.size part.steady

/-- True when the directions `a` and `b` of two faces can be those of one face: both point nowhere,
or they point the same way. -/
private def agrees (a b : Vec3) : Bool :=
  let (x, y) := (V.norm a, V.norm b)
  if x < 0.05 || y < 0.05 then x < 0.05 && y < 0.05 else V.dot a b ≥ 0.999 * (x * y)

/-- The face of `s` that `r` names (`Shape.find`). -/
def Shape.findFace (s : Shape) (homes : Array String) (r : FaceRef) : Found :=
  let same := (Array.range s.faces.size).filter fun k =>
    let f := s.faces[k]!
    f.surface == r.surface && f.names == r.tags && s.bodyName f == r.body &&
      homes.getD k "" == r.home
  let size := V.norm (V.sub s.box.hi s.box.lo)
  let far (m : Vec3 × Vec3) : Float := V.norm (V.sub m.1 r.centre)
  if r.tags.isEmpty && r.home.isEmpty then
    -- neither a name nor a piece of source: only a face that stayed where it was
    match same.filter fun k =>
        let m := s.faceMiddle s.faces[k]!
        far m ≤ 1e-6 * size && agrees m.2 r.normal with
    | #[] => .none
    | #[k] => .one (.face k)
    | ks => .several ks.size
  else if same.isEmpty then .none
  else if same.size != r.place.2 then .several same.size
  else match same[r.place.1]? with
    | none => .none
    | some k =>
      if same.size == 1 then .one (.face k) else
      -- the order of the faces is the kernel's: their directions and centres must say the same
      let ms := same.map fun j => (j, s.faceMiddle s.faces[j]!)
      let ms := ms.filter fun (_, m) => agrees m.2 r.normal
      match ms.find? (·.1 == k) with
      | none => .several same.size
      | some (_, m) =>
        if ms.all fun (j, m') => j == k || far m < far m' then .one (.face k)
        else .several ms.size

/-- The part of `s` that `r` names. A face with a name or a home is found by them, its kind and
its place, and only while as many faces share them as before. A face with neither is found only
where its centre has not moved. An unsteady edge is found only when it is the one edge between
its faces. -/
def Shape.find (s : Shape) (homes : Array String) (r : PartRef) : Found :=
  match r with
  | .face f => s.findFace homes f
  | .edge faces nth count steady => Id.run do
    if faces.isEmpty then return .none
    let mut fs := #[]
    for f in faces do
      match s.findFace homes f with
      | .one (.face k) => fs := fs.push k
      | x => return x
    let all := s.edgesBetween fs
    if all.isEmpty then return .none
    if all.size != count then return .several all.size
    if all.size > 1 then
      let sure := steady && all.all fun e => s.edgeParts[e]!.steady
      if !sure then return .several all.size
    return match all[nth]? with
      | some e => .one (.edge e)
      | none => .none

/-! ## The selection from scene to scene -/

/-- What the view knows of the scene that it shows, for the selection. -/
structure SceneFacts where
  /-- `SceneData.id`. -/
  id : Nat
  /-- The version of the document that it shows. -/
  version : Nat
  /-- The solid that it shows. -/
  decl : Lean.Name := .anonymous
  /-- The text of that version, empty when the view has it no more. -/
  text : String
  /-- The geometry. -/
  shape : Shape
  /-- Its links, when they are there. -/
  links? : Option Links := none
  /-- True while the links can still come. -/
  linksDue : Bool := false

/-- The reference to `p` with the piece of source that made each face. -/
def SceneFacts.refOf (sc : SceneFacts) (p : Part) : Option PartRef :=
  match sc.links? with
  | none => sc.shape.refOf #[] p
  | some l =>
    let source (r : FaceRef) (f : Nat) : FaceRef :=
      match (l.faces.getD f #[])[0]?.bind (l.parts[·]?) with
      | some part =>
        if part.module?.isSome then r else
        { r with range? := part.range?, uses :=
            (part.range?.map fun x => (l.piecesOn x).size).getD 0 }
      | none => r
    (sc.shape.refOf l.homes p).map fun
      | .face r => match p with
        | .face i => .face (source r i)
        | .edge _ => .face r
      | .edge rs nth count steady => match p with
        | .edge e =>
          let fs := (sc.shape.edgeParts.getD e {}).faces
          .edge (rs.mapIdx fun k r => source r (fs.getD k 0)) nth count steady
        | .face _ => .edge rs nth count steady

/-- The part of `sc` that `r` names, `c?` being the change of the document's text since `r` was
made. Its piece of source is told first, then its names. -/
def SceneFacts.find (sc : SceneFacts) (c? : Option Change) (r : PartRef) : Found :=
  let homes := (sc.links?.map (·.homes)).getD #[]
  -- the reference by its piece of source under the key that the piece has now
  let bySource (f : FaceRef) : Option FaceRef :=
    if f.home.isEmpty then none else
    match sc.links?, f.range? with
    | some l, some x => (l.carried? c? x f.home f.uses).map fun p => { f with home := p.key }
    -- a piece of another module has the key of its definition
    | some l, none => if l.parts.any fun p => p.key == f.home && p.module?.isSome then some f else
        none
    | none, _ => none
  let byName (f : FaceRef) : FaceRef := { f with home := "", place := f.tagPlace }
  let one : FaceRef → Found := fun f =>
    match bySource f with
    | some f' =>
      match sc.shape.findFace homes f' with
      | .one p => .one p
      | x => if f.tags.isEmpty then x else sc.shape.findFace #[] (byName f)
    | none =>
      if f.home.isEmpty || !f.tags.isEmpty then sc.shape.findFace #[] (byName f) else .none
  match r with
  | .face f => one f
  | .edge faces nth count steady => Id.run do
    let mut fs := #[]
    for f in faces do
      match one f with
      | .one (.face k) => fs := fs.push k
      | x => return x
    -- the faces are known: ask for the edge between them by what they are now
    match fs.mapM (sc.shape.faceRef? #[]) with
    | none => return .none
    | some _ =>
      let all := sc.shape.edgesBetween fs
      if all.isEmpty then return .none
      if all.size != count then return .several all.size
      if all.size > 1 && !(steady && all.all fun e => sc.shape.edgeParts[e]!.steady) then
        return .several all.size
      return match all[nth]? with
        | some e => .one (.edge e)
        | none => .none

/-- What the view says when parts of the selection could not be told after an edit. -/
def lostText (lost kept : Nat) : String :=
  let what := if lost == 1 then (if kept == 0 then "The selected part" else "One selected part")
    else s!"{lost} selected parts"
  let (is_, it) := if lost == 1 then ("is", "it") else ("are", "them")
  s!"{what} could not be told for certain after the edit and {is_} no longer selected. A name \
  in the recipe keeps {it}: .tagged \"bore\""

/-- The selection when the view shows the scene `s`, or when the links of that scene came
(`links?`). `same` is true when `s` is a finer scene of the same solid and text as the scene before,
so that each part keeps its place. The parts are looked for by `Selection.settle`. -/
def Selection.follow (sel : Selection) (_s : Shape) (_links? : Option Links) (same : Bool) :
    Selection :=
  if same then sel else { sel with shown := #[], pointed := none, fromText := #[], cursor? := none }

/-- True when a reference speaks of a piece of source. -/
private def PartRef.sourced : PartRef → Bool
  | .face f => !f.home.isEmpty
  | .edge fs .. => fs.any (!·.home.isEmpty)

/-- The selection in the scene `sc` that the view shows. The parts keep their places in another
scene of the same version. In a scene of another version each is looked for, and the ones that
cannot be told are given up with a sentence. Parts told by their source wait for the links of the
new scene. -/
def Selection.settle (sel : Selection) (sc : SceneFacts) : Selection := Id.run do
  let linked := sc.links?.isSome
  if sel.scene == sc.id && (sel.linked || !linked) then return sel
  -- made again with the pieces of source, once they are known
  let again (sel : Selection) : Selection :=
    let refs := sel.shown.filterMap fun p => (sc.refOf p).map (·, p)
    { sel with picked := refs.map (·.1), shown := refs.map (·.2), linked, cursor? := none }
  if sel.picked.isEmpty then
    return { sel with scene := sc.id, version := sc.version, text := sc.text, linked, shown := #[],
                      cursor? := none }
  if sel.version == sc.version && sel.shown.size == sel.picked.size then
    return { again sel with scene := sc.id, text := sc.text }
  if sel.picked.any (·.sourced) && !linked && sc.linksDue then return sel
  let c? := if sel.text.isEmpty || sc.text.isEmpty then
      -- a text the view has no more: no range holds
      some { start := (0, 0), oldStop := (1 <<< 32, 0), newStop := (1 <<< 32, 0) }
    else Change.between sel.text sc.text
  let shown := sel.picked.filterMap fun r =>
    match sc.find c? r with
    | .one p => some p
    | _ => none
  let lost := sel.picked.size - shown.size
  let note := if lost == 0 then "" else lostText lost shown.size
  return again { sel with scene := sc.id, version := sc.version, text := sc.text, shown, note }

/-- True while parts of the selection wait for the links of a new scene. -/
def Selection.waits (sel : Selection) (id : Nat) : Bool := !sel.picked.isEmpty && sel.scene != id

/-- The part `p` of `sc` alone selected, or with `more` added to the selection or taken from it. -/
def Selection.pick (sel : Selection) (sc : SceneFacts) (p : Part) (more : Bool) : Selection :=
  let base := if more && !sel.waits sc.id then sel else { sel with picked := #[], shown := #[] }
  let base := { base with
    note := "", scene := sc.id, version := sc.version, text := sc.text, linked := sc.links?.isSome
    ofRow := false }
  match base.shown.findIdx? (· == p) with
  | some i => { base with picked := base.picked.eraseIdxIfInBounds i,
                          shown := base.shown.eraseIdxIfInBounds i }
  | none =>
    match sc.refOf p with
    | some r => { base with picked := base.picked.push r, shown := base.shown.push p }
    | none => base

/-- Nothing selected. -/
def Selection.cleared (sel : Selection) : Selection :=
  { sel with picked := #[], shown := #[], note := "", ofRow := false }

end Ideil.UI.Cad
