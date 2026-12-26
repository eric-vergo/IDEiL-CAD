/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadOps
import Ideil.Core.CadPicks
import Ideil.Core.CadPickTerm
import Ideil.UI.CadBodies
import Ideil.UI.CadWords
import Ideil.UI.Form.Basic

/-!
# A click on an edge or a face, as a thing picked

What a form keeps of a part of the scene. For edges and faces it is the pick that the CAD worker
gives for it (`Ideil.Core.Cad.PartPicks`): the form never makes a pick from the names that a face
shows, since only leancad knows whether they tell one edge from another. An edge that no pick means
alone is not taken, and the form has leancad's sentence for it.

One click takes more than one edge in these ways. An edge is taken with those that run on smoothly
from it, since a round goes along them too. A face stands for all its edges. And the form offers
all edges between the two features that made the faces beside the last edge.

## Main definitions

* `Ideil.UI.FormPick.pickedOf`: a part of the scene as a thing picked, by its names alone.
* `Ideil.UI.FormPick.edge`, `Ideil.UI.FormPick.around`, `Ideil.UI.FormPick.face`: with their picks.
* `Ideil.UI.FormPick.toggled`: the edges of a field after a click.
* `Ideil.UI.FormPick.between?`: the edges that are offered.
* `Ideil.UI.FormPick.resolved`: a pick of the document, told in the scene.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI.FormPick

open Ideil.Core.Cad (PartPicks PickTerm pickTermsOf? featureOfName plainNames)
open Form (Picked)

/-- The first name of a face for a user, or the kind of its surface. -/
private def faceWord (f : Cad.FacePart) : String := f.names[0]?.getD f.kindText

/-- The part `part` of the scene `sc` of the definition `decl` as a thing of the kind `kind`, or why
it is none. -/
partial def pickedOf (sc : Cad.SceneFacts) (decl : String) (kind : Form.PickKind)
    (part : Cad.Part) :
    Except String Form.Picked := do
  let ref? := sc.refOf part
  let word := match part with | .face _ => "a face" | .edge _ => "an edge"
  match kind, part with
  | .edges, .edge e =>
    let own := (sc.shape.edgeParts.getD e {}).faces
    let faces := own.map (sc.shape.faces.getD · {})
    let all := sc.shape.edgesBetween own
    let place := ((all.findIdx? (· == e)).getD 0, max 1 all.size)
    let label := " – ".intercalate (faces.map faceWord).toList
    let label := if faces.isEmpty then "edge" else
      if place.2 > 1 then s!"{label} ({place.1 + 1} of {place.2})" else label
    return { kind, names := faces.map (·.names), place, label, decl, ref? }
  | .faces, .face i | .plane, .face i =>
    let f := sc.shape.faces.getD i {}
    if kind == .plane && f.surface != "plane" then
      throw s!"This face is not flat: it is a {f.kindText}."
    let place := match sc.shape.faceRef? #[] i with | some r => r.tagPlace | none => (0, 1)
    let label := if place.2 > 1 then s!"{faceWord f} ({place.1 + 1} of {place.2})" else faceWord f
    return { kind, names := #[f.names], place, label, decl, ref? }
  | .along, .edge _ | .place, .edge _ =>
    let p ← pickedOf sc decl .edges part
    if p.place.2 > 1 then
      throw s!"The part has {p.place.2} edges between these faces, so the source cannot tell \
        this one."
    if p.names.size != 2 || p.names.any (·.isEmpty) then
      throw "A face at this edge has no name, so the source cannot tell the edge."
    return { p with kind, read := if kind == .along then "edgeAxis" else "edgeFrame" }
  | .along, .face i | .place, .face i =>
    let p ← pickedOf sc decl .faces part
    let f := sc.shape.faces.getD i {}
    let flat := f.surface == "plane"
    if kind == .place && !flat then
      throw s!"This face is not flat: it is a {f.kindText}. Click its round edge, or a flat face."
    if f.surface == "sphere" then throw "A ball has no axis of its own."
    if p.names.any (·.isEmpty) then
      throw "This face has no name, so the source cannot tell it."
    if p.place.2 > 1 then
      throw s!"The part has {p.place.2} faces called {faceWord f}, so the source cannot tell \
        this one."
    return { p with kind, read := if flat then "faceFrame" else "faceAxis" }
  | .feature, .face i =>
    -- a face of a feature is named `feature.face`
    let name := (((sc.shape.faces.getD i {}).names[0]?).map fun t =>
      ".".intercalate (t.splitOn ".").dropLast).getD ""
    return Form.named kind (if name.isEmpty then decl else name)
  | .feature, .edge _ => return Form.named kind decl
  | .body, _ =>
    let some b := (sc.shape.bodyOf? part).bind (sc.shape.bodies[·]?)
      | throw "This part is one solid, so it has no bodies to pick."
    return { Form.named kind b.name with label := b.name, decl }
  | _, _ => throw s!"This is {word}. The field takes {kind.word 2} {kind.where_}."

/-! ### With the picks of the CAD worker -/

/-- A scene with what a click on its parts can write. -/
structure Named where
  /-- The scene. -/
  sc : Cad.SceneFacts
  /-- The picks. -/
  picks : PartPicks
  /-- The name of the solid in the document. -/
  decl : String
  /-- The bodies that count, by name; none for all of them. -/
  bodies : Array String := #[]

namespace Named

/-- True when the body of the part `p` counts. -/
def counts (x : Named) (p : Cad.Part) : Bool :=
  x.bodies.isEmpty || match (x.sc.shape.bodyOf? p).bind (x.sc.shape.bodies[·]?) with
    | some b => x.bodies.contains b.name
    | none => true

/-- The references to the edges `es`. -/
def refs (x : Named) (es : Array Nat) : Array Cad.PartRef := es.filterMap (x.sc.refOf <| .edge ·)

/-- The parts of the scene that `p` stands for. -/
def covers (x : Named) (p : Picked) : Array Cad.Part :=
  (p.ref?.toArray ++ p.more).filterMap fun r => match x.sc.find none r with
    | .one q => some q
    | _ => none

/-- The pick with the text `text` of the source. -/
def term? (text : String) : Option PickTerm := PickTerm.read? text

end Named

/-- `n` things, `1 edge` or `4 edges`. -/
private def edgesText (n : Nat) : String := if n == 1 then "1 edge" else s!"{n} edges"

/-- The pick of a group of edges with the text `text`, called `label`. -/
def group (x : Named) (text label : String) (es : Array Nat) : Picked :=
  { kind := .edges, names := #[], label, decl := x.decl, text, more := x.refs es, grouped := true }

/-- The edge `e` as a thing picked. An error has the sentence for the form, and the pick that takes
all edges that cannot be told from it, if there is one. -/
def edge (x : Named) (e : Nat) : Except (String × Option Picked) Picked := do
  let way := x.picks.edges.getD e {}
  if way.pick.text.isEmpty then
    let n := way.group.edges.size
    let more? := if way.group.text.isEmpty then none else
      some (group x way.group.text (if n == 2 then "Take both" else s!"Take all {n}")
        way.group.edges)
    -- (the button says that a pick can take all of them)
    let why := (way.pick.why.splitOn "; a pick with (count").headD ""
    throw (s!"This edge cannot be picked: {plainNames why}.", more?)
  let base ← (pickedOf x.sc x.decl .edges (.edge e)).mapError (·, none)
  let label := ((Named.term? way.pick.text).map (·.words)).getD base.label
  let n := way.chain.size
  let label := if n == 0 then label else s!"{label}, with {edgesText n} that run on smoothly"
  return { base with text := way.pick.text, label, more := x.refs way.chain }

/-- All edges of the face `i` as things picked, and the number of those that no pick means alone and
that stay out; or why there is none. A name of the face stands for its edges at once; one that no
name of the face reaches is picked for itself. -/
def around (x : Named) (i : Nat) : Except String (Array Picked × Nat) := do
  let way := x.picks.faces.getD i {}
  let own := (Array.range x.sc.shape.edgeParts.size).filter fun e =>
    (x.sc.shape.edgeParts.getD e {}).faces.contains i
  let mut out := #[]
  let mut held : Array Nat := #[]
  for g in way.around do
    if g.text.isEmpty || g.edges.all held.contains || !g.edges.all own.contains then continue
    let label := ((Named.term? g.text).map (·.words)).getD "all edges of a face"
    out := out.push (group x g.text label g.edges)
    held := held ++ g.edges
  let mut lost := 0
  for e in own do
    if held.contains e then continue
    match edge x e with
    | .ok p => out := out.push p
    | .error _ => lost := lost + 1
  if out.isEmpty then
    let why := if way.pick.why.isEmpty then "" else s!" ({plainNames way.pick.why})"
    throw s!"This is a face, and no name stands for all its edges{why}. Pick its edges one by one."
  return (out, lost)

/-- The face `i` as a thing picked of the kind `kind`, or why not. -/
def face (x : Named) (kind : Form.PickKind) (i : Nat) : Except String Picked := do
  let way := x.picks.faces.getD i {}
  let base ← pickedOf x.sc x.decl kind (.face i)
  if way.pick.text.isEmpty then throw s!"This face cannot be picked: {plainNames way.pick.why}."
  let label := ((Named.term? way.pick.text).map (·.words)).getD base.label
  return { base with text := way.pick.text, label }

/-- The edges `ps` of a field without the edge `e`, which one of them stands for. A group becomes
its other edges, one by one. -/
def without (x : Named) (ps : Array Picked) (k e : Nat) : Array Picked := Id.run do
  let some p := ps[k]? | return ps
  let rest := ps.eraseIdxIfInBounds k
  if !p.grouped then return rest
  -- (the edges that run on smoothly from `e` go with it)
  let mut held := #[Cad.Part.edge e] ++ (x.picks.edges.getD e {}).chain.map .edge
  let mut out := rest
  for q in x.covers p do
    let .edge i := q | continue
    if held.contains q then continue
    if let .ok one := edge x i then
      out := out.push one
      held := held ++ x.covers one
  return out

/-- The edges `ps` of a field after a click on the edge `e`: with it, or without it when it was
there. -/
def toggled (x : Named) (ps : Array Picked) (e : Nat) :
    Except (String × Option Picked) (Array Picked) :=
  match ps.findIdx? fun p => (x.covers p).contains (.edge e) with
  | some k => return without x ps k e
  | none => return ps.push (← edge x e)

/-- The number of edges that `old` had and `new` has no more, but for `e` and those that run on
smoothly from it: a group was split up, and they cannot be picked alone. -/
def lostWith (x : Named) (old new : Array Picked) (e : Nat) : Nat :=
  let gone := #[Cad.Part.edge e] ++ (x.picks.edges.getD e {}).chain.map .edge
  let there := new.flatMap x.covers
  ((old.flatMap x.covers).filter fun q => !there.contains q && !gone.contains q).size

/-- The edges `ps` of a field after a click on the face `i`: with all its edges, or without them
when all were there. The number is that of the edges that stay out (`around`). -/
def toggledAround (x : Named) (ps : Array Picked) (i : Nat) :
    Except String (Array Picked × Nat) := do
  let (new, lost) ← around x i
  let mine := new.flatMap x.covers
  let there := ps.flatMap x.covers
  -- what lies in the face goes, since the new picks stand for it
  let rest := ps.filter fun q => !(x.covers q).all mine.contains
  return if mine.all there.contains then (rest, 0) else (rest ++ new, lost)

/-- The features that made the two faces beside the edge that `text` picks, in their order as
words. -/
private def features? (text : String) : Option (String × String) :=
  match Named.term? text with
  | some (.edge a b ..) =>
    let (f, g) := (featureOfName a, featureOfName b)
    if f.isEmpty || g.isEmpty then none else some (if f ≤ g then (f, g) else (g, f))
  | _ => none

/-- All edges between the features beside the last single edge of `ps`, offered as one button while
some of them are not picked. -/
def between? (x : Named) (ps : Array Picked) : Option Picked := do
  let last ← ps.findRev? fun p => !p.grouped && (features? p.text).isSome
  let (f, g) ← features? last.text
  let all := (Array.range x.picks.edges.size).filter fun e =>
    x.counts (.edge e) && features? (x.picks.edges.getD e {}).pick.text == some (f, g)
  let there := ps.flatMap x.covers
  if all.all fun e => there.contains (.edge e) then none
  let words := if f == g then s!"of {f}" else s!"between {f} and {g}"
  return group x "" s!"All {all.size} edges {words}" all

/-- The edges `ps` of a field with those of the offer `p`. An offer without a pick of its own
(`between?`) gives its edges one by one. -/
def withOffer (x : Named) (ps : Array Picked) (p : Picked) : Array Picked := Id.run do
  let mine := x.covers p
  let mut out := ps
  if !p.text.isEmpty then
    let label := ((Named.term? p.text).map (·.words)).getD p.label
    return (out.filter fun q => !(x.covers q).any mine.contains).push { p with label }
  for q in mine do
    let .edge e := q | continue
    if (out.flatMap x.covers).contains q then continue
    if let .ok one := edge x e then out := out.push one
  return out

/-- True when `a` and `b` pick the same: the two faces of an edge can change places. -/
private def alike : PickTerm → PickTerm → Bool
  | .edge a b n c l, .edge a' b' n' c' l' =>
    n == n' && c == c' && l.size == l'.size && l.all l'.contains &&
      -- (a place along a line counts in a direction that the order of the names gives)
      ((a == a' && b == b') || (n == 0 && a == b' && b == a'))
  | a, b => a == b

/-- The pick `p` of the document told in the scene, so that the picture can mark it. One whose
parts are not there, or not as many as it says, has that in its words. -/
def resolved (x : Named) (p : Picked) : Picked := Id.run do
  let some t := Named.term? p.text | return p
  let lost := { p with ref? := none, more := #[], label := s!"{t.words}: not found in this part" }
  let faces := x.sc.shape.faces
  let has (i : Nat) (n : String) : Bool := (faces.getD i {}).tags.contains n
  match t with
  | .face a .. =>
    let own := (Array.range faces.size).filter fun i => x.counts (.face i) &&
      ((Named.term? (x.picks.faces.getD i {}).pick.text) == some t || has i a)
    match own with
    | #[] => return lost
    | is => return { p with label := t.words, decl := x.decl, ref? := x.sc.refOf (.face is[0]!)
                            more := (is.extract 1 is.size).filterMap (x.sc.refOf <| .face ·) }
  | _ => pure ()
  let all := (Array.range x.picks.edges.size).filter fun e => x.counts (.edge e)
  let one? := all.find? fun e =>
    (Named.term? (x.picks.edges.getD e {}).pick.text).any (alike t)
  if let some e := one? then
    if let .ok q := edge x e then return { q with text := p.text }
  -- the groups that leancad has found for this scene, before the names of the faces
  let groups := x.picks.faces.flatMap (·.around) ++ x.picks.edges.map (·.group)
  let group? := groups.find? fun g => !g.edges.isEmpty && g.edges.all (x.counts <| .edge ·) &&
    (Named.term? g.text).any (alike t)
  if let some g := group? then return group x p.text t.words g.edges
  let beside (e : Nat) : Array Nat := (x.sc.shape.edgeParts.getD e {}).faces
  let (mine, want) := match t with
    | .edge a b 0 count #[] => (all.filter fun e =>
        let fs := beside e
        fs.any fun i => has i a && fs.any fun j => j != i && has j b, count)
    | .around a count => (all.filter fun e => (beside e).any (has · a), count)
    | _ => (#[], 1)
  if mine.isEmpty || mine.size != want then return lost
  return { p with label := t.words, decl := x.decl, ref? := none, more := x.refs mine
                  grouped := true }

/-! ### Edges from the tip of a cone -/

/-- `some true` when each of the edges `ps` runs straight out from one and the same tip of a cone,
`some false` when only some do, or from several tips. -/
def fromTip? (x : Named) (ps : Array Picked) : Option Bool :=
  let tips := (ps.flatMap x.covers).filterMap fun
    | .edge e => some (x.picks.edges.getD e {}).tip?
    | .face _ => none
  if !tips.any (·.isSome) then none else some (tips.all (· == tips[0]!))

/-- The way of a round whose radius grows from the tip, in the field `sets`. -/
def tipWay : String := "tip"

/-- `spec` of a round with the choice of a radius that grows from the tip when `there` holds, and
without it when not. -/
def withTipWay (spec : Form.Spec) (there : Bool) : Form.Spec :=
  if spec.op != "round" then spec else
  let words := ((Core.Cad.Ops.find? "round").bind fun o =>
    (o.fields.find? (·.id == "sets")).bind fun d => match d.kind with
      | .choice os => (os.find? (·.id == tipWay)).map (·.title)
      | _ => none).getD ""
  { spec with fields := spec.fields.map fun d => match d.id, d.kind with
      | "sets", .choice os =>
        let rest := os.filter (·.1 != tipWay)
        { d with kind := .choice (if there then rest.push (tipWay, words) else rest) }
      | _, _ => d }

/-- `spec` of a round with the values `vs`, before the edges are known in a scene: the radius that
grows from the tip is among its choices while it is the one chosen. -/
def beforeScene (spec : Form.Spec) (vs : Form.Values) : Form.Spec :=
  withTipWay spec (vs.choice "sets" == tipWay)

/-! ### The first faces of a chamfer -/

/-- One face beside each of the edges `ps`, such that no edge has two of them: the faces with the
most edges first. None when there is no such choice, or a face has no pick. A chamfer with two sizes
measures the first on them. -/
def firstFaces (x : Named) (ps : Array Picked) : Array Picked := Id.run do
  let edges := (ps.flatMap x.covers).filterMap fun | .edge e => some e | .face _ => none
  let beside (e : Nat) : Array Nat := (x.sc.shape.edgeParts.getD e {}).faces
  let mut left := edges
  let mut out := #[]
  for _ in [0:edges.size] do
    if left.isEmpty then break
    let cands := (left.flatMap beside).filter fun i =>
      -- a face beside an edge that has its face already would be its second
      edges.all fun e => left.contains e || !(beside e).contains i
    let count (i : Nat) : Nat := (left.filter fun e => (beside e).contains i).size
    let some best := cands.foldl (init := none) fun (b : Option Nat) i =>
        if b.all fun j => count j < count i then some i else b
      | return #[]
    let .ok p := face x .faces best | return #[]
    out := out.push p
    left := left.filter fun e => !(beside e).contains best
  return out

end Ideil.UI.FormPick
