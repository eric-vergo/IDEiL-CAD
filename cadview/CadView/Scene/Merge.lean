/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Format
import Std.Data.HashMap

/-!
# The bodies that a reader has

A writer leaves out the geometry of each body that its reader already has
(`CadView.Scene.BodyState.kept`), so that after an edit only the bodies that changed are drawn and
sent. The reader puts the others back from its last scene with `CadView.Scene.merge`. The two tell
a body by the key of its recipe (`CadView.Scene.Body.key`).

## Main definitions

* `CadView.Scene.held`: the keys that a reader tells the writer.
* `CadView.Scene.join`: one scene from those of the bodies.
* `CadView.Scene.merge`: the whole scene from the last one and an answer.
* `CadView.Scene.waiting`: how many bodies are still to come.
-/

namespace CadView.Scene

/-- What the writer answers in place of a scene while it does not know yet which bodies the part
has. The view asks again. -/
def workingText : String := "the bodies of this part are still being worked out"

/-- The key of a body whose recipe the writer does not tell apart: it is drawn each time. -/
def noKey : UInt64 × UInt64 := (0, 0)

/-- The keys of the bodies whose geometry `s` has at `divisions` or finer. -/
def held (s : Scene) (divisions : Nat) : Array (UInt64 × UInt64) :=
  s.bodies.filterMap fun b =>
    if b.state == .drawn && b.divisions.toNat ≥ divisions && b.key != noKey then some b.key
    else none

/-- The number of bodies of `s` that a later scene has. -/
def waiting (s : Scene) : Nat := (s.bodies.filter (·.state == .pending)).size

/-- The deviation of a scene of `bodies`: the largest of those drawn, `0` when one states none. -/
def bound (bodies : Array Body) : Float :=
  let drawn := bodies.filter (·.state == .drawn)
  if drawn.any fun b => b.deviation == 0 then 0
  else drawn.foldl (fun m b => max m b.deviation) 0

/-- Where the runs of a body of a scene start. -/
private structure Starts where
  /-- Its first vertex. -/
  vertex : Nat := 0
  /-- Its first face. -/
  face : Nat := 0
  /-- Its first edge. -/
  edge : Nat := 0
  deriving Inhabited

-- The starts of the bodies of `s`, in order.
private def starts (s : Scene) : Array Starts := Id.run do
  let mut at_ : Starts := {}
  let mut out := Array.emptyWithCapacity s.bodies.size
  for b in s.bodies do
    out := out.push at_
    at_ := ⟨at_.vertex + b.vertices, at_.face + b.faces, at_.edge + b.edges⟩
  return out

/-- The scene of the bodies `bodies`, the geometry of each given as a scene of its own at the same
place of `parts`, whose places it counts from 0. The counts in `bodies` are those of the parts. -/
def join (bodies : Array Body) (parts : Array Scene) (message : String := "") : Scene := Id.run do
  let mut vertices : FloatArray := .emptyWithCapacity (parts.foldl (· + ·.vertices.size) 0)
  let mut faces : Array Face := #[]
  let mut edges : Array Edge := #[]
  for p in parts do
    let (v, f) := ((vertices.size / 6).toUInt32, faces.size.toUInt32)
    for x in p.vertices do vertices := vertices.push x
    for x in p.faces do
      faces := faces.push { x with id := faces.size.toUInt32, triangles := x.triangles.map (· + v) }
    for x in p.edges do
      edges := edges.push { x with id := edges.size.toUInt32, faces := x.faces.map (· + f) }
  let out : Scene := { vertices, faces, edges, bodies, message, deviation := bound bodies }
  return { out with box := out.tightBox }

/-- The scene `s` with the geometry of each body that it leaves out (`BodyState.kept`) taken from
`last`. A body that `s` could not draw keeps the geometry of its recipe in `last`, if there is one,
with the reason. A body that would take the scene over the caps `caps` is left out, and its message
says so. The scene's box holds what is drawn, and it states a deviation only when each
body drawn does: the largest. It is refused when `s` leaves out a body that `last` does not have. A
scene without bodies is given back as it is. -/
def merge (last : Scene) (s : Scene) (caps : Caps := {}) : Except String Scene := do
  if s.bodies.isEmpty then return s
  let (own, old) := (starts s, starts last)
  let mut places : Std.HashMap (UInt64 × UInt64) Nat := {}
  for h : i in [0:last.bodies.size] do
    let b := last.bodies[i]
    let finer := (places.get? b.key).any fun k => last.bodies[k]!.divisions ≥ b.divisions
    if b.state == .drawn && b.key != noKey && !finer then places := places.insert b.key i
  let mut vertices : FloatArray := .emptyWithCapacity s.vertices.size
  let mut faces : Array Face := #[]
  let mut edges : Array Edge := #[]
  let mut bodies : Array Body := Array.emptyWithCapacity s.bodies.size
  for h : i in [0:s.bodies.size] do
    let b := s.bodies[i]
    let take := match b.state with
      | .kept | .failed => places.get? b.key
      | _ => none
    if b.state == .kept && take.isNone then
      throw s!"the scene leaves out the body {i}, which the view does not have"
    -- the scene that has the geometry, its body there, and where the runs of that start
    let (src, o, at_) := match take with
      | some k => (last, last.bodies[k]!, old[k]!)
      | none => (s, b, own[i]!)
    let (v, f, e) := (vertices.size / 6, faces.size, edges.size)
    if v + o.vertices > caps.vertices || f + o.faces > caps.faces || e + o.edges > caps.edges then
      bodies := bodies.push { b with
        state := .failed, vertices := 0, faces := 0, edges := 0, deviation := 0
        message := "left out: the picture of all bodies together is too large" }
      continue
    let shift (first now : Nat) (x : UInt32) : UInt32 := (x.toNat - first + now).toUInt32
    for k in [6 * at_.vertex:6 * (at_.vertex + o.vertices)] do
      vertices := vertices.push (src.vertices.get! k)
    for k in [at_.face:at_.face + o.faces] do
      let x := src.faces[k]!
      faces := faces.push
        { x with id := faces.size.toUInt32, triangles := x.triangles.map (shift at_.vertex v) }
    for k in [at_.edge:at_.edge + o.edges] do
      let x := src.edges[k]!
      edges := edges.push
        { x with id := edges.size.toUInt32, faces := x.faces.map (shift at_.face f) }
    let message := if b.state == .kept then o.message else b.message
    bodies := bodies.push { o with name := b.name, color := b.color, message }
  let out : Scene :=
    { vertices, faces, edges, bodies, deviation := bound bodies, message := s.message }
  return { out with box := out.tightBox }

end CadView.Scene
