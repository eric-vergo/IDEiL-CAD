/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import LeanKernel
import CadView.Cad.Cast
import CadView.Cad.Mesh
import CadView.Scene.Basic
import CadView.Scene.Decode
import CadView.Cad.Record
import CadView.Cad.Command

/-!
# What the CAD worker evaluates

IDEiL's CAD worker elaborates a user's file with `#cad` set to record its solids without evaluating
them (the option `cad.evaluate`), and evaluates one solid only when a viewport asks for it. It does
so through the three entry points of this module, which it finds by name in the environment of the
file and evaluates with `evalConst` after it has checked that each is declared here with the type it
expects. The worker links neither leancad nor this package: the file's own import of `CadView`
brings them, so the arguments and results of the entry points are of types of Lean's core library:

* `CadView.Cad.View.solids`: the records of the file's `#cad` commands (`CadView.Cad.records`);
* `CadView.Cad.View.scene`: the scene of one solid, in the binary form of `CadView.Scene.encode`;
* `CadView.Cad.View.picture`: the ray-cast picture of one solid as a PNG,
  with its frame and the visibility of each point of the scene.

Each of the last two evaluates the solid of a `#cad` command of the file, or a definition of the
file that is a solid, as `#cad` with its name would (`shapeOf`). Neither evaluates one that `#cad`
refuses to evaluate: a term that `#cad` does not evaluate, for any of the reasons its error gives
(`CadView.Cad.Record.refused?`), gets the words of that error instead of a scene or a picture.

## The scene of a boundary

`CadView.Cad.View.sceneOf` draws the boundary as triangles and polylines, labeled approximate.
The request specifies the number of equal divisions of the longest side of the recipe box.
One division is the requested deviation. A scene with missing faces states no bound and
names the omissions. The box in the scene encloses the drawing.

## The frame of a picture

leancad frames a picture by the box of the recipe (`LeanKernel.Solid.extent`), which can be larger
than the solid. The frame (`CadView.Cad.Cast.frame`) is computed from the same values in the same
way as `LeanKernel.Solid.picture` computes them, as thirteen numbers:

* `right`, `up` and `view` (three numbers each): the directions of the picture's columns, of its
  rows upwards, and of the lines of sight;
* `x` and `y`: the place of the picture's centre along `right` and `up`;
* `half`: half the width of the square picture there, and `step`: the width of one pixel.

The pixel in column `i` and row `j`, counted from the top left from `0`, shows the line of sight
along `view` through the point `right * (x - half + (i + 1/2) * step) + up * (y + half - (j + 1/2) *
step)`.

## Main definitions

* `CadView.Cad.View.sceneOf`: the scene of a boundary.
* `CadView.Cad.Cast.frame`: the frame of a picture.
* `CadView.Cad.View.solids`, `CadView.Cad.View.scene`, `CadView.Cad.View.picture`: the entry points.

## Tags

CAD, scene, polyline, picture, worker
-/

namespace CadView.Cad.View

open Lean LeanKernel

/-- The name filter for both printing and STEP. An empty selection requests the whole part. -/
def exportBody (only : Array String) (name : String) : Bool :=
  only.isEmpty || only.contains name

/-- The scene at absolute deviation `δ`, with a bound when every part has one. -/
def sceneOf (b : Brep) (δ : Float) : Scene := Mesh.sceneOf b δ

/-- The requested absolute deviation. One step across the longest side of the recipe box,
or across one model unit for a boundary whose recipe gives no box. -/
def deviationOf (s : Solid) (divisions : Nat) : Float :=
  let span := match s.extent with
    | none => 1
    | some b =>
      let (x, y, z) := b.lo
      let (u, v, w) := b.hi
      Rat.float (max (u - x) (max (v - y) (w - z)))
  span / divisions.toFloat

/-- Reserve the fixed records and whole grids. Before adaptive refinement, also
check the chord counts and an estimate for the faces they bound. -/
def budget (b : Brep) (divisions : Nat) (δ : Float) : Except String Scene.Caps := do
  let room ← Mesh.remaining b δ
  let surfs := b.surfs.toArray
  let sides := Mesh.faceSides b
  let trimmed := sides.take (sides.length - (b.whole.filter (·.1 < surfs.size)).length)
  let curved := trimmed.filter fun (i, _) => match surfs[i]! with
    | .plane .. => false
    | _ => true
  let mut points := 0
  for edge in b.edges do
    match Mesh.Path.of? edge with
    | .error _ => points := points + Mesh.trailLimit edge
    | .ok p =>
      let mut n := if p.closed then 8 else 1
      for _ in [0:17] do
        if p.chord n ≤ δ / 4 then break
        n := 2 * n
      if n > 65536 then throw Mesh.budgetError
      points := points + n + 1
  let triangles := 2 * points + 32 * divisions * curved.length
  let vertices := 2 * points + 16 * divisions * curved.length
  let _ ← Mesh.spend room vertices triangles points
  return room

/-- Check the proposed resolution without allocating any mesh points. -/
def checkBudget (b : Brep) (divisions : Nat) (δ : Float) : Except String Unit := do
  discard <| budget b divisions δ

/-- The recipe and the boundary of the solid of `r`, or why there is none. -/
def boundaryOf (r : Res Solid) : Except String (Solid × Brep) := do
  let s ← r.mapError toString
  return (s, ← (boundary? s).mapError toString)

/-- The encoded scene of the boundary `b` of the recipe `s` at the requested resolution, or the
reason for refusal. -/
def sceneBytesAt (s : Solid) (b : Brep) (divisions : Nat) : Except String ByteArray := do
  let δ := deviationOf s divisions
  if divisions == 0 || !Mesh.deviationValid δ then throw "invalid requested scene deviation"
  let room ← budget b divisions δ
  let m ← Mesh.tessellateWithin b δ room
  match Scene.encodeChecked (← m.namedScene b s) with
  | .ok bytes => return bytes
  | .error e => throw s!"the scene of this solid is not written: {e.text}"

/-- The encoded scene of the solid of `r` at the requested resolution or the reason for refusal. -/
def sceneBytesOf (r : Res Solid) (divisions : Nat) : Except String ByteArray := do
  let (s, b) ← boundaryOf r
  sceneBytesAt s b divisions

/-- How many steps the drawing of a loft with `pieces` walls and `layers` layers takes along each
wall and each layer, for `divisions` parts of its longest side. At most about a thousand points go
around it, and at most about a quarter of the scene format's vertices are used. -/
def loftSteps (pieces layers divisions : Nat) : Nat :=
  let around := 1024 / max 1 pieces
  let all := (Scene.maxVertices / (4 * max 1 (pieces * layers))).sqrt
  max 1 (min (divisions / 8) (min 32 (min around all)))

/-- The scene of a loft, from leancad's triangles (`LeanKernel.Loft.mesh`): a face for each wall
between matched corners, then the lower and the upper end, and as edges the outlines and the lines
along which matched corners go. The scene states no bound on the drawing. -/
def loftScene (t : Loft) (divisions : Nat) : Scene := Id.run do
  let pieces := (t.spans[0]?.map (·.size)).getD 0
  let steps := loftSteps pieces t.weights.size divisions
  let m := t.mesh steps
  let mut vertices : Array Float := Array.emptyWithCapacity (6 * m.points.size)
  for (p, n) in m.points.zip m.normals do
    vertices := vertices ++ #[p.x, p.y, p.z, n.x, n.y, n.z]
  let mut parts : Array (Array UInt32) := .replicate (pieces + 2) #[]
  for ((a, b, c), i) in m.triangles.zipIdx do
    let part := if i < m.skin then i / (2 * steps) % max 1 pieces
      else if (m.normals[a]?.map (·.z)).getD 0 < 0 then pieces else pieces + 1
    parts := parts.modify part (· ++ #[a.toUInt32, b.toUInt32, c.toUInt32])
  let faces := parts.mapIdx fun i triangles =>
    { id := i.toUInt32, surface := if i < pieces then "loft" else "plane", triangles : Scene.Face }
  let edges := m.lines.mapIdx fun i line =>
    { id := i.toUInt32
      points := line.foldl (fun a p => ((a.push p.x).push p.y).push p.z) .empty : Scene.Edge }
  let s : Scene := { vertices := ⟨vertices⟩, faces, edges, message :=
    "No bound on this drawing is stated; every part is labeled approximate. The lines on the skin \
      are the outlines of the loft and the ways of their matched corners." }
  return { s with box := s.tightBox }

-- The bytes of the scene `s` of a loft.
private def loftEncoded (s : Scene) : Except String ByteArray :=
  (Scene.encodeChecked s).mapError fun e => s!"the scene of this loft is not written: {e.text}"

/-- The encoded scene of the loft of `r` (`loftScene`), or the reason for refusal. -/
def loftBytesOf (r : Res Loft) (divisions : Nat) : Except String ByteArray := do
  let t ← r.mapError (Measure.loftRefused ++ ·.why)
  if divisions == 0 then throw "invalid requested scene deviation"
  loftEncoded (loftScene t divisions)

/-- The scene of a loft with solids, from leancad's triangles (`LeanKernel.Loft.Built.faces`), and
the creases as edges. The faces of the triangles with the same names, all curved or all flat, are
one face with these names (`names`); so without names there is one face with the curved parts of the
surface and one with the flat ones. The scene states no bound on the drawing. -/
def builtScene (m : Net.Mesh) (names : Array (List String) := #[]) : Scene := Id.run do
  let mut vertices : Array Float := Array.emptyWithCapacity (6 * m.points.size)
  for (p, n) in m.points.zip m.normals do
    vertices := vertices ++ #[p.x, p.y, p.z, n.x, n.y, n.z]
  -- each group: whether it is curved, its names, and its triangles
  let mut groups : Array (Bool × List String × Array UInt32) := #[]
  for h : i in [0:m.faces.size] do
    let from_ := m.faces[i].2
    let upTo := (m.faces[i + 1]?.map (·.2)).getD m.triangles.size
    if from_ == upTo then continue
    let curved := from_ < m.skin
    let own := names.getD i []
    let at_ ← match groups.findIdx? fun (c, l, _) => c == curved && l == own with
      | some k => pure k
      | none =>
        groups := groups.push (curved, own, #[])
        pure (groups.size - 1)
    groups := groups.modify at_ fun (c, l, out) => (c, l, Id.run do
      let mut out := out
      for (a, b, c) in m.triangles[from_:upTo] do
        out := ((out.push a.toUInt32).push b.toUInt32).push c.toUInt32
      return out)
  let faces := groups.mapIdx fun i (curved, own, triangles) =>
    { id := i.toUInt32, tags := own.toArray, triangles
      surface := if curved then "loft" else "plane" : Scene.Face }
  let edges := m.lines.mapIdx fun i line =>
    { id := i.toUInt32
      points := line.foldl (fun a p => ((a.push p.x).push p.y).push p.z) .empty : Scene.Edge }
  let s : Scene := { vertices := ⟨vertices⟩, faces, edges, message :=
    "No bound on this drawing is stated; every part is labeled approximate. Parts of the surface \
      with the same name are one face here." }
  return { s with box := s.tightBox }

/-- The scene of the loft with solids `b` (`builtScene`), or the reason for refusal. -/
def builtSceneOf (b : Loft.Built) (divisions : Nat) : Except String Scene := do
  if divisions == 0 then throw "invalid requested scene deviation"
  let (m, names) ← (b.faces (1 / (2 * divisions.toFloat))).mapError Measure.builtRefused
  return builtScene m names

/-- The encoded scene of the loft with solids `b` (`builtSceneOf`), or the reason for refusal. -/
def builtBytesOf (b : Loft.Built) (divisions : Nat) : Except String ByteArray := do
  loftEncoded (← builtSceneOf b divisions)

/-- Make the picture of `r`, with its frame and one mark per point of the supplied
scene. An empty byte array requests a picture without a scene. -/
def pictureOf (r : Res Solid) (way : Array Float) (size : Nat) (scene : ByteArray := .empty) :
    Except String (ByteArray × Array Float × String) := do
  let s ← r.mapError toString
  let #[x, y, z, u, v, w] := way | throw "invalid camera"
  let c ← Cast.make s ⟨x, y, z⟩ ⟨u, v, w⟩ size
  let edges ← if scene.isEmpty then pure #[] else do
    let sc ← (Scene.decode scene).mapError (·.text)
    pure sc.edges
  return (c.png, c.frame, c.marks edges)

/-- The record of the definition `decl` among the records of the file that `env` elaborates, or
the refusal: only the definition of a `#cad` command of that file is evaluated, only when it is
declared with the type that its record names (`solidType`), the type at which it is evaluated,
and only when `#cad` would evaluate it: a term that `#cad` does not evaluate, for any of the
reasons its error gives, is refused with the words of that error (`CadView.Cad.Record.refused?`). -/
def recordOf (env : Environment) (decl : Name) : Except String Record :=
  match (records env).find? (·.decl == decl) with
  | some r =>
    if (env.find? decl).map (·.type) != some r.type then
      .error s!"{decl} is not declared as the solid that its #cad record names"
    else if let some why := r.refused? then .error why
    else .ok r
  | none => .error s!"{decl} is not a solid of a #cad command of this file"

/-- A solid ready to be evaluated: the environment that holds its definition, and its record. -/
structure Opened where
  /-- The environment. -/
  env : Environment
  /-- The record; `Record.refused?` says why the solid is not evaluated. -/
  record : Record
  /-- True when the scan of the definition saw all of it and found nothing that makes a label
  weaker. -/
  clear : Bool := false

/-- The definitions opened last, each with the environment and the name that were asked for. The
reference belongs to the process, as `kept` below. -/
private initialize openedLast : IO.Ref (Array (Environment × Name × Except String Opened)) ←
  IO.mkRef #[]

/-- The most definitions that stay open. -/
def maxOpened : Nat := 16

/-- Opens the definition `decl` of the file as the command `#cad decl` after the last command of
`env` would: it adds a definition with the constant `decl` as its value, and looks through that with
every check of `#cad` (`vet`). The file and its environment stay as they are. The error says why
`decl` has no shape; a refusal of `#cad` to evaluate it is in the record. -/
def openedAs (env : Environment) (opts : Options) (decl : Name) :
    BaseIO (Except String Opened) := do
  if let some (_, _, o) := (← openedLast.get).find? fun (e, d, _) => d == decl && sameEnv e env then
    return o
  let act : MetaM Opened := do
    let some info := env.find? decl | throwError "there is no definition {decl} in this file"
    unless (env.getModuleIdxFor? decl).isNone do
      throwError "{decl} is not a definition of this file"
    unless info.levelParams.isEmpty do throwError "{decl} depends on a universe"
    let e := mkConst decl
    let loft? ← loftKind? info.type
    let bodies? ← bodiesKind? info.type
    let some result ← (match loft? <|> bodies? with
        | some r => pure (some r)
        | none => solidKind? info.type)
      | throwError "{decl} is not one solid or one part of several bodies, so there is no \
          shape to show for it alone"
    let built ← isBuilt info.type
    let n ← temporaryName env (env.mainModule ++ `_cadShown)
    let holds := if loft?.isSome then loftTypeOf result built
      else if bodies?.isSome then bodiesType result else solidType result
    addSolidDecl n holds e
    let budget := cad.scanBudget.get (← getOptions)
    let v ← vet n e budget
    return { env := ← getEnv, clear := v.scan.complete && v.scan.hits.isEmpty
             record := { decl := n, start := 0, stop := 0, result, loft := loft?.isSome, built
                         bodies := bodies?.isSome
                         refused? := v.refused? n budget } }
  let ctx : Core.Context :=
    { fileName := "<cad>", fileMap := default, options := opts, maxRecDepth := 10000
      maxHeartbeats := 0 }
  let o ← match ← (act.run'.toIO ctx { env }).toBaseIO with
    | .ok (o, _) => pure (.ok o)
    | .error e => pure (.error (toString e))
  openedLast.modify fun a => (if a.size ≥ maxOpened then a.extract 1 a.size else a).push
    (env, decl, o)
  return o

/-- The solid `decl` ready to be evaluated: that of a `#cad` command of the file (`recordOf`), or a
definition of the file (`openedAs`). Neither is given when `#cad` would not evaluate it; the error
then has the words of `#cad`'s own. -/
def shapeOf (env : Environment) (opts : Options) (decl : Name) :
    BaseIO (Except String (Environment × Record)) := do
  if (records env).any (·.decl == decl) then return (recordOf env decl).map (env, ·)
  match ← openedAs env opts decl with
  | .error e => return .error e
  | .ok o => return match o.record.refused? with
    | some why => .error why
    | none => .ok (o.env, o.record)

/-- The records of the `#cad` commands of the file that `env` elaborates, in order: for each, the
definition that holds its term, the offsets of the term's first byte and one past its last in the
text that Lean reads (the file's text with its line endings made LF), and whether the term is the
result of an operation. -/
def solids (env : Environment) : Array (Name × Nat × Nat × Bool) :=
  (records env).map fun r => (r.decl, r.start, r.stop, r.result)

/-- The boundary that the last request for a scene computed, with all that it was computed from. -/
private structure Kept where
  /-- The environment in which the definition was evaluated. -/
  env : Environment
  /-- The definition. -/
  decl : Name
  /-- The recipe and its boundary, or why there is none. -/
  value : Except String (Solid × Brep)

/-- The last boundary, for the next request about the same solid at another resolution. The
reference belongs to the process and not to an import: an environment that held a reference to its
own would never be freed. -/
private initialize kept : IO.Ref (Option Kept) ← IO.mkRef none

/-- The recipe and the boundary of the solid `decl` with the record `r` (`shapeOf`), or why there is
none. They stay for the next request (`kept`): a request for the same definition of the same
environment gets what it would compute. -/
def boundaryIn (env : Environment) (opts : Options) (decl : Name) (within : Environment)
    (r : Record) : BaseIO (Except String (Solid × Brep)) := do
  if let some k ← kept.get then
    if opts == {} && k.decl == decl && sameEnv k.env env then return k.value
  -- (the boundary before is not needed while this one is computed)
  kept.set none
  let value := (evalWith within opts r.decl r.result boundaryOf).bind id
  if opts == {} then kept.set (some { env, decl, value })
  return value

/-- The scene of the solid `decl` (`shapeOf`, `sceneBytesOf`), or
why there is none. The boundary stays for the next request (`boundaryIn`). -/
def scene (env : Environment) (opts : Options) (decl : Name) (divisions : Nat) :
    BaseIO (Except String ByteArray) := do
  let (within, r) ← match ← shapeOf env opts decl with
    | .error e => return .error e
    | .ok x => pure x
  if r.loft then return do
    let out ← if r.built then evalBuilt within opts r.decl r.result (builtBytesOf · divisions)
      else evalLoft within opts r.decl r.result (loftBytesOf · divisions)
    out
  let value ← boundaryIn env opts decl within r
  return do
    let (s, b) ← value
    sceneBytesAt s b divisions

/-- Draw the solid `decl` (`shapeOf`) with the camera axes, pixel count
and scene bytes of the worker request. -/
def picture (env : Environment) (opts : Options) (decl : Name) (way : Array Float) (size : Nat)
    (scene : ByteArray) : BaseIO (Except String (ByteArray × Array Float × String)) := do
  match ← shapeOf env opts decl with
  | .error e => return .error e
  | .ok (within, r) => return do
    if r.loft then throw "there is no ray-cast picture of a loft: its triangles are the drawing"
    let out ← evalWith within opts r.decl r.result fun s => pictureOf s way size scene
    out

end CadView.Cad.View
