/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import LeanKernel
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
* `CadView.Cad.View.picture`: leancad's picture of one solid (`LeanKernel.Solid.picture`), a PNG,
  with the frame that says what the place of a pixel means in the space of the solid.

Each of the last two evaluates only a definition that a `#cad` command of the file recorded, and
not one that `#cad` refuses to evaluate: a term that `#cad` does not evaluate, for any of the
reasons its error gives (`CadView.Cad.Record.refused?`), gets the words of that error instead of a
scene or a picture.

## The scene of a boundary

`CadView.Cad.View.sceneOf` draws the boundary as triangles and polylines, labeled approximate.
The request specifies the number of equal divisions of the longest side of the recipe box.
One division is the requested deviation. A scene with missing faces states no bound and
names the omissions. The box in the scene encloses the drawing.

## The frame of a picture

leancad frames a picture by the box of the recipe (`LeanKernel.Solid.extent`), which can be larger
than the solid. The frame (`CadView.Cad.View.frameOf`) is computed from the same values in the same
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
* `CadView.Cad.View.frameOf`: the frame of a picture.
* `CadView.Cad.View.solids`, `CadView.Cad.View.scene`, `CadView.Cad.View.picture`: the entry points.

## Tags

CAD, scene, polyline, picture, worker
-/

namespace CadView.Cad.View

open Lean LeanKernel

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

/-- Estimate whether a drawing can fit the scene format before sampling any curve.
Reserve an allowance proportional to the resolution on curved faces and use each
curve's chord bound for its minimum number of steps. The encoder checks actual sizes. -/
def checkBudget (b : Brep) (divisions : Nat) (δ : Float) : Except String Unit := do
  let reason := "the requested deviation would exceed the scene budget"
  let edges := b.edges.length
  if edges > Scene.maxEdges || b.whole.length > Scene.maxFaces then throw reason
  let faces := Mesh.faceSides b
  if faces.length > Scene.maxFaces then throw reason
  let surfs := b.surfs.toArray
  let curved := faces.filter fun (i, _) => match surfs[i]! with
    | .plane .. => false
    | _ => true
  let mut points := 0
  for edge in b.edges do
    match Mesh.Path.of? edge with
    | .error _ => points := points + 97
    | .ok p =>
      let mut n := if p.closed then 8 else 1
      for _ in [0:17] do
        if p.chord n ≤ δ / 4 then break
        n := 2 * n
      if n > 65536 then throw reason
      points := points + n + 1
  let triangles := 2 * points + 32 * divisions * curved.length
  let vertices := 2 * points + 16 * divisions * curved.length
  let bytes := Scene.headerBytes + Scene.maxMessageBytes + faces.length * Scene.faceMinBytes +
    edges * Scene.edgeMinBytes + points * Scene.pointBytes + vertices * Scene.vertexBytes +
    triangles * Scene.triangleBytes
  if points > Scene.maxPoints || triangles > Scene.maxTriangles || vertices > Scene.maxVertices ||
      bytes > Scene.maxFileBytes then throw reason

/-- The encoded scene of the solid of `r` at the requested resolution or the reason for refusal. -/
def sceneBytesOf (r : Res Solid) (divisions : Nat) : Except String ByteArray := do
  let s ← r.mapError toString
  let b ← (Brep.make s).mapError toString
  let δ := deviationOf s divisions
  if divisions == 0 || !Mesh.deviationValid δ then throw "invalid requested scene deviation"
  checkBudget b divisions δ
  match Scene.encodeChecked (sceneOf b δ) with
  | .ok bytes => return bytes
  | .error e => throw s!"the scene of this solid is not written: {e.text}"

/-- The frame of the picture of `s` along `way` with `size` pixels each way, as thirteen numbers
(see the module docstring), or why there is no picture. -/
def frameOf (s : Solid) (way : P3) (size : Nat) : Except String (Array Float) := do
  let some box := s.extent | throw "a solid that tells no box is not drawn"
  let d := F3.unit (P3.float way)
  let right := F3.unit (d.cross ⟨0, 0, 1⟩)
  let up := right.cross d
  let frame := Draw.Frame.of right up box
  let half := max frame.wide frame.high
  let step := 2 * half / size.real
  return #[right.x, right.y, right.z, up.x, up.y, up.z, d.x, d.y, d.z, frame.x, frame.y, half, step]

/-- leancad's picture of the solid of `r` along `way` with `size` pixels each way, a PNG, with its
frame (`frameOf`), or why there is none. A solid that leancad refuses (`Solid.no`, such as a
block of no thickness or a cut that leaves nothing of it) has no picture, with leancad's reason, as
it has no scene (`sceneBytesOf`). -/
def pictureOf (r : Res Solid) (way : P3) (size : Nat) :
    Except String (ByteArray × Array Float) := do
  let s ← r.mapError toString
  -- the refusal that the scene and `#cad` give for this solid
  if let some why := s.no then throw (toString why)
  let (png, _) ← (s.picture way size).mapError toString
  return (png, ← frameOf s way size)

/-- The record of the definition `decl` among the records of the file that `env` elaborates, or
the refusal: only the definition of a `#cad` command of that file is evaluated, only when it is
declared with the type that its record names (`solidType`), the type at which it is evaluated,
and only when `#cad` would evaluate it: a term that `#cad` does not evaluate, for any of the
reasons its error gives, is refused with the words of that error (`CadView.Cad.Record.refused?`). -/
def recordOf (env : Environment) (decl : Name) : Except String Record :=
  match (records env).find? (·.decl == decl) with
  | some r =>
    if (env.find? decl).map (·.type) != some (solidType r.result) then
      .error s!"{decl} is not declared as the solid that its #cad record names"
    else if let some why := r.refused? then .error why
    else .ok r
  | none => .error s!"{decl} is not a solid of a #cad command of this file"

/-- The records of the `#cad` commands of the file that `env` elaborates, in order: for each, the
definition that holds its term, the offsets of the term's first byte and one past its last in the
text that Lean reads (the file's text with its line endings made LF), and whether the term is the
result of an operation. -/
def solids (env : Environment) : Array (Name × Nat × Nat × Bool) :=
  (records env).map fun r => (r.decl, r.start, r.stop, r.result)

/-- The scene of the solid of the `#cad` command whose definition is `decl` (`sceneBytesOf`), or
why there is none. -/
def scene (env : Environment) (opts : Options) (decl : Name) (divisions : Nat) :
    Except String ByteArray := do
  let r ← recordOf env decl
  let out ← evalWith env opts decl r.result (sceneBytesOf · divisions)
  out

/-- leancad's picture of the solid of the `#cad` command whose definition is `decl`, seen along
`(x, y, z)` with `size` pixels each way, with its frame (`pictureOf`), or why there is none. -/
def picture (env : Environment) (opts : Options) (decl : Name) (x y z : Int) (size : Nat) :
    Except String (ByteArray × Array Float) := do
  let r ← recordOf env decl
  let way := vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)
  let out ← evalWith env opts decl r.result fun s => pictureOf s way size
  out

end CadView.Cad.View
