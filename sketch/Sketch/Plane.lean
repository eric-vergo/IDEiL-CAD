/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.Planes

/-!
# The plane that a sketch lies in

A sketch is drawn in two coordinates, and its plane says where they are in space: `(x, y)` is at
`o + x i + y j` for the frame of `o`, `i`, `j` and `k` (`LeanKernel.FaceFrame`), and `k` is the side
that an extrusion goes to.

```lean
sketch (plane := .xz) do …
sketch (plane := .offset .xy 3) do …
sketch (plane := .face slab (.face "slab.top")) do …
sketch (plane := .turned (.face slab (.face "slab.top"))) do …
```

A plane on a face is found from the part when it is asked for, so it moves with the face when the
part changes. It keeps the part and its boundary, from which the sketch takes edges
(`Sketch.Build.edgeOf`).

## Main definitions

* `Sketch.Site`: a plane that was found.
* `Sketch.Plane`: a plane as it is written.
* `Sketch.Plane.Part`: what a plane can lie on.
* `Sketch.Plane.xy`, `Sketch.Plane.xz`, `Sketch.Plane.yz`, `Sketch.Plane.offset`,
  `Sketch.Plane.turned`, `Sketch.Plane.face`.
-/

namespace Sketch

open LeanKernel

/-- A plane that was found. -/
structure Site where
  /-- Its origin, its two directions and its normal. -/
  frame : FaceFrame
  /-- How exactly the frame is known: that of the boundary that it was read from. -/
  exactness : Exactness := .exact
  /-- The part that the plane lies on, with its boundary. -/
  part? : Option (Solid × Brep) := none

/-- The plane that a sketch lies in. It is found when it is asked for, and then kept. -/
structure Plane where
  /-- The plane, or why there is none. -/
  site : Thunk (Res Site)

namespace Plane

/-- The plane of the frame `f`. -/
def ofFrame (f : FaceFrame) : Plane := ⟨.pure (.ok { frame := f })⟩

instance : Coe FaceFrame Plane := ⟨ofFrame⟩

/-- The plane `z = 0`, with x to the right and y up. Its normal is along z. -/
def xy : Plane := ofFrame .xy

/-- The plane `y = 0`, with x to the right and z up. Its normal is against y. -/
def xz : Plane := ofFrame .xz

/-- The plane `x = 0`, with y to the right and z up. Its normal is along x. -/
def yz : Plane := ofFrame .yz

instance : Inhabited Plane := ⟨xy⟩

instance : Repr Plane where
  reprPrec p n := match p.site.get with
    | .ok s => reprPrec s.frame n
    | .error r => s!"no plane: {r.why}"

/-- The plane `p` with its frame changed by `f`. -/
def mapped (p : Plane) (f : FaceFrame → FaceFrame) : Plane :=
  ⟨p.site.map fun r => r.map fun s => { s with frame := f s.frame }⟩

/-- The plane at the distance `d` from `p`, on the side of its normal, or on the other side where
`d` is below zero. -/
def offset (p : Plane) (d : Surd) : Plane := p.mapped (·.offset d)

/-- The plane `p` with its directions turned by `n` quarter turns about its origin, against the
clock as seen from the side of its normal. -/
def turned (p : Plane) (n : Int := 1) : Plane := p.mapped (·.turned n)

/-- What has flat faces to lie on: a solid, or the result of a part. -/
class Part (α : Type) where
  /-- The solid, or why there is none. -/
  solid : α → Res Solid

instance : Part Solid := ⟨.ok⟩

instance : Part (Res Solid) := ⟨id⟩

/-- The plane of the flat face `pick` of `part`. Its origin is the point of the plane nearest to the
origin of space, its normal points out of the part, and its first direction is level, or along x
for a face square to z (`LeanKernel.Solid.faceFrame`). -/
def face {α : Type} [Part α] (part : α) (pick : FacePick) : Plane := ⟨.mk fun _ => do
  let s ← Part.solid part
  let frame ← s.faceFrame pick
  let b ← Brep.make s
  return { frame, exactness := b.exactness, part? := some (s, b) }⟩

/-- The plane that was found, or the refusal. -/
def found (p : Plane) : Res Site := p.site.get

end Plane

end Sketch
