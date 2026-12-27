/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
/-!
# The camera of a CAD view

The camera of a CAD view (`Ideil.UI.Cad.Camera`) says from where a solid is seen: a point it looks
at (`target`), the direction it looks along (`dir`), the direction that is up on the screen
(`up`, at a right angle to `dir`) and how much of the scene it shows (`half`, half the side of
the square it shows, in the units of the scene). It is orthographic: every line of sight is
parallel to `dir`, so the size of a thing on screen does not depend on its distance.

The camera is pure data with no knowledge of how a view draws: a picture of the CAD worker, the
lines of a scene's edges and, later, triangles all take their place on screen from it. A point
`p` of the scene is at `(p - target) · right / half` across and `(p - target) · up / half` up
from the centre of the view's square, each from `-1` to `1` inside it (`project`), with
`right = dir × up`: looking along `dir` with `up` up, `right` is on the right.

The standard views look at the scene with `z` up, as leancad's pictures do:

* front: along `+y` (`x` to the right);
* top: along `-z` (`x` to the right, `y` up);
* right: along `-x` (`y` to the right);
* back: along `-y` (`x` to the left);
* left: along `+x` (`y` to the left);
* bottom: along `+z` (`x` to the right, `y` down);
* isometric: along `(-1, 1, -1)`, from the front, the right and above.

`fit` frames a box: the target is its centre, and `half` is just large enough that the box's
outline seen along `dir` lies inside the square, with a small margin.

The camera has vector and box types of its own (`Vec3`, `Box`) and imports nothing: the state of
the editor, which the engine's programs also link, never brings in a module of the CAD view
library (`docs/design/bundled-libraries.md`, "Two copies in one process").

## Main definitions

* `Ideil.UI.Cad.Vec3`, `Ideil.UI.Cad.Box`: a point or direction, and a box, in the scene's units.
* `Ideil.UI.Cad.Camera`: the camera; `Camera.right`, `Camera.project`.
* `Ideil.UI.Cad.Camera.ray`, `Ideil.UI.Cad.Camera.depth`: the line of sight at a place of the view.
* `Ideil.UI.Cad.Camera.orbit`, `Ideil.UI.Cad.Camera.pan`, `Ideil.UI.Cad.Camera.zoomAt`: motion.
* `Ideil.UI.Cad.StdView`, `Ideil.UI.Cad.Camera.standard`: the standard views.
* `Ideil.UI.Cad.Camera.fit`: a camera that frames a box.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- A point or a direction in the units of a scene. -/
structure Vec3 where
  /-- The first coordinate. -/
  x : Float
  /-- The second coordinate. -/
  y : Float
  /-- The third coordinate. -/
  z : Float
  deriving Repr, Inhabited

/-- A box with sides parallel to the axes. -/
structure Box where
  /-- The smallest coordinate on each axis. -/
  lo : Vec3 := ⟨0, 0, 0⟩
  /-- The largest coordinate on each axis. -/
  hi : Vec3 := ⟨0, 0, 0⟩
  deriving Repr, Inhabited

/-! ## Vectors -/

namespace V

/-- The sum `a + b`. -/
def add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- The difference `a - b`. -/
def sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- `a` times the number `k`. -/
def smul (k : Float) (a : Vec3) : Vec3 := ⟨k * a.x, k * a.y, k * a.z⟩

/-- The dot product `a · b`. -/
def dot (a b : Vec3) : Float := a.x * b.x + a.y * b.y + a.z * b.z

/-- The cross product `a × b`. -/
def cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- The length of `a`. -/
def norm (a : Vec3) : Float := Float.sqrt (dot a a)

/-- `a` divided by its length; `a` itself when its length is `0` or not a finite number. -/
def unit (a : Vec3) : Vec3 :=
  let n := norm a
  if n > 0 && !n.isInf && !n.isNaN then smul (1 / n) a else a

/-- `a` turned by `t` radians about the unit vector `k`, counter-clockwise seen against `k`. -/
def rotate (k : Vec3) (t : Float) (a : Vec3) : Vec3 :=
  let (c, s) := (t.cos, t.sin)
  add (add (smul c a) (smul s (cross k a))) (smul (dot k a * (1 - c)) k)

/-- True if the three numbers of `a` are equal to those of `b`. -/
def same (a b : Vec3) : Bool := a.x == b.x && a.y == b.y && a.z == b.z

end V

/-! ## The camera -/

/-- A line of sight. -/
structure Ray where
  /-- A point of it, on the plane through the camera's target. -/
  origin : Vec3
  /-- Its direction, away from the viewer; a unit vector. -/
  dir : Vec3
  deriving Repr, Inhabited

/-- An orthographic camera (see the module docstring). `dir` and `up` are unit vectors at a right
angle to each other; `half` is positive. -/
structure Camera where
  /-- The point the camera looks at: the centre of the view. -/
  target : Vec3 := ⟨0, 0, 0⟩
  /-- The direction of the lines of sight, from the eye towards the scene. -/
  dir : Vec3 := ⟨0, 1, 0⟩
  /-- The direction that is up on the screen. -/
  up : Vec3 := ⟨0, 0, 1⟩
  /-- Half the side of the square that the view shows, in the units of the scene. -/
  half : Float := 1
  deriving Repr, Inhabited

instance : BEq Camera where
  beq a b := V.same a.target b.target && V.same a.dir b.dir && V.same a.up b.up && a.half == b.half

namespace Camera

/-- The direction that is to the right on the screen: `dir × up`. -/
def right (c : Camera) : Vec3 := V.unit (V.cross c.dir c.up)

/-- Where `p` is seen: across and up from the centre of the view, in halves of its side, so that
the view's square is `[-1, 1] × [-1, 1]`. -/
def project (c : Camera) (p : Vec3) : Float × Float :=
  let d := V.sub p c.target
  (V.dot d c.right / c.half, V.dot d c.up / c.half)

/-- The line of sight at `(u, v)`, in halves of the view's side as `project` gives them. -/
def ray (c : Camera) (u v : Float) : Ray :=
  let k := c.half
  { origin := V.add c.target (V.add (V.smul (u * k) c.right) (V.smul (v * k) c.up)), dir := c.dir }

/-- How far `p` lies behind the plane through the target, along the line of sight. -/
def depth (c : Camera) (p : Vec3) : Float := V.dot (V.sub p c.target) c.dir

/-- True when each number of `c` is finite and `half` is positive. -/
def valid (c : Camera) : Bool :=
  (V.norm c.target).isFinite && (V.norm c.dir).isFinite && (V.norm c.up).isFinite &&
    c.half.isFinite && c.half > 0

/-- Turn about `pivot`: `dx` radians about the scene's `z` axis, then `dy` about the view's right.
`pivot` stays where it is on the screen, and the scene appears to turn: for positive values its near
side moves right and down. A turn that gives no finite camera leaves `c`. -/
def orbit (c : Camera) (pivot : Vec3) (dx dy : Float) : Camera :=
  if dx == 0 && dy == 0 then c else
  let r := c.right
  -- the camera turns against the scene
  let turn (a : Vec3) : Vec3 := V.rotate ⟨0, 0, 1⟩ (-dx) (V.rotate r (-dy) a)
  let dir := V.unit (turn c.dir)
  let up := turn c.up
  let up := V.unit (V.sub up (V.smul (V.dot up dir) dir))
  let c' := { c with target := V.add pivot (turn (V.sub c.target pivot)), dir, up }
  if c'.valid then c' else c

/-- Move so that what was at `(u, v)` is at `(u + du, v + dv)`. A move that gives no finite camera
leaves `c`. -/
def pan (c : Camera) (du dv : Float) : Camera :=
  let k := c.half
  let c' := { c with
    target := V.sub c.target (V.add (V.smul (du * k) c.right) (V.smul (dv * k) c.up)) }
  if c'.valid then c' else c

/-- Make everything `factor` times as large on the screen; what is at `(u, v)` stays there. A
`factor` that is not positive, or that gives no finite camera, leaves `c`. -/
def zoomAt (c : Camera) (u v factor : Float) : Camera :=
  if !(factor > 0) then c else
  let half := c.half / factor
  let k := c.half - half
  let c' := { c with
    target := V.add c.target (V.add (V.smul (u * k) c.right) (V.smul (v * k) c.up)), half }
  if c'.valid then c' else c

end Camera

/-- The standard views of a CAD view, each with `z` up but the top and the bottom view. -/
inductive StdView where
  /-- Along `+y`, `x` to the right, `z` up. -/
  | front
  /-- Along `-z`, `x` to the right, `y` up. -/
  | top
  /-- Along `-x`, `y` to the right, `z` up. -/
  | right
  /-- Along `(-1, 1, -1)`, with `z` as near to up as the direction allows. -/
  | iso
  /-- Along `-y`, `x` to the left, `z` up. -/
  | back
  /-- Along `+x`, `y` to the left, `z` up. -/
  | left
  /-- Along `+z`, `x` to the right, `y` down. -/
  | bottom
  deriving Repr, BEq, Inhabited

namespace Camera

/-- The camera `c` turned to the standard view `v`; the target and `half` stay. -/
def standard (c : Camera) (v : StdView) : Camera :=
  match v with
  | .front => { c with dir := ⟨0, 1, 0⟩, up := ⟨0, 0, 1⟩ }
  | .top => { c with dir := ⟨0, 0, -1⟩, up := ⟨0, 1, 0⟩ }
  | .right => { c with dir := ⟨-1, 0, 0⟩, up := ⟨0, 0, 1⟩ }
  | .back => { c with dir := ⟨0, -1, 0⟩, up := ⟨0, 0, 1⟩ }
  | .left => { c with dir := ⟨1, 0, 0⟩, up := ⟨0, 0, 1⟩ }
  | .bottom => { c with dir := ⟨0, 0, 1⟩, up := ⟨0, -1, 0⟩ }
  | .iso =>
    let k := 1 / Float.sqrt 3
    let d : Vec3 := ⟨-k, k, -k⟩
    -- `z` less its part along `d`
    { c with dir := d, up := V.unit (V.sub ⟨0, 0, 1⟩ (V.smul (V.dot ⟨0, 0, 1⟩ d) d)) }

/-- How much larger than the outline of a box `fit` makes the square. -/
def fitMargin : Float := 1.05

/-- The eight corners of `b`. -/
def corners (b : Box) : Array Vec3 :=
  #[⟨b.lo.x, b.lo.y, b.lo.z⟩, ⟨b.hi.x, b.lo.y, b.lo.z⟩, ⟨b.lo.x, b.hi.y, b.lo.z⟩,
    ⟨b.hi.x, b.hi.y, b.lo.z⟩, ⟨b.lo.x, b.lo.y, b.hi.z⟩, ⟨b.hi.x, b.lo.y, b.hi.z⟩,
    ⟨b.lo.x, b.hi.y, b.hi.z⟩, ⟨b.hi.x, b.hi.y, b.hi.z⟩]

/-- The centre and projected reach of the box determine the proposed framing.
For a point the current scale stays and the point becomes the target. -/
def frameBox (c : Camera) (b : Box) : Camera :=
  let centre : Vec3 :=
    ⟨(b.lo.x + b.hi.x) / 2, (b.lo.y + b.hi.y) / 2, (b.lo.z + b.hi.z) / 2⟩
  let r := c.right
  let reach := (corners b).foldl (init := 0) fun m p =>
    let d := V.sub p centre
    max m (max (V.dot d r).abs (V.dot d c.up).abs)
  let half := reach * fitMargin
  { c with target := centre, half := if reach == 0 then c.half else half }

/-- Every projected corner of the box is inside the square shown by the camera. -/
def shows (c : Camera) (b : Box) : Bool :=
  (corners b).all fun x =>
    let q := c.project x
    q.1.abs ≤ 1 && q.2.abs ≤ 1

/-- A successful fit has a valid scale and projects every corner inside the square.
Check the actual floating point projection so arithmetic overflow cannot count as a fit. -/
def fit? (c : Camera) (b : Box) : Option Camera :=
  let f := c.frameBox b
  if f.valid && f.shows b then some f else none

/-- Frame the box with `fitMargin`. If it cannot be framed, keep the old camera. -/
def fit (c : Camera) (b : Box) : Camera :=
  (c.fit? b).getD c

end Camera

end Ideil.UI.Cad
