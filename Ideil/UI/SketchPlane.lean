/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPick
import Ideil.UI.CadSketch

/-!
# The planes of sketches in a CAD view

A sketch lies in a plane, and the picture shows the planes that a form can take: the three base
planes, drawn as squares round the origin with their first and second direction, and the flat faces
of the part. The rule for the frame of a plane is that of leancad (`LeanKernel.FaceFrame`): the
functions here compute the same frame in floating point, for the picture alone.

A plane is written as a term of the sketch language: `.xz`, `.offset .xy 3`,
`.turned (.face slab (.face "slab.top"))`.

## Main definitions

* `Ideil.UI.Cad.BasePlane`: XY, XZ and YZ with their frames.
* `Ideil.UI.Cad.Frame.offset`, `Ideil.UI.Cad.Frame.turned`, `Ideil.UI.Cad.Shape.faceFrame?`.
* `Ideil.UI.Cad.PlaneText`: a plane as text, with `ofText` and `text`.
* `Ideil.UI.Cad.Camera.square`: the camera that looks square at a plane.
* `Ideil.UI.Cad.planeAt?`: the base plane under a line of sight.

## References

* `docs/design/sketcher.md`: the statements of a sketch.
-/

namespace Ideil.UI.Cad

/-! ### Frames -/

/-- A plane through the origin that holds two axes. -/
inductive BasePlane where
  /-- `z = 0`: x to the right, y up, the normal along z. -/
  | xy
  /-- `y = 0`: x to the right, z up, the normal against y. -/
  | xz
  /-- `x = 0`: y to the right, z up, the normal along x. -/
  | yz
  deriving Repr, BEq, Inhabited

namespace BasePlane

/-- The three planes. -/
def all : Array BasePlane := #[.xy, .xz, .yz]

/-- The name that a user sees. -/
def title : BasePlane → String
  | .xy => "XY"
  | .xz => "XZ"
  | .yz => "YZ"

/-- The plane as the sketch language writes it. -/
def text : BasePlane → String
  | .xy => ".xy"
  | .xz => ".xz"
  | .yz => ".yz"

/-- Its frame. -/
def frame : BasePlane → Frame
  | .xy => {}
  | .xz => { i := ⟨1, 0, 0⟩, j := ⟨0, 0, 1⟩, k := ⟨0, -1, 0⟩ }
  | .yz => { i := ⟨0, 1, 0⟩, j := ⟨0, 0, 1⟩, k := ⟨1, 0, 0⟩ }

/-- The names of its two directions. -/
def axes : BasePlane → String × String
  | .xy => ("X", "Y")
  | .xz => ("X", "Z")
  | .yz => ("Y", "Z")

end BasePlane

/-- The frame moved by `d` along its normal. -/
def Frame.offset (f : Frame) (d : Float) : Frame := { f with o := V.add f.o (V.smul d f.k) }

/-- The frame with its directions turned by `n` quarter turns, against the clock as seen from the
side of the normal. -/
def Frame.turned (f : Frame) (n : Int) : Frame :=
  let minus (a : Vec3) : Vec3 := V.smul (-1) a
  match n % 4 with
  | 1 => { f with i := f.j, j := minus f.i }
  | 2 => { f with i := minus f.i, j := minus f.j }
  | 3 => { f with i := minus f.j, j := f.i }
  | _ => f

/-- The frame of the plane through `p` with the normal `n`: its origin is the point nearest to the
origin of space, and its first direction is level, or along x where the normal is along z. -/
def Frame.ofPlane (p n : Vec3) : Frame :=
  let k := V.unit n
  let o := V.smul (V.dot p k) k
  let i := if (V.norm (V.cross ⟨0, 0, 1⟩ k)) < 1e-6 then ⟨1, 0, 0⟩
    else V.unit (V.cross ⟨0, 0, 1⟩ k)
  { o, i, j := V.cross k i, k }

/-- The frame of the flat face `i` of the scene, from its first triangle. -/
def Shape.faceFrame? (s : Shape) (i : Nat) : Option Frame := do
  let f ← s.faces[i]?
  guard (f.surface == "plane" && f.triCount > 0)
  let at_ (k : Nat) : Vec3 := ⟨s.verts.get! k, s.verts.get! (k + 1), s.verts.get! (k + 2)⟩
  let v := 6 * (← s.tris[3 * f.firstTri]?).toNat
  guard (v + 5 < s.verts.size)
  return .ofPlane (at_ v) (at_ (v + 3))

/-- The camera `c` looking square at the plane `f` from the side of its normal, with the first
direction to the right and the second one up. -/
def Camera.square (c : Camera) (f : Frame) : Camera :=
  { c with dir := V.smul (-1) f.k, up := f.j }

/-! ### A plane as text -/

/-- A plane as the form of a sketch asks for it. -/
structure PlaneText where
  /-- The base plane or the face, as a term. -/
  base : String := ".xy"
  /-- The distance from it along the normal, as a term. -/
  offset : String := "0"
  /-- The number of quarter turns of the two directions. -/
  turn : Nat := 0
  deriving Repr, BEq, Inhabited

namespace PlaneText

/-- The arguments of the call `head a b` in `t`, split at the blanks outside of brackets and
strings, when `t` is such a call. -/
private def argumentsOf? (head t : String) : Option (Array String) := Id.run do
  if !t.startsWith (head ++ " ") then return none
  let mut out := #[]
  let mut now := ""
  let mut depth := 0
  let mut quoted := false
  for c in ((t.drop head.length).toString ++ " ").toList do
    if c == ' ' && depth == 0 && !quoted then
      if !now.isEmpty then out := out.push now
      now := ""
      continue
    if c == '"' then quoted := !quoted
    if !quoted && (c == '(' || c == '[') then depth := depth + 1
    if !quoted && (c == ')' || c == ']') then depth := depth - 1
    now := now.push c
  return some out

/-- `t` without brackets around the whole of it. -/
def bare (t : String) : String := Id.run do
  let t := t.trimAscii.toString
  if !(t.startsWith "(" && t.endsWith ")") then return t
  let mut depth := 0
  let mut n := 0
  for c in t.toList do
    n := n + 1
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if depth == 0 && n < t.length then return t
  return ((t.drop 1).dropEnd 1).trimAscii.toString

/-- The plane that the term `t` writes. What is no offset and no turn is the base. -/
def ofText (t : String) : PlaneText := Id.run do
  let mut t := bare t
  let mut out : PlaneText := {}
  if let some args := argumentsOf? ".turned" t then
    let n? := match args with
      | #[_] => some 1
      | #[_, n] => (bare n).toNat?
      | _ => none
    if let (some a, some n) := (args[0]?, n?) then
      t := bare a
      out := { out with turn := n % 4 }
  if let some #[a, d] := argumentsOf? ".offset" t then
    t := bare a
    out := { out with offset := bare d }
  return { out with base := t }

/-- `t` as an argument of a call. -/
private def argument (t : String) : String :=
  if t.all fun c => c.isAlphanum || c == '.' || c == '_' then t else s!"({t})"

/-- The term. An offset of 0 and no turn are not written. -/
def text (p : PlaneText) : String :=
  let t := p.base
  let t := if p.offset.trimAscii.toString == "0" then t else
    s!".offset {argument t} {argument p.offset}"
  if p.turn % 4 == 0 then t else s!".turned {argument t} {p.turn % 4}"

/-- The base plane that the term is, when it is one. -/
def basePlane? (p : PlaneText) : Option BasePlane := BasePlane.all.find? (·.text == p.base)

/-- The part of a plane on a face with the names of the face: `.face slab (.face "slab.top")` gives
`slab` and `slab.top`. -/
def onFace? (p : PlaneText) : Option (String × Array String) := do
  let #[part, pick] ← argumentsOf? ".face" p.base | none
  let args ← argumentsOf? ".face" (bare pick)
  guard (args.size == 1 || (args.size == 2 && args[1]!.startsWith "["))
  -- (a name has no quotation mark in it)
  let pieces := ((" ".intercalate args.toList).splitOn "\"").toArray
  let names := (Array.range (pieces.size / 2)).map fun k => pieces[2 * k + 1]!
  guard (!names.isEmpty && names.all (!·.isEmpty))
  return (part, names)

/-- The term of the plane on the face of `part` with the names `names`. -/
def ofFace (part : String) (names : Array String) : String :=
  let rest := names.extract 1 names.size
  let also := if rest.isEmpty then "" else
    s!" [{", ".intercalate (rest.map String.quote).toList}]"
  s!".face {part} (.face {(names[0]?.getD "").quote}{also})"

end PlaneText

/-! ### The base planes in the picture -/

/-- How far the squares of the base planes reach from the origin, for a view whose scene has the box
`box?` and whose camera shows `half` on each side. -/
def planeReach (box? : Option Box) (half : Float) : Float :=
  match box? with
  | none => half * 0.55
  | some b =>
    let far (a c : Float) : Float := max a.abs c.abs
    let r := max (far b.lo.x b.hi.x) (max (far b.lo.y b.hi.y) (far b.lo.z b.hi.z))
    if r.isFinite && r > 0 then r * 1.25 else half * 0.55

/-- The corners of the square of the frame `f` that reaches `r` to each side. -/
def Frame.square (f : Frame) (r : Float) : Array Vec3 :=
  #[f.point (-r, -r), f.point (r, -r), f.point (r, r), f.point (-r, r)]

/-- The place of the plane `f` on the line of sight `ray`, and how far it is along it. `none` when
the plane is seen from its edge. -/
def Frame.hit? (f : Frame) (ray : Ray) : Option ((Float × Float) × Float) := do
  let d := V.dot ray.dir f.k
  guard (d.abs > 0.05)
  let t := V.dot (V.sub f.o ray.origin) f.k / d
  let p := f.under (V.add ray.origin (V.smul t ray.dir))
  guard (p.1.isFinite && p.2.isFinite)
  return (p, t)

/-- The base plane whose square, reaching `r` to each side, is in front on the line of sight
`ray`. -/
def planeAt? (ray : Ray) (r : Float) : Option BasePlane :=
  (BasePlane.all.foldl (init := none) fun (best : Option (BasePlane × Float)) b =>
    match b.frame.hit? ray with
    | some ((x, y), t) =>
      if x.abs ≤ r && y.abs ≤ r && best.all (t < ·.2) then some (b, t) else best
    | none => best).map (·.1)

end Ideil.UI.Cad
