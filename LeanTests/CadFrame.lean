/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel
import CadView.Cad.View
import LeanTests.Support.Check
import LeanTests.Support.CadParts
import LeanTests.Support.Timing

/-!
# The frame of a CAD picture against its pixels

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadFrame.run`). The CAD
worker gives leancad's picture of a solid (`CadView.Cad.View.pictureOf`) with a frame of thirteen
numbers from the caster itself (`CadView.Cad.Cast.frame`): the
picture's `right`, `up` and `view`, its centre along `right` and `up`, half its side and the
width of a pixel. A CAD view places the solid's edges over the picture by that frame
(`docs/design/cad-view.md`). These checks hold the frame to the picture's own pixels.

For a block and a block cut by a half-space (a recipe whose box is larger than the solid), along
two directions off the axes, at 64 pixels: the solid's edge points (`View.sceneOf`) projected by
the frame have a convex outline, and every pixel whose centre lies inside it by more than a pixel
is opaque while every pixel whose centre lies outside it by more than a pixel is transparent
(leancad writes palette indices uncompressed, index 0 transparent). The same comparison with the
width of a pixel halved, and with `up` reversed, fails: the check sees a wrong frame.

A solid that `LeanKernel.Brep.checked` refuses, including a half-space with no end, has no picture,
with leancad's reason, as it has no scene. Neither has a solid with a number that leancad's exact
arithmetic does not cover, with the reason of `CadView.Cad.badNumber?`.
-/

namespace LeanTests.CadFrame

open LeanKernel Solid
open LeanTests.Support LeanTests.Support.CadParts

/-- The pixels of a PNG as leancad writes it: one palette index for each pixel, the rows stored
uncompressed (`LeanKernel.png`). The result is the width, the height and the indices row by row,
or `none` for bytes of another form. -/
def pixels (b : ByteArray) : Option (Nat × Nat × ByteArray) := Id.run do
  let be (i : Nat) : Nat :=
    ((b.get! i).toNat <<< 24) + ((b.get! (i + 1)).toNat <<< 16) + ((b.get! (i + 2)).toNat <<< 8) +
      (b.get! (i + 3)).toNat
  if b.size < 33 then return none
  let w := be 16
  let h := be 20
  -- the chunks after the signature: the data of each IDAT, in order
  let mut i := 8
  let mut z : ByteArray := .empty
  while i + 12 ≤ b.size do
    let n := be i
    let name := String.fromUTF8! (b.extract (i + 4) (i + 8))
    if name == "IDAT" then z := z ++ b.extract (i + 8) (i + 8 + n)
    i := i + 12 + n
  -- the stored blocks after the two bytes of the zlib header
  let mut rows : ByteArray := .empty
  let mut j := 2
  while j + 5 ≤ z.size do
    let final := z.get! j &&& 1 == 1
    let len := (z.get! (j + 1)).toNat + ((z.get! (j + 2)).toNat <<< 8)
    rows := rows ++ z.extract (j + 5) (j + 5 + len)
    j := j + 5 + len
    if final then break
  if rows.size != h * (w + 1) then return none
  let mut out : ByteArray := .empty
  for y in [0:h] do
    out := out ++ rows.extract (y * (w + 1) + 1) ((y + 1) * (w + 1))
  return some (w, h, out)

/-- The convex hull of `ps`, counterclockwise (Andrew's monotone chain). -/
def hull (ps : Array (Float × Float)) : Array (Float × Float) := Id.run do
  let ps := ps.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  if ps.size < 3 then return ps
  let cross (o a b : Float × Float) : Float := (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)
  let mut lo : Array (Float × Float) := #[]
  for p in ps do
    while lo.size ≥ 2 && cross lo[lo.size - 2]! lo[lo.size - 1]! p ≤ 0 do lo := lo.pop
    lo := lo.push p
  let mut hi : Array (Float × Float) := #[]
  for p in ps.reverse do
    while hi.size ≥ 2 && cross hi[hi.size - 2]! hi[hi.size - 1]! p ≤ 0 do hi := hi.pop
    hi := hi.push p
  return lo.pop ++ hi.pop

/-- The distance from `q` to the segment `a`–`b`. -/
def segDist (q a b : Float × Float) : Float :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let l := dx * dx + dy * dy
  let t := if l == 0 then 0 else max 0 (min 1 (((q.1 - a.1) * dx + (q.2 - a.2) * dy) / l))
  let (x, y) := (a.1 + t * dx - q.1, a.2 + t * dy - q.2)
  Float.sqrt (x * x + y * y)

/-- How far `q` lies inside the counterclockwise convex polygon `h`: positive inside (the distance
to its border), negative outside (minus the distance to it). -/
def depth (h : Array (Float × Float)) (q : Float × Float) : Float := Id.run do
  let n := h.size
  let mut inside := true
  let mut d : Float := 1e30
  for k in [0:n] do
    let a := h[k]!
    let b := h[(k + 1) % n]!
    let side := (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1)
    if side < 0 then inside := false
    d := min d (segDist q a b)
  return if inside then d else -d

/-- A frame changed on purpose, to see that the comparison finds it. -/
inductive Plant where
  /-- The frame as the worker gives it. -/
  | none
  /-- The width of a pixel halved. -/
  | halfStep
  /-- `up` reversed. -/
  | upReversed
  deriving BEq, Repr

/-- The pixels that disagree with the frame `fr` (changed by `plant`) for the picture `png` of the
solid whose edge points are `pts`: an index for each pixel inside the outline by more than a pixel
that is transparent, or outside it by more than a pixel that is not. Also the counts of pixels found
inside and outside, so that an empty comparison does not pass. -/
def disagree (png : ByteArray) (fr : Array Float) (pts : FloatArray) (plant : Plant) :
    Except String (Nat × Nat × Nat) := do
  let some (w, h, px) := pixels png | throw "the picture is not a PNG as leancad writes it"
  if fr.size != 13 then throw s!"the frame has {fr.size} numbers"
  let r := (fr[0]!, fr[1]!, fr[2]!)
  let u := if plant == .upReversed then (-fr[3]!, -fr[4]!, -fr[5]!) else (fr[3]!, fr[4]!, fr[5]!)
  let (cx, cy, half) := (fr[9]!, fr[10]!, fr[11]!)
  let step := if plant == .halfStep then fr[12]! / 2 else fr[12]!
  let dot (a : Float × Float × Float) (x y z : Float) : Float := a.1 * x + a.2.1 * y + a.2.2 * z
  let mut proj : Array (Float × Float) := #[]
  for k in [0:pts.size / 3] do
    let (x, y, z) := (pts.get! (3 * k), pts.get! (3 * k + 1), pts.get! (3 * k + 2))
    -- with up reversed the picture's rows run the other way: (u, v) ↦ (u, -v) as drawn
    proj := proj.push (dot r x y z, dot u x y z)
  let hl := hull proj
  if hl.size < 3 then throw "the outline has fewer than three corners"
  let mut bad := 0
  let mut ins := 0
  let mut outs := 0
  for j in [0:h] do
    for i in [0:w] do
      let q := (cx - half + (i.toFloat + 0.5) * step, cy + half - (j.toFloat + 0.5) * step)
      let d := depth hl q
      let shown := px.get! (j * w + i) != 0
      if d > fr[12]! then
        ins := ins + 1
        if !shown then bad := bad + 1
      else if d < -fr[12]! then
        outs := outs + 1
        if shown then bad := bad + 1
  return (bad, ins, outs)

/-- The edge points of the boundary of `s`, three numbers each, as the scene of the worker has
them (`View.sceneOf`). -/
def edgePoints (s : Solid) : Except String FloatArray := do
  let b ← (Brep.make s).mapError toString
  let sc := CadView.Cad.View.sceneOf b (CadView.Cad.View.deviationOf s 1000)
  return sc.edges.foldl (fun a e => e.points.foldl (·.push ·) a) .empty

/-- The same direction and vertical as the kernel uses. -/
def axes (way : P3) : Array Float :=
  let d := F3.unit (P3.float way)
  let u := (F3.unit (d.cross ⟨0, 0, 1⟩)).cross d
  #[d.x, d.y, d.z, u.x, u.y, u.z]

/-- The comparison for the solid `s` named `what` along `way` at 64 pixels: the frame agrees with
the pixels, and each planted frame does not. -/
def compare (check : Check) (what : String) (s : Solid) (way : P3) (wayText : String) :
    IO Unit := do
  let name := s!"cad frame: {what} along {wayText}"
  match CadView.Cad.View.pictureOf (.ok s) (axes way) 64, edgePoints s with
  | .ok (png, fr, _), .ok pts =>
    match disagree png fr pts .none with
    | .ok (bad, ins, outs) =>
      check s!"{name}: every pixel well inside the outline is opaque, every pixel well outside it \
        transparent" (bad == 0 && ins > 50 && outs > 50) s!"{bad} disagree, {ins} in, {outs} out"
    | .error e => check s!"{name}: the frame agrees with the pixels" false e
    for (p, t) in [(Plant.halfStep, "a pixel width halved"), (.upReversed, "up reversed")] do
      match disagree png fr pts p with
      | .ok (bad, _, _) => check s!"{name}: {t} disagrees with the pixels" (bad > 0) s!"{bad}"
      | .error e => check s!"{name}: {t} disagrees with the pixels" false e
  | .error e, _ => check s!"{name}: a picture" false e
  | _, .error e => check s!"{name}: a boundary" false e

/-- Compare entire PNG files, including every pixel, both ramps and transparency. -/
def samePicture (check : Check) (s : Solid) (name : String) (way : P3) : IO Unit := do
  let (kernel, _, before) ← timedPure fun _ => s.picture way 32
  let (worker, _, after) ← timedPure fun _ => CadView.Cad.View.pictureOf (.ok s) (axes way) 32
  say note!"{name} at 32 pixels, kernel {before.msFloatText} ms, worker {after.msFloatText} ms"
  check s!"cad frame: {name} has the kernel's pixels"
    (match kernel, worker with
    | .ok (a, _), .ok (b, _, _) => a == b
    | _, _ => false) "different PNGs or refusal"

/-- The three edges incident to (0,1,0) are at the back. No other edge is hidden.
The six face indices are in block constructor order: +x, +y, +z, -x, -y, -z. -/
def depthChecks : Except String Unit := do
  let box := block (vec 0 0 0) (vec 1 1 1)
  let b ← (Brep.make box).mapError toString
  let sc := CadView.Cad.View.sceneOf b 0.001
  let d := F3.unit ⟨-1, 1, -1⟩
  let c ← CadView.Cad.Cast.make box d ((F3.unit (d.cross ⟨0, 0, 1⟩)).cross d) 65
  let mut hidden := 0
  for e in sc.edges do
    let a := e.points
    let p : F3 := ⟨a.get! 0, a.get! 1, a.get! 2⟩
    let q : F3 := ⟨a.get! 3, a.get! 4, a.get! 5⟩
    let back : F3 := ⟨0, 1, 0⟩
    let rear := p == back || q == back
    if rear then hidden := hidden + 1
    let expected := if rear then (if p == back then "01" else "10") else "11"
    unless c.marks #[e] == expected && c.visible ((p + q).smul 0.5) == !rear do
      throw s!"edge {e.id}: {c.marks #[e]}, expected {expected}"
  unless sc.edges.size == 12 && hidden == 3 do throw "wrong edge count"
  let x : F3 := ⟨1, 0, 0⟩
  let y : F3 := ⟨0, 1, 0⟩
  let z : F3 := ⟨0, 0, 1⟩
  for (dir, up, id) in [(x, z, 3), (x.smul (-1), z, 0), (y, z, 4), (y.smul (-1), x, 1),
      (z, y, 5), (z.smul (-1), y, 2)] do
    let cast ← CadView.Cad.Cast.make box dir up 65
    unless cast.hit 32 32 == some (-0.5, some id) &&
        sc.faces.any (fun f => f.id.toNat == CadView.Cad.Mesh.faceId id true) do
      throw s!"wrong depth, surface or face for {id}"
  -- Looking down the bore misses its center, but the upper rim must be visible.
  let top ← CadView.Cad.Cast.make plate (z.smul (-1)) y 64
  unless (top.hit 15 31).isNone && (top.hit 5 31).isSome &&
      top.visible ⟨1, 1.25, 0.5⟩ && !top.visible ⟨1.5, 1, 0⟩ do
    throw "hole or rim lost"
  let rolled ← CadView.Cad.Cast.make plate y x 64
  unless (pixels rolled.png).any (fun (_, _, p) => p.data.any (· != 0)) do
    throw "empty rolled picture"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  let box := block (vec 0 0 0) (vec 2 3 4)
  let cut := block (vec 0 0 0) (vec 2 2 2) ∩ halfSpace (vec 1 1 1) 1
  for (way, t) in [(vec (-1) 2 (-1), "(-1, 2, -1)"), (vec 3 1 (-2), "(3, 1, -2)")] do
    compare check "a block of 2 by 3 by 4" box way t
    compare check "a cube of 2 cut by x + y + z ≤ 1" cut way t
  match depthChecks with
  | .ok _ => check "cad frame: visible edges, depths, faces, bore and roll" true ""
  | .error e => check "cad frame: visible edges, depths, faces, bore and roll" false e
  let ringA := ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2)
  let ringB := ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2)
  let small := block (vec 0 0 0) (vec 2 2 2) ∩ halfSpace (vec 1 0 0) (1 / 2)
  for (name, part) in [("plate", plate), ("sponge", sponge 1), ("in ball", spongeInBall 1),
      ("two steps", spongeInBall 2), ("linked rings", ringA ∪ ringB),
      ("traced cut", ringA ∩ halfSpace (vec 1 0 1) 0), ("small cut", small)] do
    samePicture check part (name ++ " front") (vec 0 1 0)
    samePicture check part (name ++ " oblique") (vec (-1) 2 (-1))
  let openPart := halfSpace (vec 1 0 0) 0
  let picture := CadView.Cad.View.pictureOf (.ok openPart) #[0, 0, -1, 0, 1, 0] 64
  let refused := match Brep.checked openPart, picture with
    | .error why, .error e => why.kind == .unclosed && e == toString why
    | _, _ => false
  check "cad frame: an open part keeps the kernel refusal before the box check" refused ""
  -- a solid that leancad refuses has no picture, with leancad's reason
  let bad := block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec 0 0 0) 0
  let why := (bad.no.map toString).getD ""
  match CadView.Cad.View.pictureOf (.ok bad) (axes (vec 0 1 0)) 64 with
  | .ok _ => check "cad frame: a cut by a half-space of no normal has no picture" false "a picture"
  | .error e =>
    check "cad frame: a cut by a half-space of no normal has no picture, with leancad's reason"
      (!why.isEmpty && e == why) e
  -- a solid with the root of a negative number has no picture and no scene
  let raw := block (vec 0 0 0) (vec 1 1 1) ∪ cylinder (vec 0 0 0) (vec 0 0 1) (.ext 2 1 (-1))
  let why := ((CadView.Cad.badNumber? raw).map toString).getD ""
  let answers := [(CadView.Cad.View.pictureOf (.ok raw) (axes (vec 0 1 0)) 64).map fun _ => (),
    (CadView.Cad.View.sceneBytesOf (.ok raw) 100).map fun _ => ()]
  check "cad frame: a radius with the root of -1 has no picture and no scene, with the reason"
    (why.contains "root of -1" && answers.all fun | .error e => e == why | .ok _ => false) why

end LeanTests.CadFrame
