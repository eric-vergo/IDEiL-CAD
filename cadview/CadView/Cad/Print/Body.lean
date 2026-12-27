/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Exactness
import CadView.Cad.Print.Tree

/-!
# One body as triangles for a printer

`Printed.ofSolid` makes the triangles of a solid within a wanted accuracy and checks them, or says
why there are none:

* the triangles are one or more closed surfaces (`Shell.facts`), and no two of them pass through
  each other (`Tree.conflict?`);
* the volume that they enclose is that of the solid, as leancad gives it, within what the accuracy
  allows: the area of the triangles times the accuracy.

**When a body is refused at the wanted accuracy**, `finest` tries a short list of finer ones
(`shares`), never a coarser one, as long as the time allows. Every try goes through the same checks.
The triangles near an edge where two faces touch smoothly can cross at one accuracy and not at the
next, so that an ordinary part is refused at a few numbers only. The words say which accuracy was
used, and a refusal gives the reason of the first try.

`Printed.words` tells what was found. **The accuracy** is stated only where the mesh has a bound
(`CadView.Cad.Mesh.Mesh.bound?`), with the rounding of the file added to it, and the words say how
good that bound is: it is computed (in floating point, with one assumed step) and not proved. Else
the words say that the accuracy is not stated and why, with the largest distance that was measured.
The bound is one from leancad's boundary. Where leancad's own mark for that boundary is not "exact",
the words say that the boundary is approximate.

## Main definitions

* `CadView.Cad.Print.Printed`: the triangles of a body, and what is known of them.
* `CadView.Cad.Print.Printed.ofSolid`, `CadView.Cad.Print.Printed.ofBuilt`: they are made.
* `CadView.Cad.Print.finest`: the wanted accuracy, then finer ones.
* `CadView.Cad.Print.Printed.words`: what a user is told.

## References

* `docs/design/cad-print.md`: the files for 3D printing.

## Tags

CAD, 3D printing, accuracy, volume
-/

namespace CadView.Cad.Print

open LeanKernel

/-- How far the triangles are from the surface of the body. -/
inductive Accuracy where
  /-- Everywhere within this distance, by the bound of the mesh. -/
  | within (d : Float)
  /-- Nothing is stated, for the reason `why`. `measured` is the largest distance from their
  surfaces of the points looked at. -/
  | notStated (why : String) (measured : Option Float)
  deriving Inhabited

/-- Why a body has no triangles. -/
structure Refusal where
  /-- The reason, for a user. -/
  why : String
  /-- Whether a finer accuracy can give another answer. -/
  finer : Bool := true
  deriving Inhabited

instance : ToString Refusal := ⟨Refusal.why⟩

/-- A refusal that no finer accuracy changes. -/
private def never {α : Type} (why : String) : Except Refusal α := .error { why, finer := false }

/-- A body in triangles, and what is known of them. -/
structure Printed where
  /-- The triangles. -/
  shell : Shell
  /-- What the check of them found. -/
  facts : Facts
  /-- How far they are from the surface of the body. -/
  accuracy : Accuracy
  /-- True when leancad marks the boundary of the body as exact. -/
  exact : Bool
  /-- The volume of the body as leancad gives it, or why there is none. -/
  volume : Except String Float
  /-- The thinnest wall measured. -/
  wall : Option Wall
  /-- The accuracy that the triangles were made for. -/
  made : Float
  /-- Why there are none for the wanted accuracy, where `made` is a finer one. -/
  first : Option String := none
  deriving Inhabited

/-- How far the numbers of 32 bits, and the zeros for tiny numbers, move a point of a body whose
coordinates are at most `size`. -/
def roundingOf (size : Float) : Float :=
  -- Half a unit in the last place of 24 bits, or a millionth, in each of three directions.
  1.7320509 * max (size * 5.9604645e-8) 1e-6

/-- The room for the mesh of one body: far more than a picture has. -/
def roomy : Scene.Caps :=
  { fileBytes := 2 ^ 31, vertices := 2 ^ 23, triangles := 2 ^ 23, points := 2 ^ 23 }

/-- The name of a face for a user: its first name, or its kind of surface, with a place on it. -/
def faceText (b : Brep) (tags : List FaceTags) (m : Mesh.Mesh) (k : Nat) : String :=
  let f := m.faces[k]!
  let name := (tags.find? fun t => t.surf == f.surf && t.out == f.out).bind (·.tags.head?)
  let word := match name with
    | some n => s!"the face {n.quote} (a {f.kind})"
    | none => s!"a face of the kind {f.kind}"
  let on := (b.edges.toArray.zip m.edges).find? fun (e, _) =>
    e.uses.any fun u => u.surf == f.surf && u.out == f.out
  match on.bind fun (_, e) => e.points[e.points.size / 2]? with
  | some i => s!"{word} near {placeText m.points[i]!}"
  | none => word

/-- The largest distance between the surface of a face of `m` and the middles of its triangles and
of their sides. It is measured, and says nothing of the places between. -/
def measuredGap (m : Mesh.Mesh) : Option Float := do
  let mut worst := 0.0
  for f in m.faces do
    let .ok s := f.sheet | none
    for (a, b, c) in s.tris do
      let at_ (i : Nat) : F3 := m.points[s.corners[i]!.point]!
      let (p, q, r) := (at_ a, at_ b, at_ c)
      for x in [middle p q, middle q r, middle r p, V3.smul (1 / 3) (p + q + r)] do
        worst := max worst (Mesh.len (x - s.chart.point (s.chart.param x)))
  if worst.isFinite then some worst else none

/-- Why the mesh `m` of the boundary `b` has no bound. -/
def noBoundText (b : Brep) (m : Mesh.Mesh) : String :=
  let loose := (m.edges.filter (·.chord matches .error _)).size
  if loose > 0 then
    s!"leancad follows {loose} of the {b.edges.length} edges in floating point only"
  else "the bound of the triangles is not usable"

/-- The volume of the boundary `b` as leancad gives it, or why there is none. -/
def volumeOf (b : Brep) : Except String Float := do
  let a ← b.account.mapError toString
  let (v, _) ← a.measures.mapError toString
  let i := v.enclose
  return Rat.float ((i.lo + i.hi) / 2)

/-- The triangles `shell` checked, with the thinnest wall. `volume` is the volume that they have to
enclose where it is known, and `δ` the wanted accuracy. -/
def checked (shell : Shell) (accuracy : Accuracy) (exact : Bool) (volume : Except String Float)
    (δ : Float) : Except String Printed :=
  match shell.written.inspected with
  | .error why => .error why
  | .ok (facts, tree) =>
    match volume.toOption.filter (fun v =>
        !((facts.volume - v).abs ≤ facts.area * δ + 1e-9 * v.abs)) with
    | some v =>
      .error s!"the triangles enclose {shortDecimal facts.volume} mm³ and leancad gives \
        {shortDecimal v} mm³ for the volume of the body. That is more apart than the accuracy \
        allows, so one of the two is wrong"
    | none =>
      .ok { shell, facts, accuracy, exact, volume, made := δ
            wall := (tree.thinnest facts.area).1 }

/-- The measurements in a successful check come from inspecting the file coordinates. -/
theorem checked_written {s : Shell} {a : Accuracy} {e : Bool} {v : Except String Float}
    {δ : Float} {p : Printed} (ok : checked s a e v δ = .ok p) :
    ∃ t, p.shell.written.inspected = .ok (p.facts, t) := by
  unfold checked at ok
  split at ok
  · contradiction
  · rename_i facts tree inspected
    split at ok
    · contradiction
    · cases ok
      exact ⟨tree, inspected⟩

/-- If the written triangles pass inspection and agree with the reference volume
when it is available, the check returns those triangles and measurements. -/
theorem checked_of_inspected {s : Shell} {facts : Facts} {t : Tree}
    (a : Accuracy) (e : Bool) (v : Except String Float) (δ : Float)
    (inspected : s.written.inspected = .ok (facts, t))
    (volume : ∀ x, v = .ok x →
      (facts.volume - x).abs ≤ facts.area * δ + 1e-9 * x.abs) :
    ∃ p, checked s a e v δ = .ok p ∧ p.shell = s ∧ p.facts = facts := by
  have h : v.toOption.filter (fun x =>
      !((facts.volume - x).abs ≤ facts.area * δ + 1e-9 * x.abs)) = none := by
    cases v with
    | error => rfl
    | ok x => simp [Except.toOption, Option.filter, volume x rfl]
  simp only [checked, inspected, h]
  exact ⟨_, rfl, rfl, rfl⟩

/-- The refusal of a mesh for the reason `why`. One that has too many triangles, or an edge with too
many steps, has more of them at a finer accuracy. -/
private def ofMeshError (why : String) : Refusal :=
  if (why.splitOn "needs more than").length > 1 then
    { why := why ++ ". Choose a coarser accuracy", finer := false }
  else { why }

/-- A repeated boundary edge belongs to four faces, even after subdivision.
`Brep.assemble` places one copy per pair of faces next to the other copies. -/
private def repeatedEdge (b : Brep) : Bool :=
  (b.edges.zip b.edges.tail).any fun (e, f) =>
    e.uses.length == 2 && f.uses.length == 2 && e.curve == f.curve &&
      e.ends == f.ends && e.tips == f.tips

/-- A line between planes has zero bend and zero chart error. If all edges have this
form, only whole curved faces can change with deviation. On rejection, look for a
conflict among the fixed faces alone. A curved face might enclose them, so never infer
that an inward surface is outside from this partial shell. -/
private def fixedFailure (b : Brep) (m : Mesh.Mesh) : Bool := Id.run do
  if repeatedEdge b then return true
  let surfs := b.surfs.toArray
  let plane (i : Nat) := surfs[i]?.any (· matches .plane ..)
  if !b.edges.all (fun e => (e.curve matches .line ..) && e.uses.all (plane ·.surf)) ||
      !m.edges.all (·.chord.isOk) then return false
  let faces := m.faces.filter (plane ·.surf)
  if faces.size == m.faces.size then return true
  if faces.isEmpty then return false
  let .ok flat := Shell.ofMesh { m with faces } (fun _ => "a flat face") | return false
  let .ok (_, roots, inward, pinch) := flat.edgeComponents | return false
  return pinch.isSome || ((Tree.of flat).conflict? roots inward).isSome

/-- The triangles of the solid `s`, whose boundary is `b`, within `δ` of its surface where the mesh
has a bound, or why there are none. -/
def Printed.ofSolid (s : Solid) (b : Brep) (δ : Float) : Except Refusal Printed := do
  if !Mesh.deviationValid δ then never "the accuracy has to be a number above 0"
  if !b.closed then never "the boundary of the body does not close"
  let size := match s.extent with
    | some x => Rat.float (max (max (max x.hi.1.abs x.lo.1.abs) (max x.hi.2.1.abs x.lo.2.1.abs))
        (max x.hi.2.2.abs x.lo.2.2.abs))
    | none => 0
  let slack := roundingOf size
  if !(slack * 4 ≤ δ) then
    never s!"a file for a body of this size holds places to about {Mesh.upperDecimal slack} mm. \
      Choose an accuracy of at least {Mesh.upperDecimal (4 * slack)} mm"
  let δ' := δ - slack
  let m ← (Mesh.remaining b δ' roomy).bind (Mesh.tessellateWithin b δ') |>.mapError fun e =>
    if e == Mesh.budgetError then
      { why := "the body needs too many triangles. Choose a coarser accuracy", finer := false }
    else { why := e }
  let shell ← (Shell.ofMesh m (faceText b (b.faceTags s) m)).mapError fun e =>
    let refusal := ofMeshError e
    { refusal with finer := refusal.finer && !fixedFailure b m }
  let accuracy := match m.bound? with
    | some d => Accuracy.within (d + slack)
    | none => .notStated (noBoundText b m) ((measuredGap m).map (· + slack))
  (checked shell accuracy (kernelWord b).exact (volumeOf b) δ).mapError fun e =>
    { why := e, finer := !fixedFailure b m }

/-- The triangles of the loft with solids `b`, whose sides leancad steps so finely that they stay
about within `δ`, or why there are none. Nothing states how far they are from the surface. -/
def Printed.ofBuilt (b : Loft.Built) (δ : Float) : Except Refusal Printed := do
  if !Mesh.deviationValid δ then never "the accuracy has to be a number above 0"
  let some (low, high) := b.room | never "the body goes on without end"
  let size := (high - low).len
  let m ← (b.mesh (min (1 / 100) (δ / size))).mapError fun e => { why := toString e }
  Except.mapError ({ why := · }) do
    let shell ← Shell.settled (m.points.map fun p => ⟨p.x, p.y, p.z⟩) m.triangles
    checked shell (.notStated "the body has a surface that leancad computes in floating point only"
      none) false (.error "it is approximate") δ

/-! ### The accuracy that works -/

/-- `x`, which is above 0, rounded up to three digits that count. -/
def upText (x : Float) : String := Id.run do
  let mut scale := 1.0
  let mut places := 0
  while places < 12 && x * scale < 100 do
    scale := scale * 10
    places := places + 1
  return shortDecimal ((x * scale).ceil / scale) places

/-- The accuracies that are tried when the wanted one is refused, as shares of it: finer ones only.
The first are cheap, as a finer mesh has more triangles. -/
def shares : List Float := [0.8, 0.5, 0.4, 0.25, 0.2, 0.625, 0.125, 0.1]

/-- The time in milliseconds after which no further accuracy is tried for a body. -/
def triesMs : Nat := 600000

/-- The triangles that `make` gives for the accuracy `δ` or, when that is refused, for the first of
`shares` of it that is not. None is started that would end after about `limit` milliseconds, as the
one before tells. A refusal has the reason of the first try. -/
def finest (make : Float → Except Refusal Printed) (δ : Float) (limit : Nat := triesMs) :
    BaseIO (Except String Printed) := do
  let start ← IO.monoMsNow
  let first ← match make δ with
    | .ok x => return .ok x
    | .error e => if e.finer then pure e.why else return .error e.why
  let mut last := (δ, (← IO.monoMsNow) - start)
  let mut tried : Array Float := #[]
  let mut skipped := false
  let mut floor := 0.0
  for share in shares do
    let x := δ * share
    -- The list is out of order. A coarser choice may still work after reaching the limit.
    if x ≤ floor then continue
    let now ← IO.monoMsNow
    -- The number of triangles, and the time with it, grows at least as the accuracy gets finer.
    if (now - start).toFloat + last.2.toFloat * last.1 / x ≥ limit.toFloat then
      skipped := true
      continue
    match make x with
    | .ok p => return .ok { p with first := some first }
    | .error e =>
      last := (x, (← IO.monoMsNow) - now)
      if e.finer then tried := tried.push x else floor := x
  let best := tried.foldl min δ
  return .error <| first ++ (if tried.isEmpty then "" else
      s!". The finer accuracies that were tried, down to {shortDecimal best 6} mm, did not help") ++
    if skipped then ". Others were not tried, as they take too long" else ""

/-- `n` with a comma after each three digits, from the right. -/
def grouped (n : Nat) : String :=
  let ds := (toString n).toList
  let marked := ds.zipIdx.flatMap fun (c, i) =>
    if i > 0 && (ds.length - i) % 3 == 0 then [',', c] else [c]
  String.ofList marked

/-- What a user needs to know first of a body in triangles: that it is closed, its size and its
thinnest wall. -/
def Printed.brief (x : Printed) : String :=
  let f := x.facts
  let pieces := if f.pieces == 1 then "closed" else s!"{f.pieces} separate closed pieces"
  let hollows := if f.hollows == 0 then "" else if f.hollows == 1 then
    " with a hollow inside that has no way out" else
    s!" with {f.hollows} hollows inside that have no way out"
  let size := f.high - f.low
  let wall := match x.wall with
    | some w => s!", thinnest wall about {shortDecimal w.thickness 2} mm"
    | none => ""
  s!"{pieces}{hollows}, {shortDecimal size.x} × {shortDecimal size.y} × {shortDecimal size.z} \
    mm{wall}"

/-- What else was found, in lines for a user, for a body in triangles with the wanted accuracy
`δ`. -/
def Printed.words (x : Printed) (δ : Float) : Array String := Id.run do
  let f := x.facts
  let mut out := #[s!"{grouped x.shell.tris.size} triangles."]
  if let some why := x.first then
    out := out.push s!"Accuracy used: {shortDecimal x.made 6} mm, finer than the \
      {shortDecimal δ 6} mm chosen. For {shortDecimal δ 6} mm the body cannot be written: {why}."
  let from_ := if x.exact then "the solid" else
    "the boundary that leancad found, which is itself approximate"
  out := out.push <| match x.accuracy with
    | .within d => s!"The triangles are within {upText (min d x.made)} mm of {from_}. That bound \
        is computed, not proved."
    | .notStated why gap => s!"How far the triangles are from the solid is not stated: {why}." ++
        match gap with
        | some g => s!" At the places measured, the middles of the triangles and of their sides, \
            it is at most {upText g} mm from {from_}."
        | none => ""
  out := out.push <| match x.volume with
    | .ok v => s!"Volume: {shortDecimal f.volume} mm³ in triangles, about {shortDecimal v} mm³ by \
        leancad."
    | .error why => s!"Volume: {shortDecimal f.volume} mm³ in triangles. It was not compared with \
        the body: {why}."
  out := out.push <| match x.wall with
    | some w => s!"Thinnest wall: about {shortDecimal w.thickness 2} mm, near {placeText w.place}."
    | none => "Thinnest wall: none was found to measure."
  if x.wall.isSome then
    out := out.push "The thinnest wall is an estimate, measured from many places on the surface. \
      The tip of an edge sharper than 45° counts as a wall."
  return out

end CadView.Cad.Print
