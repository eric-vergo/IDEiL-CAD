/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Print
import CadView.Cad.SeveralStep
import Ideil.UI.PxTargets
import LeanTests.CadLayoutUI
import LeanTests.CadPointer

/-!
# The files of the exports: the check of the triangles, the bytes, and the form

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadPrint.run`).

* `surfaces`: a surface with a gap, a triangle the wrong way round, two bodies that touch along an
  edge, and two that pass through each other are refused, each with its place; the volume, the
  pieces, the hollows and the thinnest wall of closed ones are those of the closed form.
* `overlapping`: of two bodies that overlap, a file holds each in full: the name, the box and the
  volume of each are read back from the bytes of the 3MF file and from the text of the STEP file.
* `parts`: ordinary solids with holes, rounds and splits become closed surfaces with the volume of
  leancad within what the accuracy allows, and the words state no accuracy that is not known.
* `finer`: a refused accuracy is followed by finer ones only, as the time allows; the words say
  which was used, and a part refused at each keeps the reason of the first.
* `bytes`: an STL file is read back to the same triangles; a 3MF file is a zip archive whose entries
  have the right sums, with one object for each body, its name written safely.
* `saved`: two bodies whose names give one name of a file get two files.
* `form`: the form filled in as a user does, the work stopped, a refusal in the form, the question
  before anything is written, and a file that is there named in it.
-/

namespace LeanTests.CadPrint

open Ideil.Core Ideil.Term
open Ideil.UI hiding Shell
open LeanTests.Support (Check)
open CadView.Cad.Print

/-! ## The check of the triangles -/

/-- The corners of a box from `lo` to `hi`, and its triangles outwards. -/
def box (lo hi : Float × Float × Float) (inside : Bool := false) : Shell :=
  let c (i : Nat) : LeanKernel.F3 :=
    ⟨if i % 2 == 0 then lo.1 else hi.1, if i / 2 % 2 == 0 then lo.2.1 else hi.2.1,
      if i / 4 == 0 then lo.2.2 else hi.2.2⟩
  let quads := #[(0, 2, 3, 1), (4, 5, 7, 6), (0, 1, 5, 4), (2, 6, 7, 3), (0, 4, 6, 2), (1, 3, 7, 5)]
  let tris := quads.flatMap fun (a, b, c, d) => #[(a, b, c), (a, c, d)]
  { points := (Array.range 8).map c
    tris := if inside then tris.map fun (a, b, c) => (a, c, b) else tris }

/-- Two surfaces as one. -/
def both (a b : Shell) : Except String Shell :=
  let n := a.points.size
  Shell.settled (a.points ++ b.points)
    (a.tris ++ b.tris.map fun (x, y, z) => (x + n, y + n, z + n))

/-- The words of a refusal, empty when there is none. -/
def why {α : Type} : Except String α → String
  | .error e => e
  | .ok _ => ""

/-- Closed surfaces and others. -/
def surfaces (check : Check) : IO Unit := do
  let has (t w : String) : Bool := (t.splitOn w).length > 1
  let cube := box (0, 0, 0) (2, 3, 4)
  let f? := cube.facts.toOption
  check "print: the volume, the area and the size of a box"
    (f?.any fun f => (f.volume - 24).abs < 1e-9 && (f.area - 52).abs < 1e-9 && f.pieces == 1 &&
      f.hollows == 0 && f.high.z == 4) (why cube.facts)
  let gap := { cube with tris := cube.tris.pop }
  check "print: a missing triangle is a gap, with its place" (has (why gap.facts) "gap")
    (why gap.facts)
  let turned := { cube with tris := cube.tris.modify 3 fun (a, b, c) => (a, c, b) }
  check "print: a triangle the wrong way round is refused" (!(why turned.facts).isEmpty) ""
  let inward := box (0, 0, 0) (2, 3, 4) (inside := true)
  check "print: a body turned inside out is refused" (!(why inward.facts).isEmpty) ""
  let hollow := both (box (0, 0, 0) (4, 4, 4)) (box (1, 1, 1) (3, 3, 3) (inside := true))
  check "print: a hollow inside is counted and taken from the volume"
    ((hollow.bind (·.facts)).toOption.any fun f => f.hollows == 1 && (f.volume - 56).abs < 1e-9)
    (why (hollow.bind (·.facts)))
  let edge := both (box (0, 0, 0) (1, 1, 1)) (box (1, 1, 0) (2, 2, 1))
  check "print: two bodies that touch along an edge are refused"
    (has (why (edge.bind (·.facts))) "touches itself along an edge") (why (edge.bind (·.facts)))
  let through := both (box (0, 0, 0) (2, 2, 2)) (box (1, 1, 1) (3, 3, 3))
  check "print: two bodies that pass through each other are found"
    ((through.toOption.bind fun s => (Tree.of s).crossing?).isSome &&
      (Tree.of cube).crossing?.isNone) ""
  let plate := box (0, 0, 0) (20, 20, 1.5)
  let wall? := ((Tree.of plate).thinnest 920).1
  check "print: the thinnest wall of a plate is its thickness"
    (wall?.any fun w => (w.thickness - 1.5).abs < 1e-6) s!"{(wall?.map (·.thickness))}"

/-! ## Files read back -/

/-- The number of `n` bytes at `i`, the least one first. -/
def number (b : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldl (fun x k => x + b[i + k]!.toNat * 256 ^ k) 0

/-- The files of a zip archive without compression, read from its directory. -/
def entries (b : ByteArray) : Option (Array (String × ByteArray)) := do
  let last := b.size - 22
  if number b last 4 != 0x06054b50 then none
  let mut at_ := number b (last + 16) 4
  let mut out := #[]
  for _ in [0:number b (last + 10) 2] do
    if number b at_ 4 != 0x02014b50 || number b (at_ + 10) 2 != 0 then none
    let (size, n) := (number b (at_ + 24) 4, number b (at_ + 28) 2)
    let start := number b (at_ + 42) 4
    let name ← String.fromUTF8? (b.extract (at_ + 46) (at_ + 46 + n))
    let data := start + 30 + number b (start + 26) 2 + number b (start + 28) 2
    let bytes := b.extract data (data + size)
    if (LeanKernel.Draw.crc bytes).toNat != number b (at_ + 16) 4 then none
    if number b start 4 != 0x04034b50 || number b (start + 18) 4 != size then none
    out := out.push (name, bytes)
    at_ := at_ + 46 + n + number b (at_ + 30) 2 + number b (at_ + 32) 2
  return out

/-- A body as a file has it: its name, the corners of its box and its volume. -/
structure Read where
  /-- The name. -/
  name : String
  /-- The least coordinates. -/
  low : Array Float
  /-- The greatest ones. -/
  high : Array Float
  /-- The volume. -/
  volume : Float
  deriving Repr

/-- The decimal number `t`. -/
def decimal? (t : String) : Option Float :=
  (Form.number? t).map fun x => Float.ofInt x.num / Float.ofNat x.den

/-- The box of `points`, each with three coordinates. -/
def boxOf (points : Array (Array Float)) : Array Float × Array Float :=
  let of (f : Float → Float → Float) := (Array.range 3).map fun k =>
    points.foldl (fun x p => f x p[k]!) (points[0]?.getD #[0, 0, 0])[k]!
  (of min, of max)

/-- Six times the volume of the tetrahedron with the corners `a`, `b`, `c` and 0. -/
def sixfold (a b c : Array Float) : Float :=
  a[0]! * (b[1]! * c[2]! - b[2]! * c[1]!) + a[1]! * (b[2]! * c[0]! - b[0]! * c[2]!) +
    a[2]! * (b[0]! * c[1]! - b[1]! * c[0]!)

/-- What stands between the first `a` in `t` and the next `b`. -/
def between? (t a b : String) : Option String := do
  let rest ← (t.splitOn a)[1]?
  (rest.splitOn b).head?

/-- The objects of the model of a 3MF file, from its text alone. -/
def readModel (model : String) : Option (Array Read) :=
  ((model.splitOn "<object ").drop 1).toArray.mapM fun t => do
    let t := (t.splitOn "</object>").headD ""
    let rows (tag : String) (keys : Array String) : Option (Array (Array Float)) :=
      ((t.splitOn s!"<{tag} ").drop 1).toArray.mapM fun row =>
        keys.mapM fun k => between? row (k ++ "=\"") "\"" >>= decimal?
    let points ← rows "vertex" #["x", "y", "z"]
    let tris ← rows "triangle" #["v1", "v2", "v3"]
    let six ← tris.foldlM (init := 0.0) fun v c => do
      return v + sixfold (← points[c[0]!.toUInt64.toNat]?) (← points[c[1]!.toUInt64.toNat]?)
        (← points[c[2]!.toUInt64.toNat]?)
    let (low, high) := boxOf points
    return { name := ← between? t "name=\"" "\"", low, high, volume := six / 6 }

/-- The solids of a STEP file, from its text alone, when each is a convex one with flat faces and
straight edges, or a whole sphere. -/
def readStep (text : String) : Option (Array Read) := do
  let lines := (text.splitOn "\n").toArray.filterMap fun l =>
    if l.startsWith "#" then
      match l.splitOn "=" with
      | n :: rest => (n.drop 1).toNat?.map (·, "=".intercalate rest)
      | _ => none
    else none
  let all : Std.HashMap Nat String := .ofList lines.toList
  -- the entities that `l` names, and its numbers
  let refs (l : String) : Array Nat := ((l.splitOn "#").drop 1).toArray.filterMap fun t =>
    (t.takeWhile Char.isDigit).toNat?
  let to (l kind : String) : Array String := (refs l).filterMap fun n =>
    (all[n]?).filter (·.startsWith (kind ++ "("))
  let triple (l : String) : Option (Array Float) := do
    ((← between? l "('',(" ")").splitOn ",").toArray.mapM decimal?
  let mut out := #[]
  for (_, l) in lines do
    unless l.startsWith "MANIFOLD_SOLID_BREP('" do continue
    let name ← between? l "('" "'"
    let faces := (to l "CLOSED_SHELL").flatMap (to · "ADVANCED_FACE")
    if faces.isEmpty then none
    if let some ball := (faces.flatMap (to · "SPHERICAL_SURFACE"))[0]? then
      if faces.size != 1 then none
      let r ← ((ball.splitOn ",")[2]?).bind fun t => decimal? (t.takeWhile (· != ')')).toString
      let c ← ((to ball "AXIS2_PLACEMENT_3D").flatMap (to · "CARTESIAN_POINT"))[0]? >>= triple
      out := out.push { name, low := c.map (· - r), high := c.map (· + r)
                        volume := 4 / 3 * 3.141592653589793 * r * r * r }
    else
      let corners ← faces.mapM fun f => do
        if (to f "PLANE").size != 1 then none
        let edges := ((to f "FACE_OUTER_BOUND").flatMap (to · "EDGE_LOOP")).flatMap
          (to · "ORIENTED_EDGE")
        edges.mapM fun e => do
          let curve ← (to e "EDGE_CURVE")[0]?
          if (to curve "LINE").size != 1 then none
          let ends := to curve "VERTEX_POINT"
          let v ← if (e.splitOn ".T.").length > 1 then ends[0]? else ends[1]?
          (to v "CARTESIAN_POINT")[0]? >>= triple
      let (low, high) := boxOf corners.flatten
      -- from the middle of the box each face is seen from inside, so its part of the volume counts
      -- in full
      let six := corners.foldl (init := 0.0) fun v face =>
        let at_ (i : Nat) := (Array.range 3).map fun k => face[i]![k]! - (low[k]! + high[k]!) / 2
        v + ((Array.range (face.size - 2)).foldl (init := 0.0) fun w i =>
          w + sixfold (at_ 0) (at_ (i + 1)) (at_ (i + 2))).abs
      out := out.push { name, low, high, volume := six / 6 }
  return out

/-- True when `l` are the cube from 0 to 4 and the ball with radius 1 at its corner, each once under
its name, in any order, with boxes within `near` and volumes within `room`. -/
def isPair (l : Array Read) (near room : Float) : Bool :=
  let one (name : String) (low high volume : Float) : Bool :=
    match l.filter (·.name == name) with
    | #[x] => x.low.all (fun c => (c - low).abs ≤ near) &&
        x.high.all (fun c => (c - high).abs ≤ near) && (x.volume - volume).abs ≤ room
    | _ => false
  l.size == 2 && one "ball.base" 0 4 64 && one "ball" 3 5 4.18879

/-! ## Ordinary parts -/

open LeanKernel in
/-- Parts with holes, rounds and turned faces. -/
def solids : List (String × Res Solid) :=
  let plate := Solid.block (vec 0 0 0) (vec 40 20 10)
  [("plate", .ok plate),
   ("plate with a hole", .ok (plate \ Solid.cylinder (vec 10 10 (-1)) (vec 10 10 11) 4)),
   ("crossing holes", .ok ((plate \ Solid.cylinder (vec 10 10 (-1)) (vec 10 10 11) 4) \
      Solid.cylinder (vec (-1) 10 5) (vec 41 10 5) 2)),
   ("ball", .ok (Solid.ball (vec 0 0 0) 9)),
   ("cone", .ok (Solid.frustum (vec 0 0 0) (vec 0 0 12) 8 0)),
   ("ring", .ok (Solid.ring (vec 0 0 0) (vec 0 0 1) 10 3)),
   ("rounded", plate.filleted (fun p => (p.x == 0 || p.x == 40) && (p.y == 0 || p.y == 20)) 3)]

/-- Ordinary parts are closed, with their volume, at two accuracies. -/
def parts (check : Check) : IO Unit := do
  for (name, r) in solids do
    for δ in [0.2, 0.02] do
      match ← ofResult r δ with
      | .error e => check s!"print: {name} within {δ}" false e
      | .ok x =>
        let near := match x.volume with
          | .ok v => (v - x.facts.volume).abs ≤ x.facts.area * δ + 1e-6 * v
          | .error _ => false
        let stated := match x.accuracy with
          | .within d => d ≤ δ
          | .notStated .. => true
        let words := "\n".intercalate (x.words δ).toList
        let says := (words.splitOn "are within").length > 1
        check s!"print: {name} within {δ} is one closed body with leancad's volume"
          (near && stated && x.facts.pieces == 1 && says == (x.accuracy matches .within _)) words
  let two := LeanKernel.Solid.split (LeanKernel.Solid.block (.mk 0 0 0) (.mk 4 4 4))
    (LeanKernel.Solid.halfSpace (.mk 0 0 1) 2) "cut"
  let items := (← Printable.items two 0.05).toOption.getD #[]
  check "print: both bodies of a split are closed, half the cube each"
    (items.size == 2 && items.all fun i =>
      i.printed.toOption.any fun x => (x.facts.volume - 32).abs < 1e-4) s!"{items.map (·.name)}"
  check "print: one file for each body, or one for all"
    (((make .threeMf "p" items 0.05 false).toOption.map (·.map (·.body))) ==
        some (items.map (·.name)) &&
      ((make .threeMf "p" items 0.05 true).toOption.map (·.size)) == some 1) ""
  let said := (((make .threeMf "p" items 0.05 true).toOption.bind (·[0]?)).map (·.words)).getD #[]
  check "print: in a file with several bodies the note on the walls is said once"
    ((said.filter (·.startsWith "The thinnest wall is an estimate")).size == 1 &&
      (said.filter (·.startsWith "Thinnest wall: about 2 mm, near")).size == 2) s!"{said}"
  let bad : Item := { name := "lid", printed := .error "it has a gap" }
  check "print: a body that is refused refuses the export, with its name"
    (why (make .stl "p" (items.push bad) 0.05 true) == "the body “lid”: it has a gap") ""
  check "print: an accuracy finer than the numbers of the file is refused"
    (!(why (← ofResult (.ok (LeanKernel.Solid.ball (.mk 0 0 0) 900)) 0.0001)).isEmpty) ""

open LeanKernel in
/-- Two bodies that overlap, a cube and a ball in its corner: each is in a file in full, with its
own volume, for a printer and in STEP. -/
def overlapping (check : Check) : IO Unit := do
  let two := Solid.withBody (.block (vec 0 0 0) (vec 4 4 4)) (.ball (vec 4 4 4) 1) "ball"
  let some part := two.toOption
    | check "print: a new body can overlap another" false (repr two).pretty
  check "print: a new body can overlap another, and that is told"
    (part.overlaps == [{ one := "ball.base", other := "ball" }]) s!"{repr part.overlaps}"
  let items := (← Printable.items part 0.02).toOption.getD #[]
  let volumes := items.filterMap (·.printed.toOption.map (·.facts.volume))
  check "print: bodies that overlap keep their volumes, 64 and 4/3 π"
    (volumes.size == 2 && (volumes[0]! - 64).abs < 1e-4 && (volumes[1]! - 4.18879).abs < 0.3)
    s!"{volumes}"
  let whole := (make .threeMf "p" items 0.02 true).toOption.bind (·[0]?)
  let triangles := (items.filterMap (·.printed.toOption)).foldl (· + ·.shell.tris.size) 0
  check "print: one 3MF file holds all triangles of both"
    (whole.any fun f => f.body.isEmpty && f.triangles == triangles) ""
  -- the bytes, and the same file without one body, or with one name twice
  let model := ((whole.bind (entries ·.bytes)).bind fun l =>
    (l.find? (·.1.endsWith ".model")).bind fun (_, x) => String.fromUTF8? x).getD ""
  let found (t : String) : Array Read := (readModel t).getD #[]
  let cut := "<object id=\"2\"".intercalate ((model.splitOn "<object id=\"2\"").take 1)
  check "print: read back, the 3MF file has the cube and the ball by name, box and volume"
    (isPair (found model) 0.02 0.3) s!"{repr (found model)}"
  check "print: a 3MF file that lacks a body or has a name twice is not taken for that"
    ((found cut).size == 1 && !isPair (found cut) 0.02 0.3 &&
      !isPair (found (model.replace "\"ball.base\"" "\"ball\"")) 0.02 0.3)
    s!"{repr (found cut)}"
  check "print: and there is one file for each body"
    (((make .stl "p" items 0.02 false).toOption.map (·.map (·.body))) ==
      some #["ball.base", "ball"])
    ""
  match part.list.mapM fun x => return (x.name, ← x.boundary.get) with
  | .error e => check "step: the bodies that overlap have boundaries" false (toString e)
  | .ok l =>
    match CadView.Cad.SeveralStep.ofBodies "p" l with
    | .error e => check "step: bodies that overlap are written" false (toString e)
    | .ok (text, v) =>
      let solids := (text.splitOn "MANIFOLD_SOLID_BREP('").length - 1
      check "step: the file holds two solids, each with its name, and the check finds the bodies"
        (solids == 2 && v.left.isEmpty && (text.splitOn "'ball.base'").length > 1)
        s!"{solids} {v.left}"
      let found (t : String) : Array Read := (readStep t).getD #[]
      let cut := "\n".intercalate ((text.splitOn "\n").filter fun l =>
        (l.splitOn "MANIFOLD_SOLID_BREP('ball'").length == 1)
      check "step: read back, the file has the cube and the ball by name, box and volume"
        (isPair (found text) 1e-6 1e-4) s!"{repr (found text)}"
      check "step: a file that lacks a body or has a name twice is not taken for that"
        ((found cut).size == 1 && !isPair (found cut) 1e-6 1e-4 &&
          !isPair (found (text.replace "('ball.base'" "('ball'")) 1e-6 1e-4) s!"{repr (found cut)}"

/-! ## Finer accuracies -/

open LeanKernel in
/-- What is tried when the wanted accuracy is refused. -/
def finer (check : Check) : IO Unit := do
  let some x := (← ofResult (.ok (Solid.block (vec 0 0 0) (vec 1 2 3))) 0.05).toOption
    | check "print: a block for the accuracies" false ""
  -- a maker that takes the accuracies below `most`
  let trial (most : Float) (again : Bool) (limit : Nat := triesMs) :
      IO (Except String Printed) := do
    let make (δ : Float) : Except CadView.Cad.Print.Refusal Printed :=
      if δ < most then .ok { x with made := δ } else .error { why := s!"no {δ}", finer := again }
    finest make 0.05 limit
  let good ← trial 0.03 true
  check "print: the first finer accuracy that works is used, and the first reason kept"
    (good.toOption.any fun p => p.made == 0.05 * 0.5 && p.first == some "no 0.050000") (why good)
  check "print: no accuracy is coarser than the wanted one"
    (shares.all fun x => 0 < x && x < 1) s!"{shares}"
  let words := (good.toOption.map fun p => "\n".intercalate (p.words 0.05).toList).getD ""
  check "print: the words say which accuracy was used, and why not the wanted one"
    ((words.splitOn "Accuracy used: 0.025 mm, finer than the 0.05 mm chosen").length == 2 &&
      (words.splitOn "no 0.050000").length == 2) words
  check "print: at the wanted accuracy the words say nothing of another"
    (((x.words 0.05).toList.filter (·.startsWith "Accuracy used")).isEmpty) ""
  let none_ ← trial 0 true
  check "print: refused at each accuracy: the reason of the first try, and how far it went"
    ((why none_).startsWith "no 0.050000. " && ((why none_).splitOn "down to 0.005 mm").length == 2)
    (why none_)
  check "print: a reason that no finer accuracy changes stands alone"
    (why (← trial 0.03 false) == "no 0.050000") ""
  check "print: without time nothing finer is tried"
    (((why (← trial 0.03 true (limit := 0))).splitOn "take too long").length == 2) ""
  -- a rounded post that ends on a ball is refused at 0.2, a cone on its tip on an edge at each
  let post : Res Solid := do
    let s := Solid.block (vec (-9) (-9) 0) (vec 9 9 25)
    let s ← s.filleted (fun p => (p.x == 9 || p.x == -9) && (p.y == 9 || p.y == -9)) 1
    return s \ Solid.ball (vec 0 0 0) (97 / 5)
  let q ← ofResult post 0.2
  check "print: a rounded post that ends on a ball is written, finer where 0.2 is refused"
    (q.toOption.any fun p => p.made ≤ 0.2 && p.first.isSome == (p.made < 0.2)) (why q)
  let tip := Solid.block (vec 0 0 0) (vec 10 10 10) ∪
    Solid.frustum (vec 10 5 16) (vec 10 5 10) 3 0
  let t ← ofResult (.ok tip) 0.1
  check "print: a cone that stands with its tip on an edge is refused at each accuracy"
    ((why t).startsWith "two faces come so close" || (why t).startsWith "the body touches") (why t)

/-! ## The bytes -/

/-- The two formats read back. -/
def bytes (check : Check) : IO Unit := do
  let cube := box (0, 0, 0) (2, 3, 4)
  let b := stl #[cube]
  let corner (i k : Nat) : UInt32 := (number b (84 + 50 * i + 12 + 12 * k) 4).toUInt32
  check "print: an STL file has its header, its count and the corners of each triangle"
    (b.size == 84 + 50 * 12 && number b 80 4 == 12 && !b.extract 0 5 == "solid".toUTF8 &&
      (Array.range 12).all fun i =>
        let (p, _, _) := cube.tris[i]!
        (Float32.ofBits (corner i 0)).toFloat == cube.points[p]!.x) ""
  let name := "a <\"&'> é"
  let file := threeMf "t" "n" #[{ name, color := some 0xC8342B, shell := cube },
    { name := "b", color := none, shell := cube }]
  let model? := (file.toOption.bind entries).bind fun l =>
    (l.find? (·.1.endsWith ".model")).bind fun (_, x) => String.fromUTF8? x
  let count (w : String) : Nat := ((model?.getD "").splitOn w).length - 1
  check "print: a 3MF file has the three parts of a package, each with its sum"
    ((file.toOption.bind entries).any fun l => l.size == 3 && l[0]!.1 == "[Content_Types].xml") ""
  check "print: a 3MF file has one object for each body, in millimetres, its name written safely"
    (count "<object " == 2 && count "<item " == 2 && count "unit=\"millimeter\"" == 1 &&
      count "<triangle " == 24 &&
      count "<object id=\"1\" type=\"model\" name=\"a &lt;&quot;&amp;" == 1 &&
      count name == 0)
    ((model?.getD "").take 600).toString

/-! ## The form -/

/-- A window in the CAD layout whose picture shows a part with the bodies `names`. -/
def window (names : Array String) : State :=
  let s := CadLayoutUI.withSolid (CadLayoutUI.run1 (CadLayoutUI.window 1500 950) .cadLayout)
    "/w/a.lean"
  s.modifyCad "/w/a.lean" fun p =>
    let shape : Cad.Shape :=
      { bodies := names.map fun n => { name := n, shown := n, state := .drawn } }
    { p with dueAt := none, dueGen := none
             scene := some { id := 1, version := p.version, decl := `base, scene := shape } }

/-- A click on the target `name`. -/
def on (s : State) (name : String) : State :=
  CadPointer.click s (((PxTargets.find? s name).map PxRect.centre).getD (0, 0))

/-- The text `t` in the field `id` in place of what is there. -/
def write (s : State) (id t : String) : State :=
  let s := on s s!"form.field:{id}"
  let s := (Support.evs s #[.key (.ctrl 'a') {}].toList).1
  (Support.evs s (t.toList.map fun c => .key (.char c) {})).1

/-- What the view asks its worker for. -/
def job? (s : State) : Option Cad.PrintJob :=
  match (Ribbon.picture? s).bind (·.next?) with
  | some (.print _ j) => some j
  | _ => none

/-- The answer `r` of the worker to what the view waits for, which the shell sent as request 7. -/
def answer (s : State) (r : Cad.PrintEnd) : State :=
  let s := s.modifyCad "/w/a.lean" fun p => match p.next? with
    | some a => p.asked 7 a 0
    | none => p
  let p := (Ribbon.picture? s).getD {}
  (update s (.app (.cadPrinted "/w/a.lean" p.sid 7 p.writings r))).1

/-- The form and the question as a user meets them. -/
def form (check : Check) : IO Unit := do
  let line (s : State) : String := (s.form?.map (·.status.say)).getD "no form"
  let single := CadLayoutUI.run1 (window #[]) .cadExportPrint
  check "print form: a single solid has no choice of bodies"
    (single.form?.any fun f => f.spec.op == CadPrint.formOp &&
      !f.spec.fields.any (·.id == "bodies")) (line single)
  let s := CadLayoutUI.run1 (window #["core", "arm", "cap"]) .cadExportPrint
  check "print form: it opens with the document's folder and name"
    (s.form?.any fun f => f.values.text "folder" == "/w" && f.values.text "name" == "a") (line s)
  let again := CadLayoutUI.run1 (write s "name" "lid") .cadExportPrint
  let dropped := CadLayoutUI.run1 again .cadFormDrop
  check "print form: typed values are not dropped without a question"
    (again.overlay.isSome && (again.form?.any (·.values.text "name" == "lid")) &&
      dropped.form?.any (·.values.text "name" == "a")) (line again)
  let all := on s "form.ok"
  check "print form: OK asks for all bodies, a file each, 3MF within 0.05 mm, and stays open"
    ((job? all).any (fun j => j.only.isEmpty && !j.joined && j.format == .threeMf &&
        j.deviation == (0.05 : Float).toBits && j.folder.toString == "/w" && j.name == "a") &&
      line all == CadPrint.workText) s!"{repr (job? all)} {line all}"
  -- some bodies, one file, STL, an own accuracy, another place
  let pick (s : State) (field option : String) : State :=
    on (on s s!"form.choice:{field}") s!"form.option:{field}.{option}"
  let t := pick (pick (pick (pick s "bodies" "chosen") "files" "joined") "format" "stl")
    "accuracy" "own"
  let t := on t s!"form.check:{CadPrint.bodyId "arm"}"
  let t := write (write (write t "own" "0.02") "folder" "out") "name" "lid.stl"
  check "print form: the chosen bodies in one STL file, with an own accuracy, in another folder"
    ((job? (on t "form.ok")).any fun j =>
      j.only == #["core", "cap"] && j.joined && j.format == .stl &&
      j.deviation == (0.02 : Float).toBits && j.folder.toString == "/w/out" && j.name == "lid")
    s!"{repr (job? (on t "form.ok"))} {line t}"
  let wrong := on (write t "own" "0") "form.ok"
  check "print form: an accuracy of 0 is refused in the form" ((job? wrong).isNone) (line wrong)
  let slash := on (write t "name" "a/b") "form.ok"
  check "print form: a name with a slash is refused in the form" ((job? slash).isNone) (line slash)
  -- typing goes on, and Cancel stops the work
  let stopped := on all "form.cancel"
  check "print form: Cancel stops the work and closes the form"
    (stopped.form?.isNone && (job? stopped).isNone) (line stopped)
  let late := (update stopped (.app (.cadPrinted "/w/a.lean" 0 0 1 (.made #[])))).1
  check "print form: an answer after Cancel is not shown" late.overlay.isNone ""
  let refused := answer all (.refused "the body “arm”: the surface has a gap")
  check "print form: a refusal stays in the form as a sentence, and OK works again"
    (line refused == "the body “arm”: the surface has a gap" &&
      (job? (on refused "form.ok")).isSome) (line refused)
  -- the question
  let file (p : String) (found : Found) : Cad.PrintFile :=
    { path := p, bytes := 684, brief := #["closed, thinnest wall about 2 mm"]
      words := #["12 triangles.", "This is an estimate."], found }
  let made := answer all (.made #[file "/w/a-core.3mf" .absent, file "/w/a-arm.3mf" .absent])
  let d (s : State) : Dialog := (s.dialog?).getD { title := "", buttons := #[] }
  check "print: the files are told before anything is written, and the form is closed"
    (made.form?.isNone && (d made).buttons[0]?.any (·.1 == "Write") && (d made).sel == 0 &&
      (d made).body.contains "a-core.3mf (684 bytes): closed, thinnest wall about 2 mm")
    s!"{(d made).body}"
  check "print: what a user looks for comes first, and what is true of each file is said once"
    ((d made).body.toList.drop 2 == ["a-core.3mf (684 bytes): closed, thinnest wall about 2 mm",
      "a-arm.3mf (684 bytes): closed, thinnest wall about 2 mm", "", "Each file:", "12 triangles.",
      "This is an estimate."]) s!"{(d made).body}"
  let old : Found := .file { dev := 1, ino := 2, size := 3, mtime := (4, 5) }
  let again := answer all (.made #[file "/w/a-core.3mf" .absent, file "/w/a-arm.3mf" old])
  let body := "\n".intercalate (d again).body.toList
  check "print: a file that is there is named, and Enter does not replace it"
    ((d again).buttons[0]?.any (·.1 == "Replace") && (d again).sel == 1 &&
      (body.splitOn "“a-arm.3mf” already exists").length == 2) body
  let go := (Support.evs made [.key .enter {}]).1
  let save? := (Ribbon.picture? go).bind (·.next?)
  check "print: Write writes the files that were shown"
    (save?.any fun a => a matches .printSave _ _ #[.absent, .absent]) s!"{repr save?}"
  let done := answer go (.saved #["/w/a-core.3mf", "/w/a-arm.3mf"])
  check "print: the message says how many files were written"
    (done.message == "2 files written to /w") done.message
  let half := answer go (.refused "a-arm.3mf changed on the disk" #["/w/a-core.3mf"])
  check "print: when a file cannot be written the dialog names those that were"
    ((d half).body.contains "/w/a-core.3mf") s!"{(d half).body}"
  -- the names of the files
  let j : Cad.PrintJob := { decl := `base, name := "a", folder := "/w", format := .stl,
                            joined := false }
  let paths := CadPrint.pathsOf j #["x/../y", "X_.._y", "z"]
  check "print: a body's name cannot leave the folder, and no two files have one name"
    (paths.map (·.toString) == #["/w/a-x_.._y.stl", "/w/a-X_.._y-2.stl", "/w/a-z.stl"]) s!"{paths}"

/-- Export STEP as a user meets it: the same form without the fields for a printer. -/
def step (check : Check) : IO Unit := do
  let line (s : State) : String := (s.form?.map (·.status.say)).getD "no form"
  let s := CadLayoutUI.run1 (window #["core", "arm", "cap"]) .cadExportStep
  let ids := (s.form?.map fun f => f.spec.fields.map (·.id)).getD #[]
  check "step form: bodies, files, folder and name, and no field for a printer"
    (["bodies", "files", "folder", "name"].all ids.contains &&
      ["format", "accuracy", "own"].all (!ids.contains ·)) s!"{ids}"
  let all := on s "form.ok"
  check "step form: OK asks for all bodies, a STEP file each, and stays open"
    ((job? all).any (fun j => j.only.isEmpty && !j.joined && j.format == .step &&
        j.folder.toString == "/w" && j.name == "a") && line all == CadPrint.stepWorkText)
    s!"{repr (job? all)} {line all}"
  let paths := ((job? all).map (CadPrint.pathsOf · #["core", "arm", "cap"])).getD #[]
  check "step form: each file has the name of its body"
    (paths.map (·.toString) == #["/w/a-core.step", "/w/a-arm.step", "/w/a-cap.step"]) s!"{paths}"
  let pick (s : State) (field option : String) : State :=
    on (on s s!"form.choice:{field}") s!"form.option:{field}.{option}"
  let t := on (pick (pick s "bodies" "chosen") "files" "joined")
    s!"form.check:{CadPrint.bodyId "arm"}"
  let some two := job? (on (write t "name" "lid.STP") "form.ok")
    | check "step form: two bodies in one file" false (line t)
  check "step form: the chosen bodies in one file, and an ending that was typed is not doubled"
    (two.only == #["core", "cap"] && two.joined && two.name == "lid") s!"{repr two}"
  let hidden := (window #["core", "arm", "cap"]).modifyCad "/w/a.lean" (·.withHidden #["arm"])
  check "step form: with a hidden body it offers those in the picture"
    ((job? (on (CadLayoutUI.run1 hidden .cadExportStep) "form.ok")).any
      (·.only == #["core", "cap"])) ""
  -- what is said of a file
  let said (j : Cad.PrintJob) (left : Array String) (fitted : Bool) : String :=
    let (b, w) := CadPrint.stepWords j 9 left fitted
    "\n".intercalate (b ++ w).toList
  let one : Cad.PrintJob := { decl := `base, name := "a", folder := "/w", format := .step }
  let has (t w : String) : Bool := (t.splitOn w).length > 1
  let good := said one #[] false
  let bad := said one #["whether an edge is on its torus"] false
  let fits := said one #["the surfaces"] true
  check "step: checked only when nothing was left open"
    (good.startsWith "checked\n" && has good "Checked: leancad read the file back" &&
      has good "They agree within 1.E-9 mm." && bad.startsWith "not checked\n" &&
      fits.startsWith "not checked\n" && has fits "- the surfaces" &&
      !has bad "Checked:" && !has fits "Checked:") (good ++ bad ++ fits)
  check "step: a file with several bodies says how many of them it holds"
    (has (said two #[] false) "The file holds 2 of 3 bodies." && !has good "The file holds") ""
  -- the question and the refusal
  let file (p : String) (l : Array String) : Cad.PrintFile :=
    let (brief, words) := CadPrint.stepWords { one with bodies := 2, joined := false } 7 l false
    { path := p, bytes := 684, brief, words }
  let made := answer all (.made #[file "/w/a-core.step" #[], file "/w/a-arm.step" #["a torus"]])
  let body := ((made.dialog?).map (·.body)).getD #[]
  check "step: before anything is written the question says which file is checked"
    (made.form?.isNone && body.contains "a-core.step (684 bytes): checked" &&
      body.contains "a-arm.step (684 bytes): not checked" &&
      made.dialog?.any (·.title == "Export STEP")) s!"{body}"
  let refused := answer all (.refused "the body “arm”: nothing is left of it")
  check "step: a refusal stays in the form as a sentence"
    (line refused == "the body “arm”: nothing is left of it" && refused.overlay.isNone)
    (line refused)

open LeanKernel CadView.Cad in
/-- The STEP files of bodies: a file for each has the one body under its name. -/
def stepFiles (check : Check) : IO Unit := do
  match Solid.split (Solid.block (vec 0 0 0) (vec 4 4 4)) (Solid.halfSpace (vec 0 0 1) 2) "cut" with
  | .error e => check "step: a part of two bodies" false (toString e)
  | .ok p => for x in p.list do
    match SeveralStep.ofChosen x.name [x] with
    | .error e => check s!"step: the file of the body {x.name}" false (toString e)
    | .ok (text, v) =>
      check s!"step: the file of one body holds one solid with its name, checked ({x.name})"
        ((text.splitOn "MANIFOLD_SOLID_BREP('").length == 2 && v.left.isEmpty &&
          (text.splitOn s!"MANIFOLD_SOLID_BREP('{x.name}'").length == 2) s!"{v.left}"

-- The entry points of the exports have the types with which the CAD worker evaluates them.
run_meta do
  for (n, ty) in [(``CadView.Cad.SeveralStep.files, Ideil.Engine.StepAnswer.filesType),
      (``CadView.Cad.Print.files, Ideil.Engine.PrintAnswer.filesType)] do
    unless (← Lean.getConstInfo n).type == ty do
      throwError "{n} does not have the type that the CAD worker evaluates"

/-- Files written from a Lean file. -/
def saved (check : Check) : IO Unit := do
  let names := #["a b", "a_b", "Cap", "cap", "a_b-2"]
  let stems := stems "p" names
  check "print: from a script no two bodies get one file, also where case does not count"
    (stems == #["p-a_b", "p-a_b-2", "p-Cap", "p-cap-2", "p-a_b-2-2"]) s!"{stems}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  surfaces check
  parts check
  overlapping check
  finer check
  bytes check
  form check
  step check
  stepFiles check
  saved check

end LeanTests.CadPrint
