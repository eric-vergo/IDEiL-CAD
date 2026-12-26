/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Which terms keep the trust in the marks of splits and copies

leancad marks what a split or a copy decided or rounded by a note in the recipe, and a file can lose
that note. This file checks the functions beside which the scan of `#cad` trusts such a note
(`CadView.Cad.allowed`): each function on the list that is given a solid or a body has an entry in
`keeps`, by which the mark of what it was given stays, and gives solids or bodies. Then it asks the
scan about parts, those that people and the forms write and those that lose a mark. No `#cad`
command runs.

## Tags

CAD, exact arithmetic, label, test
-/

open Lean Meta LeanKernel Solid CadView.Cad

/-- A block that is marked rounded. -/
def marked : Solid := (block (vec 0 0 0) (vec 4 4 4)).withMark .rounded

/-- An exact solid away from it. -/
def far : Solid := block (vec 90 0 0) (vec 91 1 1)

/-- The marked block as a part of one body. -/
def held : Bodies := marked.bodies "held"

/-- A plane for a mirror. -/
def wall : FaceFrame := ⟨vec 9 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩

/-- A tool that goes through the marked block. -/
def low : Solid := halfSpace (vec 0 0 1) 2

/-- True if `s` is no exact solid by its mark. -/
def weakSolid (s : Res Solid) : Bool := s.toOption.any (·.exactness != .exact)

/-- True if `b` has as many as `n` bodies and none of them is exact by its mark. -/
def weakBodies (b : Res Bodies) (n : Nat) : Bool :=
  b.toOption.any fun b => b.list.length == n && b.list.all (·.solid.exactness != .exact)

/-- A block from which the feature `h` took a hole away. -/
def hole : Solid :=
  .diff (block (vec 0 0 0) (vec 4 4 4)) (.called (cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)) "h")

/-- That block with a mark around the whole, and with one on the hole alone. -/
def holed : List Solid :=
  [hole.withMark .rounded, match hole with
    | .diff a b => .diff a (b.withMark .rounded)
    | s => s]

/-- For each function of `allowed` that is given a solid or a body, whether the mark stays. -/
def keeps : List (Name × Bool) := [
  (``Solid.union, weakSolid (.ok (.union far marked)) && weakSolid (.ok (.union marked far))),
  (``Solid.inter, weakSolid (.ok (.inter far marked)) && weakSolid (.ok (.inter marked far))),
  (``Solid.diff, weakSolid (.ok (.diff far marked)) && weakSolid (.ok (.diff marked far))),
  (``Solid.moved, weakSolid (marked.moved (vec 1 2 3))),
  (``Solid.tagged, weakSolid (.ok (marked.tagged "t"))),
  (``Body.of, (Body.of "b" marked).solid.exactness != .exact),
  (``Bodies.mk, weakBodies (.ok (Bodies.mk [.of "b" marked])) 1),
  (``Solid.bodies, weakBodies (.ok held) 1),
  (``Res.whole, weakBodies (Res.whole (.ok marked)) 1),
  (``Cutter.mk, weakBodies ((block (vec 0 0 0) (vec 4 4 4)).split
    { solidFor := fun _ => .ok (low.withMark .rounded), carried := fun _ => [] } "f") 2),
  (``Bodies.splitAs, weakBodies (.ok (held.splitAs low "f" ["held"])) 2),
  (``Bodies.split, weakBodies (held.split low [] "f") 2),
  (``Solid.split, weakBodies (marked.split low "f") 2),
  (``Bodies.splitEach, weakBodies (held.splitEach [("a", low)] [] "f") 2),
  (``Solid.splitEach, weakBodies (marked.splitEach [("a", low)] "f") 2),
  (``Bodies.keep, weakBodies (held.keep ["held"]) 1),
  (``Bodies.without, weakBodies ((Bodies.mk [.of "far" far, .of "held" marked]).without ["far"]) 1),
  (``Bodies.withBody, weakBodies (held.withBody marked "f") 2),
  (``Solid.withBody, weakBodies (marked.withBody marked "f") 2),
  (``Solid.cutCopies, weakSolid (marked.cutCopies far (.along (vec 1 0 0) 9 2) [] "f") &&
    weakSolid (far.cutCopies marked (.along (vec 1 0 0) 9 2) [] "f")),
  (``Solid.joinCopies, weakSolid (marked.joinCopies far (.along (vec 1 0 0) 9 2) [] "f") &&
    weakSolid (far.joinCopies marked (.along (vec 1 0 0) 9 2) [] "f")),
  (``Solid.copied, weakSolid (marked.copied (.along (vec 1 0 0) 9 2) [] "f")),
  (``Solid.mirrored, weakSolid (marked.mirrored wall true "f") &&
    weakSolid (marked.mirrored wall false "f")),
  (``Solid.copiedApart, weakBodies (marked.copiedApart (.along (vec 1 0 0) 9 2) [] "f") 2),
  (``Solid.mirroredApart, weakBodies (marked.mirroredApart wall "f") 2),
  (``Bodies.copied, weakBodies (held.copied (.along (vec 1 0 0) 9 2) [] [] "f") 2),
  (``Bodies.mirrored, weakBodies (held.mirrored wall [] true "f") 2 &&
    weakBodies (held.mirrored wall [] false "f") 1),
  (``Solid.cutAlong, weakSolid (marked.cutAlong far (vec 1 0 0) 9 2 (name := "f")) &&
    weakSolid (far.cutAlong marked (vec 1 0 0) 9 2 (name := "f"))),
  (``Solid.joinAlong, weakSolid (marked.joinAlong far (vec 1 0 0) 9 2 (name := "f")) &&
    weakSolid (far.joinAlong marked (vec 1 0 0) 9 2 (name := "f"))),
  (``Solid.copiedAlong, weakSolid (marked.copiedAlong (vec 1 0 0) 9 2 (name := "f"))),
  (``Solid.apartAlong, weakBodies (marked.apartAlong (vec 1 0 0) 9 2 (name := "f")) 2),
  (``Bodies.copiedAlong, weakBodies (held.copiedAlong (vec 1 0 0) 9 2 (name := "f")) 2),
  (``Solid.cutAround, weakSolid (marked.cutAround far .z 2 (name := "f")) &&
    weakSolid (far.cutAround marked .z 2 (name := "f"))),
  (``Solid.joinAround, weakSolid (marked.joinAround far .z 2 (name := "f")) &&
    weakSolid (far.joinAround marked .z 2 (name := "f"))),
  (``Solid.copiedAround, weakSolid (marked.copiedAround .z 2 (name := "f"))),
  (``Solid.apartAround, weakBodies (marked.apartAround .z 2 (name := "f")) 2),
  (``Bodies.copiedAround, weakBodies (held.copiedAround .z 2 (name := "f")) 2),
  (``Solid.cutSixWays, weakSolid (marked.cutSixWays far (name := "f")) &&
    weakSolid (far.cutSixWays marked (name := "f"))),
  (``Solid.repeated, holed.all fun s => weakSolid (s.repeated ["h"] (.along (vec 1 0 0) 1 2) [] "f")),
  (``Solid.repeatedAlong, holed.all fun s =>
    weakSolid (s.repeatedAlong ["h"] (vec 1 0 0) 1 2 (name := "f"))),
  (``Solid.repeatedAround, holed.all fun s =>
    weakSolid (s.repeatedAround ["h"] ⟨vec 2 2 0, vec 0 0 1⟩ 4 (name := "f"))),
  (``Solid.repeatedSixWays, holed.all fun s =>
    weakSolid (s.repeatedSixWays ["h"] (vec 2 2 2) (name := "f")))]

/-- The functions that the scan is asked about. -/
def judged : List Name := allowed.toList

/-- The functions below which the scan leaves something out. -/
def excepted : List (Name × List Name) := ownMark

/-- True if the type `t` mentions a solid, bodies or what splits them. -/
def ofSolids (t : Expr) : Bool :=
  (t.find? fun e => [``Solid, ``Body, ``Bodies, ``Cutter].any e.isConstOf).isSome

/-! ## Parts that keep the trust -/

def cube : Res Solid := feature do return block (vec (-3) (-3) (-3)) (vec 3 3 3)
def peg : Res Solid := feature do return cylinder (vec 2 0 (-9)) (vec 2 0 9) (1 / 2)
def x1 : Res Bodies := feature do (← cube).split (halfSpace (vec 1 0 0) (-1))
def x2 : Res Bodies := feature do
  (← x1).splitEach [("up", .plane (vec 0 0 1) (vec 0 0 1)), ("in", halfSpace (vec 0 1 0) (1 / 2))]
    (only := ["x1.inside"])
def beside : Res Bodies := feature do (← x2).withBody (ball (vec 0 0 0) 1)
def few : Res Bodies := feature do (← x2).keep ["x1.outside"]
def leftBodies : Res Bodies := suppressed x2 <| feature do (← x2).without ["x1.outside"]
def row : Res Solid := feature do return (← (← cube).cutAlong (← peg) (vec 0 1 0) 2 3) ∪ ball (vec 0 0 0) 1
def rows : Res Bodies := feature do (← x1).copiedAlong (vec 1 0 0) 9 3 (only := ["x1.inside"])
def twin : Res Solid := feature do (← peg).mirrored ⟨vec 0 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩
def eight : Res Solid := feature do (← cube).cutAround (← peg) .z 8
def six : Res Solid := feature do (← cube).cutSixWays (cylinder (vec 1 1 2) (vec 1 1 9) (1 / 4))
def bore : Res Solid := feature do return (← cube) \ cylinder (vec 1 1 2) (vec 1 1 9) (1 / 4)
def bores : Res Solid := feature do (← bore).repeatedSixWays ["bore"]
def boreRing : Res Solid := feature do (← bore).repeatedAround ["bore"] .z 4
def four : Res Bodies := feature do (← x1).copiedAround ⟨vec 9 9 0, vec 0 0 1⟩ 4

/-- The six ways into a cube, each by a profile turned round its axis. -/
def ways : List (String × Cutter) :=
  [("right", .revolved (0, 2) [.to (4, 2)] (a := vec 1 0 0)),
    ("up", .revolved (0, 1) [.arc (0, 0) false (1, 0), .to (5, 0)])]
def parted : Res Bodies := feature do (← cube).splitEach ways
def kept : Res Bodies := feature do (← parted).keep ["parted.right.up", "parted.core"]

/-! ## Parts that lose it -/

/-- A frame from a face, an axis from an edge: nothing in the recipe says how exact they are. -/
def onFace : Res Solid := feature do
  (← peg).mirrored (← (← cube).faceFrame (.face "cube.top"))
def framedSplit : Res Bodies := feature do
  let f ← (← cube).faceFrame (.face "cube.top")
  (← cube).split (.plane (f.offset (-1)).o f.k)
/-- Ways of which one has a rounded number. -/
def roundedWay : Res Bodies := feature do
  (← cube).splitEach [("up", .revolved (0, (Angle.ofDegrees 40).cos) [.to (5, 0)])]
def keptOfRounded : Res Bodies := feature do (← roundedWay).keep ["roundedWay.core"]
def withoutOfRounded : Res Bodies := feature do (← roundedWay).without ["roundedWay.core"]

def seven : Res Solid := feature do (← cube).cutAround (← peg) .z 7
def sevenAgain : Res Solid := feature do (← bore).repeatedAround ["bore"] .z 7
/-- Holes repeated in bodies: which bodies they go through is read from boundaries. -/
def boresOfBodies : Res Bodies := feature do ((← bore).bodies "b").repeatedSixWays ["bore"]
/-- An angle of its own. -/
def aslant : Res Solid := feature do (← cube).cutAround (← peg) .z 2 (angle := 50)
/-- A number of copies that is not written in the call. -/
def counted (n : Nat) : Res Solid := feature do (← cube).cutAround (← peg) .z n
def fourTimes : Res Solid := counted 4
/-- The function without its arguments. -/
def passed : Res Solid := do
  let c ← cube
  let f := @Solid.cutAround
  f c c .z 4 (name := "f")
def bared : Res Solid := do return (← eight).bare
/-- The notes taken off by the file. -/
def strip : Solid → Solid
  | .note _ s => strip s
  | .union a b => .union (strip a) (strip b)
  | .inter a b => .inter (strip a) (strip b)
  | .diff a b => .diff (strip a) (strip b)
  | s => s
def stripped : Res Solid := do return strip (← row)
/-- A block as large as the box of another solid. -/
def stock : Res Solid := do
  let some b := (← row).extent | refuse .invalid "no box"
  return block (vec 0 0 0) (vec 1 1 (.ofRat b.hi.1))
def again : Res Solid := do
  return ball (vec 0 0 0) (.ofRat (← row).surfsOf.length)
def loose : Res Bodies := do return ⟨(← x1).list.map fun x => .of x.name x.solid.bare⟩
def raised : Res Solid := do return (← row).renoted fun n => { n with mark := .exact }
/-- One of two solids, chosen by whether a split is refused. -/
def chosen : Res Solid := do
  match x1 with
  | .ok _ => return ball (vec 0 0 0) 1
  | .error _ => return ball (vec 0 0 0) 2
def caught : Res Solid := tryCatch (do discard x1; cube) fun _ => peg
/-- One body as a tool, which may miss another body because it was decided wrongly. -/
def asTool : Res Bodies := do
  (Bodies.mk [.of "far" far, .of "cube" (← cube)]).split (← (← x1).body "x1.inside") [] "f"
/-- The name of a body as a number. -/
def byName : Res Solid := do return ball (vec 0 0 0) (.ofRat (← x1).names.length)

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  for n in judged do
    let some ci := env.find? n | logError m!"{n}: is no function"
    unless trustedConst env n do logError m!"{n}: is not of leancad or of Lean"
    unless (moduleOf? env n).any isKernel do continue
    let given ← forallTelescope ci.type fun xs _ => xs.anyM fun x => do
      let d ← x.fvarId!.getDecl
      return !d.binderInfo.isInstImplicit && ofSolids d.type
    let some kept := keeps.lookup n | if given then logError m!"{n}: is given a solid and not in keeps"
    unless kept do logError m!"{n}: loses a mark"
    unless ofSolids ci.type.getForallBody do logError m!"{n}: gives something else than solids"
  for (n, _) in keeps do
    unless judged.contains n do logError m!"{n}: in keeps, but not allowed"
  -- what reads numbers off a boundary, or decides by one, and has no mark for it
  for n in [``Solid.faceFrame, ``Solid.faceFrameTold, ``Solid.faceAxis, ``Solid.edgeAxis,
      ``Solid.edgeFrame, ``Solid.drilledOn, ``Solid.drilled, ``Bodies.cutBy, ``Bodies.keptIn,
      ``Bodies.joinTo, ``Bodies.body] do
    if judged.contains n || (excepted.any (·.1 == n)) then logError m!"{n}: has no mark to trust"
  let hits (n : Name) : MetaM (Array Name) := return (← scan env (mkConst n)).hits.map (·.1.name)
  for n in [``cube, ``x1, ``x2, ``beside, ``few, ``leftBodies, ``row, ``rows, ``twin, ``eight, ``four,
      ``six, ``bores, ``boreRing, ``parted, ``kept] do
    unless (← hits n).isEmpty do logError m!"{n}: loses the trust by {← hits n}"
  for n in [``seven, ``sevenAgain, ``boresOfBodies, ``aslant, ``fourTimes, ``passed, ``bared, ``stripped, ``stock, ``again, ``loose,
      ``raised, ``chosen, ``caught, ``asTool, ``byName,
      ``onFace, ``framedSplit, ``roundedWay, ``keptOfRounded, ``withoutOfRounded] do
    if (← hits n).isEmpty then logError m!"{n}: keeps the trust"
  -- a field taken out by its place names no function
  let part := mkApp (mkConst ``Bodies.mk) (.proj ``Bodies 0 (.app (mkConst ``Inhabited.default [1]) (mkConst ``Bodies)))
  if allowedOnly env #[] #[part] then logError "a field by its place: keeps the trust"
  unless (← Core.getMessageLog).hasErrors do logInfo "CAD allowed list controls passed"
