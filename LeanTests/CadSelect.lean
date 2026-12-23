/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Support.CadModel
import LeanTests.Support.Check

/-!
# A selected part after an edit

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadSelect.run`). A plate
with holes is edited as text; the scenes are the tessellator's (`Support.CadModel`). A selected part
is followed only where the source or its name says which one it is. Else it is given up, and the
view's sentence says how a name keeps it.

* with links: a dimension changed, a hole put in before and after, the selected hole deleted, a hole
  moved, the edge of a hole;
* without links: names, two holes with the same name, no name at all;
* an edge whose place among several is not steady;
* the change of a text and the ranges that it carries.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace LeanTests.CadSelect

open Ideil.UI.Cad
open LeanTests.Support (Check)
open LeanTests.Support.CadModel

/-- The scene of `m` as the version `v` of the document. -/
def factsOf (m : Model) (v : Nat) (linked := true) : Except String SceneFacts := do
  let shape ← m.shape
  return { id := v, version := v, text := m.text, shape,
           links? := if linked then some (m.links shape) else none }

/-- The parts `ps` of `a` selected, then the scene `b` shown. -/
def after (a b : SceneFacts) (ps : Array Part) : Selection :=
  (ps.foldl (fun (sel : Selection) p => sel.pick a p true) {}).settle b

/-- The rim of the hole at `x` in the side that looks along `z`. -/
def rim (s : Shape) (x : Nat) (z : Float) : Array Nat :=
  match bore s x, planeTo s ⟨0, 0, z⟩ with
  | #[a], #[b] => s.edgesBetween #[a, b]
  | _, _ => #[]

/-- Following with the links of both scenes, or without. -/
def followed (check : Check) : IO Unit := do
  let two : Model := {}
  let facts := do
    let a ← factsOf two 1
    let wide ← factsOf { two with length := 8 } 1
    let both ← factsOf { length := 9, holes := #[{ x := 1 }, { x := 3 }, { x := 6, y := 1 }] } 2
    let long ← factsOf { two with length := 8 } 2
    let before ← factsOf { length := 8, holes := #[{ x := 6, y := 1 }, { x := 1 }, { x := 3 }] } 2
    let behind ← factsOf { length := 8, holes := #[{ x := 1 }, { x := 3 }, { x := 6, y := 1 }] } 2
    let gone ← factsOf { two with holes := #[{ x := 1 }] } 2
    let moved ← factsOf { two with holes := #[{ x := 1 }, { x := 2 }] } 2
    return (a, wide, both, long, before, behind, gone, moved)
  match facts with
  | .error e => check "cad select: the kernel has the boundary of the plates" false e
  | .ok (a, wide, both, long, before, behind, gone, moved) =>
  let wall (sc : SceneFacts) (x : Nat) : Array Part := (bore sc.shape x).map .face
  let top (sc : SceneFacts) : Array Part := (planeTo sc.shape ⟨0, 0, 1⟩).map .face
  let edge (sc : SceneFacts) (x : Nat) : Array Part := (rim sc.shape x 1).map .edge
  let three (sc : SceneFacts) (x : Nat) : Array Part := wall sc x ++ top sc ++ edge sc x
  check "cad select: a wall, a side and a rim to select" ((three a 3).size == 3) ""
  for (what, a, b) in [("a dimension changed", a, long), ("a hole put in before", wide, before),
      ("a hole put in after", wide, behind)] do
    for x in [1, 3] do
      let sel := after a b (three a x)
      check s!"cad select: {what}: the wall, the side and the rim of the hole at {x} stay selected"
        (sel.shown == three b x && sel.note.isEmpty && sel.picked.size == 3)
        s!"{repr sel.shown}, not {repr (three b x)}: {sel.note}"
  let sel := after wide both (wall wide 3)
  check "cad select: two edits at once, one on each side of the hole: it is given up"
    (sel.shown.isEmpty && !sel.note.isEmpty) s!"{repr sel.shown}"
  let sel := after a gone (wall a 3)
  check "cad select: the selected hole deleted: nothing is selected, and a sentence says so"
    (sel.shown.isEmpty && sel.picked.isEmpty && (sel.note.splitOn ".tagged \"bore\"").length == 2)
    s!"{repr sel.shown} {sel.note}"
  let sel := after a gone (wall a 1 ++ wall a 3)
  check "cad select: one of two selected holes deleted: the other stays"
    (sel.shown == wall gone 1 && !sel.note.isEmpty) s!"{repr sel.shown}"
  let sel := after a moved (wall a 3)
  check "cad select: a hole moved by its number stays selected"
    (sel.shown == wall moved 2 && sel.note.isEmpty) s!"{repr sel.shown} {sel.note}"
  -- an edge whose place is not steady
  let shaky (sc : SceneFacts) : SceneFacts :=
    { sc with shape := { sc.shape with
      edgeParts := sc.shape.edgeParts.map ({ · with steady := false }) } }
  check "cad select: the only edge between two faces is found, steady or not"
    ((after (shaky a) (shaky long) (edge a 3)).shown == edge long 3) ""
  -- the same rim as two edges
  let split (sc : SceneFacts) (steady : Bool) : SceneFacts := Id.run do
    let #[e] := rim sc.shape 3 1 | return sc
    let part := { sc.shape.edgeParts[e]! with steady }
    return { sc with shape := { sc.shape with
      edges := sc.shape.edges.push sc.shape.edges[e]!,
      edgeParts := (sc.shape.edgeParts.set! e part).push { part with nth := 1 } } }
  let second (sc : SceneFacts) : Array Part := #[.edge (sc.shape.edgeParts.size - 1)]
  let (a2, b2) := (split a true, split long true)
  check "cad select: the second of two steady edges is found again"
    ((after a2 b2 (second a2)).shown == second b2) ""
  let (a2, b2) := (split a false, split long false)
  check "cad select: of two edges that are not steady none is taken"
    ((after a2 b2 (second a2)).shown.isEmpty && !(after a2 b2 (second a2)).note.isEmpty) ""
  -- the links of the new scene are not there yet
  let waiting := after a { long with links? := none, linksDue := true } (wall a 3)
  check "cad select: while the links can still come the selection waits"
    (waiting.waits 2 && waiting.note.isEmpty) ""
  check "cad select: then it is there" ((waiting.settle long).shown == wall long 3) ""

/-- Following by the names and places alone. -/
def named (check : Check) : IO Unit := do
  let plate (n : Nat) (hs : Array (Nat × String)) (v : Nat) : Except String SceneFacts :=
    factsOf { length := n, holes := hs.map fun (x, name) =>
      { x, name, y := if x == 6 then 1 else 2 } } v (linked := false)
  let facts := do
    let a ← plate 4 #[(1, "left"), (3, "right")] 1
    let b ← plate 8 #[(6, "far"), (4, "right"), (1, "left")] 2
    let twins ← plate 4 #[(1, "bore"), (3, "bore")] 1
    let twins' ← plate 8 #[(1, "bore"), (3, "bore")] 2
    let triplets ← plate 8 #[(1, "bore"), (3, "bore"), (6, "bore")] 2
    let bare ← plate 4 #[(1, ""), (3, "")] 1
    let bare' ← plate 8 #[(1, ""), (3, "")] 2
    let bareMoved ← plate 8 #[(1, ""), (4, "")] 2
    return (a, b, twins, twins', triplets, bare, bare', bareMoved)
  match facts with
  | .error e => check "cad select: the kernel has the boundary of the named plates" false e
  | .ok (a, b, twins, twins', triplets, bare, bare', bareMoved) =>
  let wall (sc : SceneFacts) (x : Nat) : Array Part := (bore sc.shape x).map .face
  let try_ (what : String) (a b : SceneFacts) (x : Nat) (want : Array Part) : IO Unit :=
    let sel := after a b (wall a x)
    check s!"cad select: without links: {what}" (sel.shown == want &&
        sel.note.isEmpty == !want.isEmpty)
      s!"{repr sel.shown}, not {repr want}: {sel.note}"
  try_ "a named hole moved, others around it, is told by its name" a b 3 (wall b 4)
  try_ "of two holes with one name each is told while both stay" twins twins' 3 (wall twins' 3)
  try_ "a third with that name: none is taken" twins triplets 3 #[]
  try_ "a hole without a name that stayed in its place" bare bare' 3 (wall bare' 3)
  try_ "a hole without a name that moved is given up" bare bareMoved 3 #[]

/-- The change of a text. -/
def changes (check : Check) : IO Unit := do
  let old := "a\n  bore 1\n  bore 2\nz"
  let one : TextRange := ((1, 2), (1, 8))
  let two : TextRange := ((2, 2), (2, 8))
  let ranges (new : String) (r : TextRange) : Array TextRange :=
    ((Change.between old new).map (·.ranges r)).getD #[r]
  check "cad select: a line put in before a piece moves it"
    (ranges "a\n  new\n  bore 1\n  bore 2\nz" two == #[((3, 2), (3, 8))]) ""
  check "cad select: a line put in after a piece leaves it"
    (ranges "a\n  bore 1\n  bore 2\n  new\nz" one == #[one]) ""
  check "cad select: a number changed inside a piece keeps its start"
    ((ranges "a\n  bore 1\n  bore 25\nz" two).contains ((2, 2), (2, 9))) ""
  check "cad select: a deleted line takes its piece along"
    ((ranges "a\n  bore 2\nz" one).all (· != one) || (ranges "a\n  bore 2\nz" two) == #[one]) ""
  check "cad select: a text replaced whole keeps no piece" ((ranges "q\nq" two).isEmpty) ""

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  followed check
  named check
  changes check

end LeanTests.CadSelect
