/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Threads, pipes and smooth outlines in `#cad`

What a user sees for a shape that leancad computes in floating point: its volume with the word
"approximate" and never another label, its line beside other bodies, whose volumes are not added to
it, and the refusals.
The checks at the end look at the scene, at the STEP file and at the words of the state.
-/
set_option cad.timeout 600000 -- so that no message depends on how long leancad takes
open LeanKernel Solid

def head : Res Solid := feature do return block (vec (-8) (-8) (-6)) (vec 8 8 0)
def bolt : Res Loft.Built := feature do return (← head) ∪ (← Approx.thread 10 (3 / 2) 6)

#cad bolt

def elbow : Res Loft.Built := feature do Approx.pipe (.bent [vec 0 0 0, vec 20 0 0, vec 20 20 0] 6) 2

#cad elbow

#cad Approx.extruded [(10, 0), (0, 8), (-10, 0), (0, -8)] 0 4

/-- A wire beside an exact block. -/
def together : Res Bodies := feature do ((← head).bodies "head").beside "wire" (← elbow)

#cad together

/-- A thread that crosses itself. -/
def tight : Res Loft.Built := feature do Approx.thread 2 5 20

#cad tight

/-- A bend tighter than the pipe. -/
def kinked : Res Loft.Built := feature do Approx.pipe (.bent [vec 0 0 0, vec 20 0 0, vec 20 20 0] 2) 3

#cad kinked

/-- No edge of an approximate shape is rounded. -/
def softened : Res Loft.Built := feature do (← bolt).filletedOn [.edge "head.top" "head.left"] 1

#cad softened

/-- What a user can write does not pass for the answer about such a shape. -/
def pretends : Res Loft.Built := .error { kind := .invalid, why := "volume about 5, approximate" }

#cad pretends

/-! ### The scene, the file, and the state -/

open CadView CadView.Cad

private def fails (why : String) : IO Unit := throw (IO.userError why)

#eval show IO Unit from do
  let .ok b := bolt | fails "the bolt"
  -- the scene: named faces, curved and flat ones, and no bound
  let s ← IO.ofExcept ((Scene.decode (← IO.ofExcept (View.builtBytesOf b 8))).mapError (·.text))
  for t in ["bolt.crest", "bolt.flank", "bolt.root", "head.bottom"] do
    unless s.faces.any (·.tags.contains t) do fails s!"no face {t} in the scene"
  unless s.deviation == 0 && s.faces.any (·.surface == "loft") &&
      s.faces.any (·.surface == "plane") && s.edges.size > 0 do fails "the scene of the bolt"
  -- the words: no label but "approximate", for the bolt and for its line
  let .error words := Measure.builtBounds b | fails "a bolt has bounds"
  for t in [words, Measure.approximateLine b] do
    unless t.startsWith "volume about " && (t.splitOn ", approximate").length == 2 do fails t
    for w in ["guaranteed", "not proved", "computed bounds"] do
      if (t.splitOn w).length > 1 then fails s!"{w} in: {t}"
  -- the file: checked, and with the verdict that leancad has for surfaces of this kind
  let .ok e := elbow | fails "the pipe"
  let (_, _, left, fitted) ← IO.ofExcept (Step.ofBuilt "elbow" e)
  unless fitted && !left.isEmpty do fails s!"a file that claims to be compared: {left}"
  -- the bodies: no recipe for the measuring program, and a key of its own
  let .ok t := together | fails "the bodies"
  let some wire := t.list[1]? | fails "the wire"
  unless wire.shown.isSome && (Measure.bodyRecipe? wire).isNone do fails "the wire as a recipe"
  unless SeveralView.keyOf wire != SeveralView.keyOf { wire with shown := some b } do
    fails "two shapes with one key"
  IO.println "CAD approximate shapes passed"
