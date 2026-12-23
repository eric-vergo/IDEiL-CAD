/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Lofts: what Lean's kernel accepts for a term, and the scene

* The recipe of each kind of loft goes to bytes and back, and Lean's kernel accepts it for the term.
  It accepts none for a term with another height, skin, matching or end.
* The answer of the measuring program holds the volume that leancad's own printed bounds hold.
* A loft with solids has bounds and a scene. A refused loft in it is refused.
* The scene has a face for each wall and two ends, and every triangle is on it.
-/

open LeanKernel CadView CadView.Cad CadView.Cad.Measure Lean Elab

def build : ByteArray := ⟨Array.replicate 32 17⟩

def outlines : List Loft.Outline := [.square 40 0, .circle 15 40, .regular 6 25 80]

/-- The bytes of the call of `LeanKernel.Loft.through` that `e` is. -/
def bytesOf (e : Expr) : TermElabM ByteArray := do
  let some call ← Meta.whnfUntil e ``Loft.through | throwError "no call"
  let r ← unsafe Meta.evalExpr LoftRecipe (mkConst ``LoftRecipe)
    (mkAppN (mkConst ``LoftRecipe.mk) call.getAppArgs)
  let some bytes := loftPayload? ⟨build, r⟩ | throwError "no bytes"
  let some back := loftRequest? bytes | throwError "not read back"
  unless loftPayload? back == some bytes do throwError "another request was read back"
  return bytes

/-- Whether the kernel accepts the recipe within `ms` milliseconds. -/
def accepts (e : Expr) (bytes : ByteArray) (ms : Nat) : CoreM Bool :=
  onThread do
    let some call ← (Meta.whnfUntil e ``Loft.through).run' | throwError "no call"
    Budget.within ((← IO.monoMsNow) + ms) fun b =>
      return (← (bindLoft b build e call bytes).run).isOk

run_cmd Command.liftTermElabM do
  let terms ← #[← `(Loft.through outlines), ← `(Loft.through outlines (skin := .straight)),
    ← `(Loft.through outlines (matching := .byDirection)),
    ← `(Loft.through outlines (below := .square)),
    ← `(Loft.through outlines (below := .square) (above := .leaning 20 (hold := 8))),
    ← `(Loft.through [.square 40 0, .square 20 40] (matching := .starting [0, 1])),
    ← `(Loft.through [.square 40 0, .square 20 41] (matching := .starting [0, 1])),
    ← `(Loft.through [.square 40 0, .square 20 40] (matching := .inOrder)),
    ← `(Loft.through [.square 40 0, .square 20 40]
      (matching := .byHand [[0, 1, 2, 3], [1, 2, 3, 0]]))].mapM fun t => do
        instantiateMVars (← Term.elabTermEnsuringType t loftType)
  let bytes ← terms.mapM bytesOf
  for (e, i) in terms.zipIdx do
    -- (its own recipe, and that of the next one)
    for j in [i, (i + 1) % bytes.size] do
      let b := bytes[j]!
      unless (← accepts e b (if i == j then 60000 else 1000)) == (i == j) do throwError "term {i} with the recipe of term {j}"
  for b in bytes do
    let some r := loftRequest? b | throwError "request"
    let a : Attempt := ⟨1, 7, 9⟩
    let answer := loftBounds r.recipe.loft
    let some reply := loftReplyFrame? a r answer | throwError "reply"
    let some (.ok x) := loftReplyOf? a r reply | throwError "answer"
    let .ok y := answer | throwError "no bounds"
    unless x.lo ≤ y.lo && y.hi ≤ x.hi && x.told == y.told do throwError "other bounds"
    unless (loftReplyOf? ⟨2, 7, 9⟩ r reply).isNone do throwError "an answer to another attempt"

-- The word of the bounds for each kind of loft, from the answer of the measuring program to a recipe
-- that Lean's kernel accepted, and never from what this process computes. An outline's tilt and mark
-- are part of the recipe: the kernel refuses the recipe of the same outline without them.
run_cmd Command.liftTermElabM do
  let low : Term ← `(Loft.Outline.square 40 0)
  let kinds : Array (Term × Option Loft.Standing) := #[
    (← `(Loft.through [$low, .square 20 40] (skin := .straight)), some .proved),
    (← `(Loft.through [$low, .square 20 40]), some .proved),
    (← `(Loft.through [$low, .square 20 40, .square 30 80] (skin := .straight)), some .proved),
    (← `(Loft.through [.regular 7 40 0, .regular 7 25 40]), some .rounded),
    (← `(Loft.through [$low, .square 20 40] (matching := .byDirection)), some (.placed false)),
    (← `(Loft.through [$low, .circle 15 40]), some (.placed false)),
    (← `(Loft.through [$low, .regular 7 25 40]), some (.placed true)),
    (← `(Loft.through [$low, .square 20 40] (above := .square)), some .proved),
    (← `(Loft.through [$low, (Loft.Outline.square 20 40).withMark .rounded]), some .rounded),
    (← `(Loft.through [$low, (Loft.Outline.square 20 40).withMark .approximate]), none),
    (← `(Loft.through [$low, .square 20 40, .square 30 80]), some .proved),
    (← `(Loft.through [$low, .square 20 40] (above := .leaning 20)), none),
    (← `(Loft.through [$low, { Loft.Outline.square 20 40 with tilt := some ⟨10, (1, 0), (0, 0)⟩ }]), none)]
  for (t, expected?) in kinds do
    let e ← instantiateMVars (← Term.elabTermEnsuringType t loftType)
    let bytes ← bytesOf e
    unless ← accepts e bytes 60000 do throwError "the recipe of {t} is not accepted"
    let some r := loftRequest? bytes | throwError "request"
    for change in [fun (s : Loft.Outline) => { s with mark := if s.mark == .exact then .rounded else .exact },
        fun s => { s with tilt := if s.tilt.isSome then none else some ⟨5, (1, 0), (0, 0)⟩ }] do
      let other := { r with recipe.outlines := r.recipe.outlines.map change }
      let some changed := loftPayload? other | throwError "no bytes"
      if ← accepts e changed 1000 then throwError "{t} with another tilt or mark is accepted"
    let a : Attempt := ⟨1, 7, 9⟩
    let own := loftBounds r.recipe.loft
    let .ok x := own | throwError "no bounds on {t}"
    unless x.about == .loft do throwError "a word from this process for {t}"
    let some (.ok y) := (loftReplyFrame? a r own).bind (loftReplyOf? a r) | throwError "answer"
    let .stated s := y.about | throwError "no word for {t}"
    unless (match expected? with | some w => s == w | none => s matches .computed _) do
      throwError "{t}: {s.word}"
  -- (leancad refuses this one, and would have no word for it)
  let conic := Loft.Outline.path (10, 0) [.bend (10, 10) 1 (0, 10), .to (0, 0), .to (10, 0)] 30
  unless Loft.standing [.square 40 0, conic] matches .computed _ do throwError "a conic"
  logInfo "CAD lofts of each kind have their word"

#eval show IO Unit from do
  for (r, walls) in [(Loft.through outlines, 10), (Loft.through [.square 4 0, .square 2 4], 4)] do
    for divisions in [1, 100, 1000] do
      let bytes ← IO.ofExcept (View.loftBytesOf r divisions)
      let s ← IO.ofExcept ((Scene.decode bytes).mapError (·.text))
      unless s.faces.size == walls + 2 && s.faces.all (·.triangleCount > 0) && s.deviation == 0 do
        throw (IO.userError s!"scene with {s.faces.size} faces")
      unless (s.faces.filter (·.surface == "plane")).size == 2 do throw (IO.userError "the ends")
  -- a loft with solids: its curved and its flat parts, and bounds about a loft
  let bored : Loft.Built := (Loft.through [.square 4 0, .circle 1 4]).built \
    Solid.cylinder (vec 0 0 (-1)) (vec 0 0 6) (1 / 2)
  let s ← IO.ofExcept ((Scene.decode (← IO.ofExcept (View.builtBytesOf bored 250))).mapError (·.text))
  unless s.faces.map (·.surface) == #["loft", "plane"] && s.edges.size > 0 do
    throw (IO.userError s!"the faces {s.faces.map (·.surface)} of a loft with solids")
  let b ← IO.ofExcept (builtBounds bored)
  unless b.about == .loft && 0 < b.lo && b.lo < b.hi do throw (IO.userError "bounds of it")
  unless builtBounds ((Loft.through [.square 4 0]).built ∪ Solid.ball (vec 0 0 0) 1) matches .error _ do
    throw (IO.userError "a refused loft with a solid has bounds")
  let refused := View.loftBytesOf (Loft.through [.square 4 0]) 10
  unless refused matches .error _ do throw (IO.userError "a loft through one outline has a scene")
  IO.println "CAD lofts passed"

set_option cad.evaluate false in
#cad Loft.through outlines
set_option cad.evaluate false in
#cad (Loft.through outlines).built ∪ Solid.ball (vec 0 0 0) 1

-- a value is read only with the type that its definition has, and the faces of a loft have no links
run_cmd do
  let env ← getEnv
  let rs := records env
  unless rs.map (fun r => (r.loft, r.built)) == #[(true, false), (true, true)] do
    throwError "the records of the lofts"
  for r in rs do
    unless evalWith env {} r.decl r.result (fun _ => ()) matches .error _ do throwError "a loft as a solid"
    unless (← Source.links env {} #[] r.decl) matches .error _ do throwError "links of a loft"
  unless evalLoft env {} rs[1]!.decl false (fun _ => ()) matches .error _ do throwError "another type"
  logInfo "CAD lofts keep their type"

/-- A length from floating point, cut to three places. -/
def third : Rat := mkRat (Float.sqrt 10 * 1000).floor.toUInt64.toNat 1000

-- a number from floating point has its note, in the term and in a definition, and leancad's own
-- work on a loft with exact numbers has none
run_cmd do
  let words := "for a recipe that can hold rounded numbers"
  for (t, noted) in [(← `(Loft.through [.square 4 0, .square 2 4]), false),
      (← `((Loft.through [.square 4 0, .square 2 4]).built), false),
      (← `(Loft.through [.square (Surd.ofRat third) 0, .square 2 4]), true),
      (← `((Loft.through [.square (Surd.ofRat third) 0, .square 2 4]).built), true),
      (← `(Loft.through [.square 4 0, .square 2 (mkRat (Float.floor 4.5).toUInt64.toNat 1)]),
        true)] do
    let before := (← get).messages
    modify ({ · with messages := {} })
    Command.elabCommand (← `(command| #cad $t))
    let said ← (← get).messages.toList.mapM (·.data.toString)
    modify ({ · with messages := before })
    unless said.any (·.startsWith "volume ") && said.any (·.contains words) == noted do
      throwError "{t}: {said}"
  logInfo "CAD lofts from floating point have their note"
