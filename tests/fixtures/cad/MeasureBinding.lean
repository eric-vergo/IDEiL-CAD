/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Command
import CadView.Cad.MeasureBind
import SketchSamples.Slot

/-!
# Binding the data for a CAD measurement

Use the ordinary evaluator once for each proposal. A different solid, a changed box with the
same volume, a different angle or a refused result cannot pass as the original expression.
-/

namespace MeasureBinding

open Lean LeanKernel Solid CadView.Cad CadView.Cad.Measure

private def build := ByteArray.mk (Array.replicate 32 17)
private def origin := vec 0 0 0
private def sample : Solid := block origin (vec 2 3 4)
private def changed : Solid := block origin (vec 2 3 5)
private def otherBox : Solid :=
  match sample with
  | .prim sides _ => .prim sides (some ⟨(0, 0, 0), (2, 3, 5)⟩)
  | s => s
private def namedBlock : Solid := .note ⟨.rounded, ["width", "高さ", "width"], [], false, [], false⟩ sample
private def otherNames : Solid := .note ⟨.rounded, ["width", "width", "高さ"], [], false, [], false⟩ sample
private def otherMark : Solid := .note ⟨.exact, ["width", "高さ", "width"], [], false, [], false⟩ sample
private def otherRemark : Solid :=
  .note ⟨.rounded, ["width", "高さ", "width"], [], false, ["loose"], false⟩ sample
private def otherNamed : Solid := .note ⟨.rounded, ["width", "高さ", "width"], [], true, [], false⟩ sample
private def nestedMarks : Solid :=
  .note ⟨.approximate, [], [], true, ["loose"], false⟩ (namedBlock ∪ otherMark)

-- `spawnWith` reads a result only from a definition declared with the type `solidType true`.
private def success : Except Refusal Solid := .ok sample
private def failureResult : Except Refusal Solid := .error "No solid"
private def badPart : Solid := sample ∪ ball origin 0
private opaque height : Surd := 4
private def hidden : Solid := block origin (vec 2 3 height)

-- Four is fixed by a proof. The equal candidate still needs the right box.
private opaque fixed : {x : Rat // x = 4} := ⟨4, rfl⟩
private opaque width : {x : Rat // x = 2} := ⟨2, rfl⟩
private def paired := block origin (vec (Surd.ofRat width.1) 3 (Surd.ofRat fixed.1))
private def constrained := block origin (vec 2 3 (Surd.ofRat fixed.1))
private def fromList : Nat := match ([4, 5] : List Nat).iter.step with
  | ⟨.yield _ x, _⟩ => x
  | _ => 0
private def fromEmpty : Nat := match ([] : List Nat).iter.step with
  | ⟨.done, _⟩ => 4
  | _ => 0
private def emptyStep := block origin (vec 2 3 (Surd.ofRat (fromEmpty : Rat)))
private def iterated := block origin (vec 2 3 (Surd.ofRat (fromList : Rat)))

private def slotSolid : Solid :=
  match SketchSamples.slot.solve with
  | .ok sol =>
    match sol.extrude 0 2 with
    | .ok s => s
    | .error _ => .refused default
  | .error _ => .refused default

private inductive Shade where
  | red | green | blue
  deriving DecidableEq, BEq, Ord

private def enumSize : Rat := if compare Shade.red Shade.blue == .lt then 2 else 1
private def enumBlock : Solid := block origin (vec (Surd.ofRat enumSize) 1 1)
private def eqBlock : Solid :=
  block origin (vec (if Shade.red = Shade.green then 2 else 1) 1 1)
private def beqBlock : Solid :=
  block origin (vec (if Shade.red == Shade.green then 2 else 3) 1 1)
private def indexBlock : Solid :=
  block origin (vec (Surd.ofRat (Shade.blue.ctorIdx + 2)) 1 1)
private def elseBlock : Solid :=
  block origin (vec (if Shade.red = Shade.blue then 1 else 5) 1 1)
private def listBlock : Solid :=
  block origin (vec (Surd.ofRat (((List.range 3).length : Nat) : Rat)) 1 1)
private def twenty : Rat := 20
private def ninety : Rat := 90
private def clipped : Solid :=
  block origin (vec 1 1 1) ∩ halfSpace (vec (-(degrees twenty).2) (degrees twenty).1 0) 0

private def nested : Solid :=
  block origin (vec 1 1 1) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

private def sloped : Solid :=
  block origin (vec 1 1 1) ∩ halfSpace (vec (-(Surd.ofRat (4 / 5))) (Surd.ofRat (3 / 5)) 0) 0

private def right : Solid :=
  block origin (vec 1 1 1) ∩ halfSpace (vec (-(degrees ninety).2) (degrees ninety).1 0) 0

-- Include all the surface fields and their orientation, with arbitrary data for quotation only.
private def radical : Surd := .ext (.flat ⟨[(13, -7/11), (5, 2)]⟩) 2 (.ext 4 5 6)
private def p := vec radical 2 3
private def q := vec 4 5 6
private def r := vec 7 8 9
private def t := vec 1 3 5
private def every : Solid :=
  .prim [(.plane p 2, true), (.sphere q 3, false), (.cyl r p 4, true), (.cone p r 5, false),
    (.torus r q 4 2, true), (.quad p q 1 2 3, false), (.tube p q r, true), (.trough r q p, false),
    (.wall q p r 6, false), (.horn p q r t, true), (.egg q r t p, false),
    (.husk p q r t true 3, false), (.plate r p q 1, true), (.eave p q t r, false),
    (.bead t q r p false, false), (.spun p q ⟨1, 2, 3, 4, 5, 6⟩, true),
    (.lathe r q (1, 2) (3, 4) (5, 6) 7, true), (.saddle p r q t, true)] none

private def refused : Solid :=
  .refused ⟨.invalid, "The part is empty.", [.number radical, .point p, .surf (.sphere q 4),
    .measure ⟨[(⟨1, [2], [⟨.over 3, 4, 5, 6, 7, 8⟩]⟩, 9)]⟩], none, some "slab"⟩

private def awkward : Solid := .diff (.union every refused) (.inter sample changed)

private def proposal (n : Name) (result : Bool) : CoreM (Res Solid) := do
  let task := spawnWith (← getEnv) (← getOptions) n result id
  let some (.ok v) ← awaitFor task 60000 | throwError "cannot evaluate {n}"
  return v

private def check (target : Name) (v : Res Solid) (expected : Option Failure := none)
    (result := false) (angles : Array Rat := #[20, 90]) (cap := maxFuel) : CoreM Unit := do
  let env ← getEnv
  let some bytes := payload? ⟨build, 8, result, v, angles⟩ | throwError "encoding {target}"
  let e := mkConst target
  let rows := #[mkConst ``twenty, mkConst ``ninety]
  let reply ← onThread do (bindRequest (← Budget.start cap) build 8 result e rows bytes).run
  unless reply.toOption.isSome == expected.isNone do throwError "binding {target}"
  if let .error why := reply then
    unless expected == some why do throwError "wrong failure for {target}"
  let fresh := freshCheckName env.toKernelEnv
  if (← getEnv).contains fresh then throwError "temporary theorem escaped"

private def limits (original : Res Solid) : CoreM Unit := do
  let some bytes := payload? ⟨build, 8, false, original, #[]⟩ | throwError "encoding"
  let b ← Budget.start 1000000
  let one := (bindRequest b build 8 false (mkConst ``sample) #[] bytes).run
  let .ok _ ← one | throwError "initial allowance"
  let mut spent := false
  for _ in [:200] do
    if let .error .budget ← one then
      spent := true
      break
  unless spent do throwError "the budget was restarted"
  let tk ← IO.CancelToken.new
  tk.set
  let ctx : Core.Context := { (← read) with cancelTk? := some tk }
  let .error (.internal id _) ← (one.run ctx (← get)).toBaseIO | throwError "cancellation lost"
  unless id == interruptExceptionId do throwError "wrong interrupt"

-- The nested radical needs a reducible termination proof. Require the same checks of
-- the full recipe and angle as on the direct path, including a different proposal.
private def nestedAngle : CoreM Unit := do
  let some (.defnInfo info) := (← getEnv).find? ``nested | throwError "missing angle"
  let arg := mkApp2 (mkConst ``mkRat) (mkApp (mkConst ``Int.ofNat) (mkRawNatLit 189))
    (mkRawNatLit 4)
  for (name, angle, expected) in [(``nested, (47.25 : Rat), none),
      (``right, 47.25, some Failure.recipe), (``sloped, 47.25, some .recipe),
      (``nested, 90, some (.angle 0))] do
    let some bytes := payload? ⟨build, 8, false, ← proposal name false, #[angle]⟩
      | throwError "angle encoding"
    let r ← onThread do (bindRequest (← Budget.start) build 8 false info.value #[arg] bytes).run
    unless r.toOption.isSome == expected.isNone do throwError "angle check {name}"
    if let .error why := r then
      unless expected == some why do throwError "angle failure {name}"

run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  let ms := env.header.moduleNames.filter (·.getRoot == `LeanKernel)
  unless ms.size == 101 && kernelModules.size == ms.size && ms.all isKernel &&
      isKernel `LeanKernel.Tags && isKernel `LeanKernel.Tubed do
    throwError "unexpected kernel modules {ms}"
  let missing ← uncoveredReaders env
  unless missing.isEmpty do throwError "uncovered readers {missing}"

run_cmd Elab.Command.liftCoreM do
  nestedAngle
  check ``clipped (← proposal ``nested false) (some .recipe)

run_cmd Elab.Command.liftCoreM do
  onThread <| limits (← proposal ``sample false)
  for n in [``sample, ``changed, ``otherBox, ``slotSolid, ``enumBlock, ``clipped, ``badPart,
      ``namedBlock, ``otherNames, ``otherMark, ``otherRemark, ``otherNamed,
      ``nestedMarks,
      ``awkward, ``right, ``eqBlock, ``beqBlock, ``indexBlock, ``elseBlock, ``listBlock] do
    check n (← proposal n false)
  for n in [``success, ``failureResult] do check n (← proposal n true) (result := true)
  let original ← proposal ``sample false
  let named ← proposal ``namedBlock false
  check ``otherNames named (some .recipe)
  check ``otherRemark named (some .recipe)
  check ``otherMark named (some .recipe)
  check ``otherNamed named (some .recipe)
  check ``namedBlock original (some .recipe)
  check ``changed original (some .recipe)
  check ``otherBox original (some .recipe)
  check ``hidden original (some .recipe)
  check ``constrained original
  check ``paired original
  check ``paired (← proposal ``changed false) (some .recipe)
  check ``constrained (← proposal ``otherBox false) (some .recipe)
  check ``constrained (← proposal ``changed false) (some .recipe)
  check ``constrained original (some .budget) (cap := 0)
  for target in [``iterated, ``emptyStep] do
    let some (.defnInfo iter) := (← getEnv).find? target | throwError "missing iterator"
    for n in [``sample, ``otherBox, ``changed] do
      let some bs := payload? ⟨build, 8, false, ← proposal n false, #[]⟩ | throwError "iterator"
      let r ← onThread do (bindRequest (← Budget.start) build 8 false iter.value #[] bs).run
      unless r.toOption.isSome == (n == ``sample) do throwError "iterator binding {n}"
      if let .error why := r then
        unless why == .recipe do throwError "iterator failure {n}"
  check ``failureResult original (some .recipe) true
  check ``success (← proposal ``changed false) (some .recipe) true
  check ``sample original (some (.angle 0)) (angles := #[90, 20])
  check ``sample original (some (.angle 1)) (angles := #[20, 20])
  check ``sample original (some .budget) (cap := 0)
  check ``sample original (some .budget) (cap := 1)
  logInfo "CAD measurement bindings passed"

end MeasureBinding
