/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Command
import CadView.Cad.MeasurePolicy

/-!
# Controls for the data and decision of a CAD measurement

The test supplies data only. Even a complete answer cannot undo a refusal, a weak boundary
mark, a rounded angle or an independent reason of the scan.
-/

namespace MeasureControls

open Lean LeanKernel Solid CadView.Cad CadView.Cad.Measure

private def sample : Solid := block (vec 0 0 0) (vec 2 3 4)

private def taller : Solid := block (vec 0 0 0) (vec 2 3 5)
private def sameVolume : Solid := block (vec 0 0 0) (vec 1 4 6)

@[cad_proves sample]
private theorem corner : sample.holds (vec 0 0 0) = true := by decide +kernel

private def angle : Rat := 90

-- an angle whose cosine has a root inside a root, and a solid with another such angle
private def turned : Solid := cylinder (vec 0 0 0) (vec 0 0 (degrees 22.5).1) 1
private def turnedFurther : Solid := cylinder (vec 0 0 0) (vec 0 0 (degrees 36).1) 1
private def eighth : Rat := 45 / 2
private def build := ByteArray.mk (Array.replicate 32 17)
private def attempt : Attempt := ⟨10, 27, 1000⟩

private def check (what : String) (ok : Bool) : CoreM Unit := do
  unless ok do throwError "failed {what}"

private def inputs : CoreM Unit := do
  let empty : Solid := .prim [] none
  let req : Request := ⟨build, 8, false, .ok empty, #[0, 2]⟩
  let some key := payload? req | throwError "cannot encode"
  let some decoded := request? key | throwError "cannot decode"
  check "canonical" (payload? decoded == some key)
  check "depth" ((payload? { req with depth := 17 }).isNone)
  check "order" (payload? { req with angles := #[2, 0] } != some key)
  check "angles" ((payload? { req with angles := Array.replicate maxAngles 1 }).isSome)
  check "extra angle" ((payload? { req with angles := Array.replicate (maxAngles + 1) 1 }).isNone)
  check "large integer" ((payload? { req with angles := #[mkRat (2^4096) 1] }).isNone)
  check "integer limit" ((payload? { req with angles := #[mkRat (2^4095) 1] }).isSome)
  check "trailing" ((request? (key.push 0)).isNone)
  check "incomplete" ((request? (key.extract 0 (key.size - 1))).isNone)
  check "unknown constructor" ((request? (key.set! (key.size - 3) 255)).isNone)
  check "version" ((request? (key.set! 4 (key.get! 4 - 1))).isNone)
  check "different schema" ((request? (key.set! 4 1)).isNone)
  let noted := Solid.note ⟨.rounded, [], [], false, [], false⟩ empty
  let some k := payload? { req with value := .ok noted } | throwError "note encoding"
  -- the mark, no tags, no names of surfaces, who named them, no remarks, not one shape,
  -- and the recipe
  check "mark" (k[k.size - 9]! == 1 && (request? (k.set! (k.size - 9) 2)).isSome)
  check "unknown mark" ((request? (k.set! (k.size - 9) 3)).isNone)
  check "named" ((request? (k.set! (k.size - 6) 1)).isSome)
  check "unknown named" ((request? (k.set! (k.size - 6) 2)).isNone)
  let bad := Solid.note ⟨.exact, ["line\nbreak"], [], false, [], false⟩ empty
  check "tag text" ((payload? { req with value := .ok bad }).isNone)
  -- The last four bytes are the empty recipe. Each single-byte angle takes nine bytes.
  let row := key.size - 4 - 18
  check "negative zero" ((request? (key.set! (row + 2) 1)).isNone)
  let padded := (key.extract 0 (row + 5)).set! (row + 3) 2
  let padded := padded.push 0 ++ key.extract (row + 5) key.size
  check "redundant byte" ((request? padded).isNone)
  check "zero denominator" ((request? (key.set! (row + 8) 0)).isNone)
  check "unreduced" ((request? (key.set! (row + 17) 2)).isNone)
  check "duplicate index" ((request? (key.set! (row + 9) 0)).isNone)
  let deep := (List.range 256).foldl (fun a _ => Solid.diff a empty) empty
  check "nesting" ((payload? { req with value := .ok deep }).isNone)
  let nested := (List.range 256).foldl (fun a _ => Surd.ext a 2 3) 1
  let full := Solid.prim [(.sphere (vec 0 0 0) nested, false)] none
  check "radical depth" ((payload? { req with value := .ok full }).isNone)
  let shared := (List.range 16).foldl (fun a _ => Solid.union a a) empty
  check "expanding tree" ((payload? { req with value := .ok shared }).isNone)
  check "text" ((payload? { req with value := .ok (.refused "line\nbreak") }).isNone)
  check "body cap" ((bodySize? (ByteArray.mk #[0, 0, 64, 0])).isNone)
  let large := ByteArray.mk (Array.replicate (maxReply + 1) 0)
  check "reply cap" ((replyOf? attempt req large).isNone)

private def complete (b : BoundRequest) (o : Outcome) (mark : Exactness := .exact) :
    CoreM Completed := do
  let some bytes := replyFrame? attempt b.request ⟨o, #[mark]⟩ | throwError "encode reply"
  let some done := accept? b attempt bytes | throwError "accept reply"
  check "wrong attempt" ((accept? b { attempt with id := 11 } bytes).isNone)
  check "generation" ((accept? b { attempt with generation := 28 } bytes).isNone)
  check "deadline" ((accept? b { attempt with deadline := 999 } bytes).isNone)
  check "depth mismatch" ((replyOf? attempt { b.request with depth := 7 } bytes).isNone)
  check "angle mismatch" ((replyOf? attempt { b.request with angles := #[20] } bytes).isNone)
  check "build mismatch" ((replyOf? attempt { b.request with build := build.push 0 } bytes).isNone)
  check "truncated reply" ((accept? b attempt (bytes.extract 0 (bytes.size - 1))).isNone)
  check "trailing reply" ((accept? b attempt (bytes.push 0)).isNone)
  check "wrong angle count" ((replyFrame? attempt b.request ⟨o, #[]⟩).isNone)
  return done

private def policy : CoreM Unit := do
  let task := spawnWith (← getEnv) (← getOptions) ``sample false (capture 8 false)
  let some (.ok c) ← awaitFor task 60000 | throwError "candidate"
  let some key := proposed? build 8 false c #[angle] | throwError "proposal"
  let b ← Budget.start
  let term := mkConst ``sample
  let .ok bound ← (bindRequest b build 8 false term #[mkConst ``angle] key).run
    | throwError "binding"
  let .measured m w bounds := c.outcome | throwError "measurement"
  let fresh := measure bound.request
  let done ← complete bound fresh.outcome
  let paired := Except.ok (ε := Failure) (bound, done)
  let strong := #[some Exactness.exact]
  let sel := Measure.select c.outcome strong paired
  check "exact" (sel.label? true == some .exact && !sel.differs && sel.failure.isNone)
  check "scan" (sel.label? false == some .approximate)
  check "links" (linksTo (← getEnv) term == #[``corner])
  for why in [Failure.origin, .timeout, .unavailable, .budget, .data, .recipe, .angle 0, .reply] do
    let weak := Measure.select c.outcome strong (.error why)
    check "unconfirmed" (weak.label? true == some .approximate && weak.failure == some why &&
      !why.words.isEmpty && weak.marks == #[none])
  -- Keep the complete ordinary report and the confirmation warning, even if
  -- another reason already forces the approximate label or the volumes agree.
  for name in [``taller, ``sameVolume] do
    let .error why ← (bindRequest (← Budget.start) build 8 false (mkConst name)
      #[mkConst ``angle] key).run | throwError "accepted different solid"
    let weak := Measure.select c.outcome strong (.error why)
    let .measured report _ _ := weak.outcome | throwError "lost ordinary report"
    let some label := weak.label? false | throwError "missing ordinary label"
    check "different recipe" (why == .recipe && weak.label? true == some .approximate &&
      label == .approximate && weak.failure.map Failure.words ==
        some "Lean could not confirm that this recipe is the value of the term.")
    check "approximate text" (reportText label report ==
      "volume about 24.000000, approximate\narea about 52.000000, approximate\n\
      boundary 6 plane faces, 12 edges, 8 vertices: approximate\nApproximate: the warnings say why.")
  let some altered := proposed? build 7 false c #[angle] | throwError "alternate"
  let .ok another ← (bindRequest b build 7 false term #[mkConst ``angle] altered).run
    | throwError "other binding"
  let stale := Measure.select c.outcome strong (.ok (another, done))
  check "cache key" (stale.failure == some .reply && stale.label? true == some .approximate)
  let rounded ← complete bound fresh.outcome .rounded
  for (marks, report) in [(strong, rounded), (#[some Exactness.rounded], done)] do
    let s := Measure.select c.outcome marks (.ok (bound, report))
    check "rounded" (s.label? true == some .approximate && s.marks == #[some .rounded] && s.differs)
  check "missing angle" ((Measure.select c.outcome #[none] paired).label? true == some .approximate)
  let weakReport := Outcome.measured { m with report.exactness := .approximate }
    { w with exact := false, mark := .approximate } bounds
  let other ← complete bound weakReport
  let weak := Measure.select c.outcome strong (.ok (bound, other))
  check "clean mark" (weak.differs && weak.label? true == some .approximate)
  let weaker := Measure.select weakReport strong paired
  check "ordinary mark" (weaker.otherWord.isSome && weaker.label? true == some .approximate)
  let changed := Measured.of { m.report with edges := 7, area := none }
  let pick := Measure.select (.measured changed w .noBounds) strong paired
  let .measured chosen _ _ := pick.outcome | throwError "clean result lost"
  check "entire report" (pick.differs && chosen.report.edges == 12 &&
    chosen.area.isSome && pick.otherBounds.isSome)
  let near := Measured.of { m.report with
    volume := m.report.volume - Val.ofSurd (Surd.ofRat (1 / 10^30)) }
  let s := Measure.select (.measured near w bounds) strong paired
  let .measured used _ _ := s.outcome | throwError "no selected value"
  check "same decimal" (s.differs && near.volume.decimal == used.volume.decimal &&
    near.volume.form != used.volume.form && used.volume.form == "24")
  let missing := Outcome.measured changed w (.undecided 0 24)
  let _ ← complete bound missing
  let negative := Enclosed.of (Val.ofSurd (-1))
  for failure in [Outcome.refused "Stopped", .failed "No boundary",
      .contradicted (.negative .area negative none), .contradicted (.outside m.volume 0 1)] do
    let stop ← complete bound failure
    check "ordinary refusal" ((Measure.select failure strong paired).label? true).isNone
    check "clean refusal" ((Measure.select c.outcome strong (.ok (bound, stop))).label? true).isNone
  let incorrect := Outcome.measured m { w with exact := false } bounds
  let some invalid := replyFrame? attempt bound.request ⟨incorrect, #[.exact]⟩
    | throwError "invalid control"
  check "inconsistent mark" ((accept? bound attempt invalid).isNone)
  let wrongText := Outcome.measured { m with volume.form := "23" } w bounds
  check "inconsistent form" ((comparable? wrongText).isNone)
  let unknown := Outcome.measured { m with report.faces := [("unknown", 6)] } w bounds
  check "unknown face" ((comparable? unknown).isNone)
  let repeatFace :=
    Outcome.measured { m with report.faces := [("plane", 2), ("plane", 4)] } w bounds
  check "duplicate face" ((comparable? repeatFace).isNone)
  let mismatch := Outcome.measured { m with report.volume := 9 } w bounds
  check "different enclosed volume" ((comparable? mismatch).isNone)

private def nestedRoots : CoreM Unit := do
  let task := spawnWith (← getEnv) (← getOptions) ``turned false (capture 8 false)
  let some (.ok c) ← awaitFor task 60000 | throwError "candidate"
  let some key := proposed? build 8 false c #[eighth] | throwError "proposal"
  let term (name : Name) : CoreM Expr := return (← getConstInfo name).value!
  let .ok _ ← (bindRequest (← Budget.start) build 8 false (← term ``turned) #[mkConst ``eighth]
      key).run | throwError "a root inside a root is not confirmed"
  let .error why ← (bindRequest (← Budget.start) build 8 false (← term ``turnedFurther)
      #[mkConst ``eighth] key).run | throwError "accepted a solid of another angle"
  check "another angle" (why == .recipe)

-- the names of temporary definitions: none twice, and none whose twin the environment holds
private def temporaryNames : CoreM Unit := withoutModifyingEnv do
  let env ← getEnv
  let first ← temporaryName env `_cadAngle
  let second ← temporaryName env `_cadAngle
  check "two temporary names" (first != second)
  check "the least free name" (freshName.freshIndex env `_cadAngle 1 == 1)
  let .str _ text := second | throwError "a name without text"
  let some i := (text.drop "_cadAngle_".length).toString.toNat? | throwError "the name {second}"
  let twinned := (`_cadAngle).appendIndexAfter (i + 1)
  addDecl <| .defnDecl
    { name := Compiler.mkUnsafeRecName twinned, levelParams := [], type := mkConst ``Nat,
      value := mkRawNatLit 0, hints := .abbrev, safety := .unsafe }
  let third ← temporaryName (← getEnv) `_cadAngle
  check "a name with a twin is left out" (third != twinned && third != second)

-- the path of a file is not part of a name in a warning
private def namesWithoutPaths : CoreM Unit := do
  let t := withoutPaths
    "«instX_external:file:///tmp/a.lean» and «a b» and «instY_external:file:/b»"
  check "no path in a name" (t == "instX and «a b» and instY")

run_cmd Elab.Command.liftCoreM do
  temporaryNames
  namesWithoutPaths
  onThread nestedRoots
  onThread policy
  inputs
  logInfo "CAD measurement controls passed"

end MeasureControls
