/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasureData
import SketchSamples.Slot

/-!
# One-shot measurements in a separate process

Run the built measuring program in an empty folder. Check the entire answer and exit status
for each input, including interrupted frames. The caller supplies an absolute, staged path.
-/

open CadView.Cad CadView.Cad.Measure LeanKernel Solid

private def drain (h : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut b := ByteArray.empty
  for _ in [:cap + 1] do
    let bs ← h.read 4096
    if bs.isEmpty then return b
    if b.size + bs.size > cap then throw (IO.userError "output cap")
    b := b ++ bs
  throw (IO.userError "read limit")

private def exchange (path : String) (bytes : ByteArray) (release : Bool) :
    IO (UInt32 × ByteArray) := do
  let dir ← IO.FS.createTempDir
  try
    let args := #["-i", s!"HOME={dir}", s!"CFFIXED_USER_HOME={dir}", s!"TMPDIR={dir}",
      "LEAN_NUM_THREADS=4", path]
    let (input, child) ← (← IO.Process.spawn {
      cmd := "/usr/bin/env", args, inheritEnv := false, cwd := some dir
      stdin := .piped, stdout := .piped, stderr := .piped }).takeStdin
    let out ← IO.asTask (prio := .dedicated) (drain child.stdout maxReply)
    let err ← IO.asTask (prio := .dedicated) (drain child.stderr 16384)
    let keep ← IO.mkRef (some input)
    let writer ← IO.asTask (prio := .dedicated) (do
      input.write bytes
      input.flush : IO Unit)
    let mut code := none
    let untilMs := (← IO.monoMsNow) + 60000
    repeat
      if release && (← IO.hasFinished writer) then keep.set none
      code ← child.tryWait
      if code.isSome then break
      if (← IO.monoMsNow) > untilMs then
        child.kill
        discard child.wait
        break
      IO.sleep 2
    keep.set none
    let (written, stdout, stderr) := (writer.get, out.get, err.get)
    let some status := code | throw (IO.userError "no exit")
    let _ ← IO.ofExcept written
    let output ← IO.ofExcept stdout
    unless (← IO.ofExcept stderr).isEmpty do throw (IO.userError "diagnostic on stderr")
    unless (← dir.readDir).isEmpty do throw (IO.userError "unexpected file")
    return (status, output)
  finally
    IO.FS.removeDir dir

private def build := ByteArray.mk (Array.replicate 32 17)

private def trial (path name : String) (value : Res Solid) (result : Bool)
    (check : Outcome → Bool) : IO Unit := do
  let req : Request := ⟨build, 8, result, value, #[20, 90, 20]⟩
  let a : Attempt := ⟨1, 7, ((← IO.monoMsNow) + 60000).toUInt64⟩
  let some key := payload? req | throw (IO.userError "input")
  let some frame := requestFrame? a key | throw (IO.userError "frame")
  let (code, bytes) ← exchange path frame false
  unless code == 0 do throw (IO.userError s!"{name} exit {code}")
  let some reply := replyOf? a req bytes | throw (IO.userError s!"{name} reply")
  let some expected := replyFrame? a req (measure req) | throw (IO.userError "expected")
  unless expected == bytes && check reply.outcome && reply.marks == #[.rounded, .exact, .rounded] do
    throw (IO.userError s!"{name} wrong answer")
  IO.println s!"{name} passed ({frame.size} input and {bytes.size} output bytes)"

private def interrupted (path : String) (solid : Solid) : IO Unit := do
  let req : Request := ⟨build, 8, false, .ok solid, #[]⟩
  let some key := payload? req | throw (IO.userError "input")
  let mut id := 0
  for code in [41, 42, 43, 44, 45] do
    id := id + 1
    let left := if code == 42 then 300 else 60000
    let a : Attempt := ⟨id, 7, ((← IO.monoMsNow) + left).toUInt64⟩
    let some frame := requestFrame? a key | throw (IO.userError "frame")
    let b := match code with
      | 41 => frame.extract 0 3
      | 42 => frame.extract 0 (frame.size - 1)
      | 43 => ByteArray.mk #[255, 255, 255, 255]
      | 45 => frame.push 7
      | _ => frame
    let (status, out) ← exchange path b (code == 41 || code == 44)
    unless status == code && out.isEmpty do throw (IO.userError s!"exit {status} for {code}")
    IO.println s!"interrupted input passed (exit {status})"

private def measured (volume area : String) : Outcome → Bool
  | .measured m word (.within ..) =>
    word.exact && m.volume.form == volume && (m.area.map (·.form)) == some area
  | _ => false

/-- Compare refusal kinds and values from the real tool with the examples in BoundaryChecks. -/
private def boundaries (path : String) : IO Unit := do
  let o := vec 0 0 0
  let x := vec 1 0 0
  let y := vec 0 1 0
  let z := vec 0 0 1
  let octant := prim [(.plane (-x) 0, false), (.plane (-y) 0, false), (.plane (-z) 0, false)] none
  let flat := prim [(.plane y 0, false), (.plane (-y) 0, false), (.plane (-x) 0, false),
    (.plane (-z) 0, false), (.plane (vec 1 0 1) 1, false)] (some ⟨(0, 0, 0), (1, 0, 1)⟩)
  let edited := (block (vec (-2) (-2) (-2)) (vec 2 2 2) \ ball o 1).edited fun s =>
    match s with
    | .plane .. => .ok none
    | _ => .ok (some s)
  let expect := fun name r result kind => trial path name r result fun
    | .refused why | .failed why => why.kind == kind
    | _ => false
  expect "half-space" (.ok (halfSpace x 0)) false .unclosed
  expect "slide" (octant.slid (vec 1 1 1)) true .unclosed
  expect "spin" (octant.spin (vec 10 0 0) z) true .unclosed
  expect "turn" (octant.turn (vec 10 0 0) z (1, 0) (0, 1)) true .unclosed
  -- a quarter of a cone
  trial path "flat" (flat.turn o z (1, 0) (0, 1)) true
    (measured "1/12·π" "1 + (1/4 + 1/4·√2)·π")
  expect "bow tie" (.ok (extrude [(0, 0), (2, 2), (2, 0), (0, 1)] 0 1)) false .invalid
  expect "axis" (.ok (revolve [(-1, 0), (1, 0), (1, 1), (-1, 1)])) false .invalid
  expect "conic" (.ok (prim [(.spun o z ⟨0, 0, 0, 0, 0, 1⟩, false)] none)) false .invalid
  expect "conic axis" (revolvePath (0, -1) [.bend (2, 0) (1/4) (0, 1), .to (0, -1)])
    true .unsupported
  expect "hull" (.ok (hull [o, z])) false .invalid
  expect "union" (.ok (halfSpace x 0 ∪ ball o 1)) false .unclosed
  expect "edit" edited true .unclosed
  let cyl := fun r => cylinder (vec 0 0 (-2)) (vec 0 0 2) r
  let rings := cyl (ratio 1 3) ∪ (cyl 1 \ cyl (ratio 2 3))
  let above := prim [(.saddle o x y z, true)] none
  trial path "circular saddle" (.ok (rings.sector 0 1 ∩ above)) false fun
    | .measured _ w _ => !w.exact && w.inexact.any (· matches .saddle ..)
    | _ => false
  trial path "ring without cut edges" (.ok (block o (vec 2 2 2) ∪ ring o z 4 1)) false fun
    | .measured _ w _ => !w.exact && w.inexact.any (· matches .tube ..)
    | _ => false

/-- Check exact, approximate, refused, unsupported and contradictory outcomes on the real tool. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "path")
  unless path.startsWith "/" do throw (IO.userError "absolute tool path required")
  let o := vec 0 0 0
  let unit := block o (vec 1 1 1)
  let solid := block o (vec 2 3 4)
  let clip := fun a => unit ∩ halfSpace (vec (-(degrees a).2) (degrees a).1 0) 0
  let rings := ring o (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2)
  let bad := frustum (vec 0 0 (-2)) (vec 0 0 2) 1 (1 / 2) ∪
    frustum (vec (-2) (1 / 4) 0) (vec 2 (1 / 4) 0) 1 (1 / 2)
  let axis := cylinder (vec 0 0 (-3)) (vec 0 0 3) 1
  let integral := ball (vec (1 / 2) 0 0) 1 ∩ axis
  let .ok sol := SketchSamples.slot.solve | throw (IO.userError "sketch")
  boundaries path
  trial path "block" (.ok solid) false (measured "24" "52")
  for i in [1, 2, 3, 4, 5] do
    let enum := block o (vec (Surd.ofRat i) 1 1)
    trial path s!"width {i}" (.ok enum) false (measured (toString i) (toString (4 * i + 2)))
  trial path "changed" (.ok (block o (vec 2 3 5))) true (measured "30" "62")
  for mark in [Exactness.exact, .rounded, .approximate] do
    trial path "recipe mark" (.ok (.note ⟨mark, ["a", "b"], [], false, ["c"], false⟩ solid)) false fun
      | .measured m w _ =>
        m.volume.form == "24" && w.mark == mark && w.exact == (mark == .exact)
      | _ => false
  trial path "sphere" (.ok (ball o 3)) false (measured "36·π" "36·π")
  let .ok slot := sol.extrude 0 2 | throw (IO.userError "extrusion")
  trial path "slot" (.ok slot) true (measured "600 + 50·π" "720 + 70·π")
  trial path "rounded angle" (.ok (clip 20)) false fun
    | .measured m _ _ => m.volume.decimal == some "0.181985"
    | _ => false
  trial path "right angle" (.ok (clip 90)) false fun
    | .measured m w _ => w.exact && m.volume.form == "1"
    | _ => false
  trial path "arc integral" (.ok integral) false fun
    | .measured m w _ => w.exact && m.volume.form.contains "∫"
    | _ => false
  trial path "rings" (.ok rings) false fun
    | .measured _ w _ => !w.exact && !w.inexact.isEmpty
    | _ => false
  trial path "refused result" (.error "No solid") true fun
    | .refused why => why.kind == .unclassified && (why.why matches "No solid")
    | _ => false
  trial path "refused part" (.ok (solid ∪ ball o 0)) false fun
    | .refused why => why.why.contains "no radius"
    | _ => false
  trial path "boundary" (.ok bad) false fun
    | .counted _ why => !why.surfs.isEmpty
    | _ => false
  for (name, part) in [("root of -1", cylinder o (vec 0 0 1) (.ext 2 1 (-1))),
      ("root of -1 in a union", solid ∪ ball (vec 9 9 9) (.ext 2 1 (-1)))] do
    trial path name (.ok part) false fun
      | .failed why => why.surfs.length == 1 && why.why.contains "root of -1"
      | _ => false
  trial path "missing bounds" (.ok (.prim [(.sphere o 1, false)] none)) false fun
    | .measured _ _ .noBounds => true
    | _ => false
  trial path "unbounded" (.ok (.prim [(.sphere o 1, true)] none)) false fun
    | .failed why => why.kind == .unclosed
    | _ => false
  let box : Box := ⟨(-2, -2, -2), (2, 2, 2)⟩
  trial path "negative" (.ok (.prim [(.sphere o 1, true)] (some box))) false fun
    | .contradicted (.negative .volume ..) => true
    | _ => false
  let tiny : Box := ⟨(0, 0, 0), (1, 1, 1)⟩
  trial path "outside" (.ok (.prim [(.sphere o 1, false)] (some tiny))) false fun
    | .contradicted (.outside ..) => true
    | _ => false
  interrupted path integral
  trial path "after interruption" (.ok solid) false (measured "24" "52")
  IO.println "CAD measurement pipes passed"
