/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.CadGpu
import LeanTests.LoftMode

/-!
# A part of several bodies as a user handles it: show, hide, color, edit

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadBodies.run`). The first
part runs while this module is elaborated. It opens a document with a cube that is split twice and
its CAD view in the reducer, points and clicks in the picture, runs the commands, elaborates each
new text, and gives the view the scenes of the CAD worker's handler. What it checks is what the view
shows, the text of the document, and which bodies the worker drew. The second part has the pure
pieces in compiled code: the clause of the colors, the runs of the 3D pass, the merge of two scenes
and the picture of the CPU.
-/

namespace LeanTests.CadBodies

open Lean
open Ideil Ideil.Core Ideil.UI
open Ideil.Engine
open LeanTests.LoftMode (World T src pane text send command mousePt middle has)
open LeanTests.Support (Check)

/-- What the shell keeps beside the state in these tests. -/
structure Side where
  /-- The last scene of the part, whole. -/
  last : IO.Ref (Option (Name × CadView.Scene))
  /-- How many bodies the worker drew for each answer since the count was last taken. -/
  drawn : IO.Ref (Array Nat)

/-- A test: the shell's side, the window and the worker. -/
abbrev B := ReaderT Side T

/-- One answer of the worker, when the view waits for nothing and asks for something. -/
def serveOne : B Bool := do
  let p ← pane
  let some a := p.next? | return false
  let w ← getThe World
  let n := w.asks + 1
  set { w with asks := n, st := w.st.modifyCad src fun p => { p with sid := 1, asking := some n } }
  if p.version != w.version then
    let doc ← LoftMode.elaborate w.env p.text
    modifyThe World fun w => { w with doc := (doc, p.text), version := p.version }
  let w ← getThe World
  let fail (why : String) : AppMsg := .cadFailed src 1 n a why false
  let v := p.version
  let m ← match a with
    | .list _ =>
      let doc := return (w.version, w.doc.2)
      match ← ((CadAnswer.answer w.scenes (LoftMode.engineOf w) doc (.cadSolids v)).getD
          (return .error "no answer")) with
      | .cadSolids _ ss => pure (.cadListed src 1 n v (ss.map App.Cad.solidOf))
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .scene _ d k =>
      let before := ((← (← read).last.get).filter (·.1 == d)).map (·.2)
      let have_ := (before.map (·.held k)).getD #[]
      match ← CadAnswer.sceneBytes w.doc.1.finalEnv d k have_ (whole := false) with
      | .error e =>
        pure (if e == CadView.Scene.workingText then .cadSceneWaits src 1 n v d else fail e)
      | .ok bytes =>
        match (CadView.Scene.decode bytes).mapError (·.text) with
        | .error e => pure (fail e)
        | .ok sc =>
          (← read).drawn.modify (·.push (sc.bodies.filter (·.state == .drawn)).size)
          match App.Cad.joined before sc s!"scene {v}" (fun _ => s!"scene {v}") with
          | .error e => pure (fail e)
          | .ok (scene, all?) =>
            (← read).last.set (all?.map (d, ·))
            pure (.cadSceneRead src 1 n v d { scene, divisions := k })
    | _ => pure (fail "not asked in these tests")
  send (.app m)
  return true

/-- Time passes and the worker answers until the view waits for nothing. -/
def rest : B Unit := do
  for _ in [0:400] do
    send (.tick ((← getThe World).st.nowMs + 400))
    unless ← serveOne do
      if (← pane).dueAt.isNone then return

/-- The document: a cube that is split twice, with `last` after its features. -/
def file (last : String) (second := "") : String :=
  "\n".intercalate ["open LeanKernel Solid", "",
    "def cube : Res Solid := feature do return block (vec 0 0 0) (vec 4 4 4)",
    "def halves : Res Bodies := feature do (← cube).split (halfSpace (vec 0 0 1) 2)",
    s!"def quarters : Res Bodies := feature do (← halves).split (halfSpace (vec 1 0 0) 2){second}",
    "", last, ""]

/-- The bodies of the view. -/
def rows : B (Array Cad.BodyRow) := return (← getThe World).st.cadBodyRows src

/-- A click of the left button in the middle of the picture. -/
def click : B Unit := do
  let pt ← middle
  mousePt .press pt
  mousePt .release pt

/-- The body of the face under the middle of the picture. -/
def front? : B (Option String) := do
  mousePt .drag (← middle) .none
  let p ← pane
  return do
    let sc ← p.shownScene?
    let b ← sc.scene.bodyOf? (← p.sel.pointed)
    return sc.scene.bodies[b]!.name

/-- The row of the open list whose title is `title`, chosen by typing it. -/
def choose (title : String) : B Unit := do
  for c in title.toList do send (.key (.char c))
  send (.key .enter)

/-- The bodies drawn by the worker since the last call. -/
def drawnNow : B (Array Nat) := do
  let r := (← read).drawn
  let out ← r.get
  r.set #[]
  return out

/-- `t` in a new world, in the CAD view of the document `text`. -/
def within (env : Environment) (text : String) (t : B Unit) : IO Unit := do
  let st := (LeanTests.CadView.start text).openCadView false |>.1
  let side : Side := { last := ← IO.mkRef none, drawn := ← IO.mkRef #[] }
  discard <| ((do rest; t : B Unit).run side).run
    { st := LeanTests.CadView.settle st, env, doc := (← LoftMode.elaborate env "", "")
      draws := true, scenes := ← IO.mkRef none }

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : B Unit := do
    let p ← pane
    unless ok do
      out.modify (·.push s!"{name}: {(← getThe World).st.message}; {p.failed.map (·.2)}; \
      {repr (← rows)}\n{← text}")
  let plain := file "#cad quarters"
  within env plain do
    let all ← rows
    let names := all.map (·.name)
    check "the view has the four bodies, all drawn and shown, each in a color of its own"
      (all.size == 4 && all.all (fun r => r.state == .drawn && r.visible && !r.own) &&
        (all.map (·.color)).toList.eraseDups.length == 4)
    check "the worker drew each body once for the coarse scene and once for the settled one"
      ((← drawnNow).sum == 8)
    let some a ← front? | check "the pointer finds a body" false
    click
    let named := ((← pane).partText?.getD "")
    check "the words of a selected face name its body" (has named s!"of the body \"{a}\"")
    check "the row of that body says that a part of it is selected"
      ((← rows).all fun r => r.selected == (r.name == a))
    -- hide: the pointer goes through to a body behind
    let tris := (← pane).shownScene?.map (·.scene.drawn.1.size)
    command .cadHideBody
    check "a hidden body is hidden, alone, and nothing of it stays selected"
      ((← rows).all (fun r => r.visible == (r.name != a)) && (← pane).sel.picked.isEmpty)
    check "the 3D pass draws a quarter less"
      (((← pane).shownScene?.map (·.scene.drawn.1.size)).map (4 * ·) == tris.map (3 * ·))
    let b? ← front?
    check "the pointer finds the body behind" (b?.any (· != a))
    -- an edit keeps it hidden, and draws nothing that is there
    let edited := file "#cad quarters  -- the same part"
    modifyThe World fun w => { w with st := (w.st.writeSource src
      #[⟨⟨6, 13⟩, ⟨6, 13⟩, "  -- the same part"⟩]).1 }
    rest
    check "after an edit that changes no body nothing is drawn again"
      ((← text) == edited && (← drawnNow).sum == 0 && (← rows).map (·.name) == names)
    check "and the hidden body stays hidden" ((← rows).all fun r => r.visible == (r.name != a))
    -- the STEP file holds what the view shows
    let exported : B (Option (Array String) × String) := do
      let (s, _) := (← getThe World).st.startStep src "/w/part.step" .absent
      return ((s.allDocs.find? (·.kind == .cad src)).bind (·.cad.exporting) |>.map (·.only),
        s.message)
    let (only?, said) ← exported
    check s!"the STEP file holds the three bodies shown: {only?}, {said}"
      (only? == some (names.filter (· != a)) && has said "3 of 4 bodies")
    command .cadAllBodies
    check "all bodies are shown again" ((← rows).all (·.visible))
    let (only?, said) ← exported
    check s!"the STEP file holds all bodies: {only?}, {said}"
      (only? == some #[] && has said "all 4 bodies")
    let (s, _) := ((← getThe World).st.modifyCad src (·.withHidden names)).startStep src
      "/w/part.step" .absent
    check "nothing is exported when all bodies are hidden" (has s.message "Not exported")
    -- only one
    let some a ← front? | check "the pointer finds a body again" false
    command .cadOnlyBody
    check "only the body under the pointer is shown"
      ((← rows).all fun r => r.visible == (r.name == a))
    let box? := (← pane).viewBox?
    check "and the view's box is that of the body"
      (box?.any fun b => b.hi.x - b.lo.x == 2 && b.hi.z - b.lo.z == 2 && b.hi.y - b.lo.y == 4)
    -- the list
    command .cadBodies
    let other := (names.filter (· != a))[0]!
    choose other
    check "the list shows a hidden body"
      ((← rows).all fun r => r.visible == (r.name == a || r.name == other))
  -- colors
  within env plain do
    let names := (← rows).map (·.name)
    discard drawnNow
    command .cadBodyColor
    choose names[1]!
    choose "red"
    check "a color is written after the term of the command"
      ((← text) == file s!"#cad quarters where \"{names[1]!}\" := \"red\"")
    rest
    check "the view follows, and nothing is drawn again"
      (((← rows)[1]?.any fun r => r.own && r.color == 0xC8342B) && (← drawnNow).sum == 0)
    click
    let some a := (RunCadBodies.targets (← pane))[0]? | check "a click selects a body" false
    command .cadBodyColor
    choose "blue"
    rest
    check "a second color, for the body selected"
      ((← rows).any fun r => r.name == a && r.own && r.color == 0x2B62C4)
    LoftMode.undoOnce
    rest
    check "one undo takes one color back"
      ((← text) == file s!"#cad quarters where \"{names[1]!}\" := \"red\"" &&
        ((← rows).filter (·.own)).size == 1)
    command .cadBodies
    send (.key .esc)
    modifyThe World fun w =>
      { w with st := (w.st.cadBodyColorWrite #[names[1]!] none).1 }
    rest
    check "the default color takes the clause out of the text"
      ((← text) == plain && !(← rows).any (·.own))
    -- an edit just now: nothing is written into a text that the view has not read
    modifyThe World fun w =>
      let active := w.st.active
      let (s, _) := { w.st with active := 0 }.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- ∀é\n"⟩] none
      { w with st := { s with active } }
    let edited ← text
    modifyThe World fun w =>
      { w with st := (w.st.cadBodyColorWrite #[names[0]!] (some "green")).1 }
    check "a color on an old picture changes nothing"
      ((← text) == edited && (← getThe World).st.message == RunCadBodies.readingText)
  -- an edit of one body
  within env plain do
    discard drawnNow
    let at_ := (file "" |>.splitOn "\n")[4]!.length
    modifyThe World fun w => { w with st := (w.st.writeSource src
      #[⟨⟨4, at_⟩, ⟨4, at_⟩, " (only := [\"halves.inside\"])"⟩]).1 }
    rest
    check "after an edit of one body the others are not drawn again"
      ((← rows).size == 3 && (← drawnNow).sum == 2)
  -- the evaluation of a part serves a newer text in which the part is the same
  within env plain do
    let evaluated (text : String) : B Bool := do
      let e := (← LoftMode.elaborate env text).finalEnv
      let some r := (CadView.Cad.records e).back? | return false
      return (← CadView.Cad.SeveralView.evaluated? e {} r).isSome
    check "text below the part leaves the worker its bodies"
      (← evaluated (plain ++ "\ntheorem two : 1 + 1 = 2 := rfl\n"))
    check "so does a change of what the part does not use"
      (← evaluated (plain.replace "def cube" "def other : Nat := 3\n\ndef cube"))
    check "a change of a step before the last one does not"
      (!(← evaluated (plain.replace "(vec 4 4 4)" "(vec 4 4 5)")))
    check "nor does another part"
      (!(← evaluated (file "#cad halves")))
  -- one solid
  within env (file "#cad cube") do
    command .cadHideBody
    check "a single solid has no bodies to hide"
      ((← rows).isEmpty && (← getThe World).st.message == RunCadBodies.noBodiesText)
  out.get

run_cmd do
  let bad ← failures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

/-! ## The pure pieces in compiled code -/

/-- The clause of the colors: what a user can write there, and the text after a command. -/
def colorText (check : Check) : IO Unit := do
  let write (t : String) (stop : Nat) (names : Array String) (c? : Option String) : String :=
    let lines := (t.splitOn "\n").toArray
    match Cad.colorEdit lines ⟨0, stop⟩ names c? with
    | .error e => s!"refused: {e}"
    | .ok none => t
    | .ok (some e) =>
      let b := Buffer.ofString t
      let first := ((b.lines.getD e.start.line "").take e.start.col).toString ++ e.newText ++
        ((b.lines.getD e.stop.line "").drop e.stop.col).toString
      "\n".intercalate
        (b.lines.toList.take e.start.line ++ first :: b.lines.toList.drop (e.stop.line + 1))
  let cases : List (String × String × Array String × Option String × String) := [
    ("a first color", "#cad p", #["a"], some "red", "#cad p where \"a\" := \"red\""),
    ("a first color before a comment", "#cad p  -- the part", #["a"], some "red",
      "#cad p where \"a\" := \"red\"  -- the part"),
    ("two bodies at once", "#cad p", #["a", "b"], some "red",
      "#cad p where \"a\" := \"red\", \"b\" := \"red\""),
    ("another color", "#cad p where \"a\" := \"red\", \"b\" := \"blue\"", #["a"], some "#102030",
      "#cad p where \"a\" := \"#102030\", \"b\" := \"blue\""),
    ("the same color", "#cad p where \"a\" := \"red\"", #["a"], some "red",
      "#cad p where \"a\" := \"red\""),
    ("a clause over lines, with a comment",
      "#cad p\n  where -- colors\n    \"a\" := \"red\",\n    \"b\" := \"blue\"\n\ntheorem t",
      #["b"], some "green",
      "#cad p\n  where -- colors\n    \"a\" := \"red\",\n    \"b\" := \"green\"\n\ntheorem t"),
    ("the first color goes", "#cad p where \"a\" := \"red\", \"b\" := \"blue\"", #["a"], none,
      "#cad p where \"b\" := \"blue\""),
    ("the last color goes", "#cad p where \"a\" := \"red\", \"b\" := \"blue\"", #["b"], none,
      "#cad p where \"a\" := \"red\""),
    ("all colors go", "#cad p\n  where \"a\" := \"red\", \"b\" := \"blue\"\n\nx", #["b", "a"], none,
      "#cad p\n\nx"),
    ("a name with a quote and a backslash", "#cad p", #["a\"\\"], some "red",
      "#cad p where \"a\\\"\\\\\" := \"red\""),
    ("a clause of another form", "#cad p where \"a\" := r\"red\"", #["a"], some "red",
      s!"refused: {Cad.ColorClause.unreadText}"),
    ("the next command starts with where", "#cad p\n\nwhereabouts", #["a"], some "red",
      "#cad p where \"a\" := \"red\"\n\nwhereabouts")]
  for (what, t, names, c?, want) in cases do
    let got := write t 6 names c?
    check s!"cad bodies: {what}" (got == want) got
  let long := "\"" ++ "".pushn 'n' 40 ++ "\""
  let t := s!"#cad p where {long} := \"red\""
  let got := write t 6 #["".pushn 'm' 40] (some "blue")
  check "cad bodies: a color that makes the line too long gets its own line"
    ((got.splitOn "\n").length == 2) got

/-- The runs of colors around marks, against a coloring triangle by triangle. -/
def colorRuns (check : Check) : IO Unit := do
  let runs : Array (Nat × Nat × UInt32) := #[(0, 4, 1), (4, 6, 2), (12, 3, 3)]
  let marksOf : List (Array (Nat × Nat × UInt32)) :=
    [#[], #[(0, 4, 9)], #[(5, 2, 9), (2, 1, 8)], #[(4, 6, 9), (12, 1, 9), (14, 1, 9)], #[(3, 0, 9)]]
  for marks in marksOf do
    let color (t : Nat) (rs : Array (Nat × Nat × UInt32)) : List UInt32 :=
      (rs.filter fun (a, n, _) => a ≤ t && t < a + n).toList.map (·.2.2)
    let all := IdeilGui.CadGpu.between runs marks
    let ok := (List.range 16).all fun t =>
      color t all == (match color t marks with | [] => color t runs | c => c)
    check s!"cad bodies: each triangle has one color with the marks {marks}" ok s!"{all}"

/-- Two boxes beside each other, the scenes of each, and what a view makes of them. -/
def merging (check : Check) : IO Unit := do
  let block (i : Nat) : CadView.Scene :=
    let x := i.toFloat
    { deviation := 0.5, vertices := ⟨#[x, 0, 0, 0, 0, 1, x + 1, 0, 0, 0, 0, 1, x, 1, 0, 0, 0, 1]⟩
      faces := #[{ id := 0, triangles := #[0, 1, 2] }]
      edges := #[{ id := 0, faces := #[0], points := ⟨#[x, 0, 0, x + 1, 0, 0]⟩ }] }
  let body (i : Nat) (state : CadView.Scene.BodyState := .drawn) : CadView.Scene.Body :=
    let n := if state == .drawn then 1 else 0
    { name := s!"b{i}", key := (i.toUInt64 + 1, 0), state, divisions := 10
      deviation := if state == .drawn then 0.5 else 0, vertices := 3 * n, faces := n, edges := n }
  let whole := CadView.Scene.join #[body 0, body 1, body 2] #[block 0, block 1, block 2]
  let same (a b : CadView.Scene) : Bool := a.encode == b.encode
  -- the middle body changes its place in the list; the others are left out
  let answer := CadView.Scene.join #[body 2 .kept, body 1, body 0 .kept] #[{}, block 1, {}]
  let want := CadView.Scene.join #[body 2, body 1, body 0] #[block 2, block 1, block 0]
  check "cad bodies: bodies that an answer leaves out come from the last scene"
    ((whole.merge answer).toOption.any (same · want)) ""
  check "cad bodies: the merged scene is one that the decoder accepts"
    ((CadView.Scene.decode want.encode).toOption.isSome) ""
  check "cad bodies: a body that the view does not have is refused"
    (match ({} : CadView.Scene).merge answer with | .error _ => true | .ok _ => false) ""
  check "cad bodies: a finer resolution asks for the bodies again"
    ((whole.held 10).size == 3 && (whole.held 11).isEmpty) ""
  let failed := { body 1 .failed with message := "no" }
  let part := CadView.Scene.join #[body 0 .kept, failed, body 2 .pending] #[{}, {}, {}]
  match whole.merge part with
  | .error e => check "cad bodies: a part with a refused body is merged" false e
  | .ok m =>
    check "cad bodies: a refused body keeps its older drawing with the reason, one to come has none"
      (m.waiting == 1 && m.bodies.map (·.faces) == #[1, 1, 0] && m.bodies[1]!.message == "no") ""
  match whole.merge answer { faces := 2 } with
  | .error e => check "cad bodies: a part over a cap is merged" false e
  | .ok m =>
    check "cad bodies: a body over the cap is left out in words"
      (m.faces.size == 2 && m.bodies[2]!.state == .failed && !m.bodies[2]!.message.isEmpty) ""

/-- The picture of the CPU: each pixel in the color of the nearest body shown. -/
def picture (check : Check) : IO Unit := do
  let cube := LeanKernel.Solid.block (LeanKernel.vec 0 0 0) (LeanKernel.vec 4 4 4)
  let part := cube.split (LeanKernel.Solid.halfSpace (LeanKernel.vec 0 0 1) 2) "halves"
  match part with
  | .error e => check "cad bodies: the cube is split" false (toString e)
  | .ok bodies =>
    let kept := bodies.list.toArray.map CadView.Cad.SeveralView.keep
    let colored := kept.zip #[(0xFF0000 : UInt32), 0x00FF00]
    -- from the front: the upper half of the picture is one body, the lower half the other
    let way := #[0, 1, 0, 0, 0, 1]
    -- the colors at a quarter and at three quarters of the height, in the middle
    let draw (cs : Array (CadView.Cad.SeveralView.Kept × UInt32)) :
        Except String (List (UInt8 × UInt8 × UInt8)) := do
      let p ← CadView.Cad.SeveralView.pixelsOf cs way 32
      return [8, 24].map fun row => p.palette[p.pixels[row * 32 + 16]!.toNat]!
    let red (c : UInt8 × UInt8 × UInt8) : Bool := c.1 > 50 && c.2 == (0, 0)
    let green (c : UInt8 × UInt8 × UInt8) : Bool := c.2.1 > 50 && (c.1, c.2.2) == (0, 0)
    check "cad bodies: each body has its own color in the picture"
      (match draw colored with
        | .ok [a, b] => (red a && green b) || (green a && red b)
        | _ => false) ""
    check "cad bodies: one body alone fills its picture"
      (match draw (colored.extract 0 1) with | .ok cs => cs.any red | _ => false) ""
    check "cad bodies: no body shown gives words"
      (match draw #[] with | .error _ => true | .ok _ => false) ""

/-- Runs the checks of this module in compiled code. -/
def run (check : Check) : IO Unit := do
  colorText check
  colorRuns check
  merging check
  picture check

end LeanTests.CadBodies
