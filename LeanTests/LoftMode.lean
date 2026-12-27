/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Ideil.Engine.FeatureAnswer
import Ideil.Engine.LinksAnswer
import Ideil.Engine.LoftAnswer
import Ideil.Engine.SketchAnswer
import Ideil.Project.CadFeatures
import Ideil.Engine.WriteAnswer
import Ideil.UI.App.Cad
import Ideil.UI.CadDiff
import LeanTests.CadView
import LeanTests.Support.Header

/-!
# The kind of a loft as a user changes it: the ring, the menu, the pick, and the text

Run from `LeanTests/StubUnits.lean` (alone:
`IDEIL_TEST_UNITS=LeanTests.LoftMode.gestures,LeanTests.LoftMode.run`). The first part, `gestures`,
elaborates the text of files (`LeanTests.Support.inHeader`). It opens a document with a loft and its
CAD view in the reducer, presses the buttons of the mouse over the drawn loft, elaborates each new
text, and gives the view the answers of the worker's handlers (`Ideil.Engine.CadAnswer`,
`Ideil.Engine.LoftAnswer`). What it checks is the text of the document, as a user reads it. The
second part draws the ring and the menu of a loft in compiled code.
-/

namespace LeanTests.LoftMode

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI
open Ideil.Engine Ideil.Engine.Protocol
open LeanTests.Support (Check)

/-- The document of the tests. -/
def src : System.FilePath := LeanTests.CadView.samplePath

/-- The window, the clock and the CAD worker of a test. -/
structure World where
  /-- The state of the app. -/
  st : State
  /-- The environment of the header. -/
  env : Environment
  /-- The document as the worker elaborated it, with its text. -/
  doc : Ideil.Kernel.ElabResult × String
  /-- The version of `doc`. -/
  version : Nat := 0
  /-- True when the worker draws the loft; else its scene is refused. -/
  draws : Bool
  /-- The last scene of the worker. -/
  scenes : CadAnswer.Scenes
  /-- True when the worker answers which source made the faces; else that is refused. -/
  links : Bool := false
  /-- Requests so far. -/
  asks : Nat := 0
  /-- True when the worker of a preview draws; else each preview is given up, and OK works. -/
  tries : Bool := false
  /-- The text of the preview of a form as its own worker elaborated it, with its version. -/
  trial? : Option ((Ideil.Kernel.ElabResult × String) × Nat) := none

/-- A test: the world. -/
abbrev T := StateT World IO

/-- The view. -/
def pane : T Cad.Pane := return ((LeanTests.CadView.pane? (← get).st)).getD {}

/-- The text of the document. -/
def text : T String := do
  let some d := (← get).st.allDocs.find? (·.kind == .text) | return ""
  return "\n".intercalate d.buf.lines.toList

/-- An event through the reducer. -/
def send (e : Event) : T Unit :=
  modify fun w => { w with st := LeanTests.CadView.settle (update w.st e).1 }

/-- What a CAD worker elaborates of `text` after the header `env`. -/
def elaborate (env : Environment) (text : String) : IO Ideil.Kernel.ElabResult := do
  let input := Parser.mkInputContext text.crlfToLf "user.lean"
  let (_, start, _) ← Parser.parseHeader input
  let opts := (CadAnswer.workerOptions {}).toOptions
  let first := Elab.Command.mkState env {} opts
  let st ← Elab.IO.processCommands input start { first with infoState.enabled := true }
  let st := st.commandState
  return { headerEnv := env
           commands := st.infoState.trees.toArray.map fun t =>
             { line := 0, env := st.env, tree? := some t } }

/-- An engine that has finished the document of `w`. -/
def engineOf (w : World) : Engine := {
  openDoc := fun _ _ => pure ()
  update := fun _ _ => pure ()
  status := return { busy := false, progressLine := none, lastError := none, label := "",
                     finished := some w.version }
  diagnostics := pure #[]
  goalsAt := fun _ => pure none
  waitIdle := fun _ => pure true
  restart := pure ()
  shutdown := pure ()
  elabResult := return some w.doc.1 }

/-- The answer of the worker to the request `a` of the view, which now waits for it. -/
def answerTo (a : Cad.Ask) : T AppMsg := do
  let p ← pane
  let w ← get
  let n := w.asks + 1
  set { w with asks := n, st := w.st.modifyCad src fun p => { p with sid := 1, asking := some n } }
  if p.version != w.version then
    let doc ← elaborate w.env p.text
    modify fun w => { w with doc := (doc, p.text), version := p.version }
  let w ← get
  let ask (r : Req) : IO Resp := do
    let doc := return (w.version, w.doc.2)
    let some r := CadAnswer.answer w.scenes (engineOf w) doc r <|>
        LoftAnswer.answer (engineOf w) doc r <|> FeatureAnswer.answer (engineOf w) doc r <|>
        WriteAnswer.answer (engineOf w) doc r <|> LinksAnswer.answer w.scenes (engineOf w) doc r
      | return .error "no answer"
    r
  let fail (why : String) : AppMsg := .cadFailed src 1 n a why false
  let v := p.version
  match a with
    | .list _ => match ← ask (.cadSolids v) with
      | .cadSolids _ ss => pure (.cadListed src 1 n v (ss.map App.Cad.solidOf))
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .scene _ d k =>
      -- (a coarse scene: this code is interpreted)
      match ← (if w.draws then CadAnswer.sceneBytes w.doc.1.finalEnv d 4
        else return .error "not drawn in this test") with
      | .ok bytes =>
        match CadView.Scene.decode bytes with
        | .ok sc => do
          let hash := s!"scene {v} {d}"
          w.scenes.set (some (v, d, hash, bytes))
          pure (.cadSceneRead src 1 n v d { scene := App.Cad.shapeOf sc hash, divisions := k })
        | .error e => pure (fail e.text)
      | .error e => pure (fail e)
    | .loft _ d => match ← ask (.cadLoft v d) with
      | .cadLoft l => match Ideil.Project.CadWorker.checkLoft w.doc.2 l with
        | .ok l => pure (.cadLofted src 1 n (App.Cad.loftOf l))
        | .error e => pure (fail e)
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .features _ => match ← ask (.cadFeatures v) with
      | .cadFeatures f => match Ideil.Project.CadWorker.checkFeatures w.doc.2 f with
        | .ok f => pure (.cadFeatured src 1 n (App.Cad.featuresOf f))
        | .error e => pure (fail e)
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .state _ d => match ← ask (.cadState v d) with
      | .cadState _ _ b => pure (.cadStated src 1 n v d (App.Cad.builtOf b))
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .picks _ d => match ← ask (.cadPicks v d) with
      | .cadPicks _ _ x => match Ideil.Project.CadWorker.checkPicks x with
        | .ok x => pure (.cadPicked src 1 n v d (App.Cad.picksOf x))
        | .error e => pure (fail e)
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .links _ d h => if !w.links then pure (fail "not asked in these tests") else
      match ← ask (.cadLinks v d h) with
      | .cadLinks l => pure (.cadLinked src 1 n v d (App.Cad.linksOf l))
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .sketch _ d =>
      let some r := SketchAnswer.answer (← SketchAnswer.Kept.new) (engineOf w)
        (return (w.version, w.doc.2)) (.cadSketch v d) | pure (fail "no answer")
      match ← r with
      | .cadSketch d => match Ideil.Project.CadWorker.checkSketch w.doc.2 d with
        | .ok d => pure (.cadSketched src 1 n (App.Cad.sketchOf d))
        | .error e => pure (fail e)
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .edit _ i e => match ← ask (.cadEdit v e) with
      | .cadEdits es => match Ideil.Project.CadWorker.checkEdits w.doc.2 es with
        | .ok es => pure (.cadEdits src 1 n i es)
        | .error e => pure (fail e)
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | _ => pure (fail "not asked in these tests")

/-- One answer of the worker of a preview (`Cad.Trial`), when there is one that asks for something:
the handlers' answer to the text that OK would make. -/
def serveTrial : T Bool := do
  let some t := (← get).st.trial? | return false
  if t.stopped then return false
  -- (the shell opens its session with the form)
  modify fun w => { w with st := { w.st with trial? := some { t with sid := 2 } } }
  let some a := (← get).st.trialAsk? | return false
  if (← get).tries && !(← get).trial?.any (fun x => x.2 == t.version && x.1.2 == t.text) then
    let doc ← elaborate (← get).env t.text
    modify fun w => { w with trial? := some ((doc, t.text), t.version) }
  let w ← get
  let n := w.asks + 1
  set { w with asks := n, st := { w.st with trial? := some { t with sid := 2, asking := some n } } }
  let made := (w.trial?.map (·.1)).getD w.doc
  let answer (r : Req) : IO Resp := do
    if !w.tries then return .error "no preview in this test"
    let eng := engineOf { w with doc := made, version := t.version }
    let doc := return (t.version, t.text)
    let some r := CadAnswer.answer w.scenes eng doc r <|> FeatureAnswer.answer eng doc r
      | return .error "no answer"
    r
  let fail (why : String) : AppMsg := .cadFailed src 2 n a why false
  let v := t.version
  let m : AppMsg ← match a with
    | .list _ => match ← answer (.cadSolids v) with
      | .cadSolids _ ss => pure (.cadListed src 2 n v (ss.map App.Cad.solidOf))
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .scene _ d k =>
      match (← CadAnswer.sceneBytes made.1.finalEnv d 4).bind fun b =>
          (CadView.Scene.decode b).mapError (·.text) with
      | .ok sc =>
        let new := App.Cad.shapeOf sc s!"trial {v} {d}"
        let msg : Cad.SceneMsg := match (← pane).meshScene? with
          | none => { scene := new, divisions := k }
          | some old =>
            let r := Cad.Diff.of old.scene new
            { scene := r.shape, divisions := k, marks := r.marks, same := r.same }
        pure (.cadSceneRead src 2 n v d msg)
      | .error e => pure (fail e)
    | .state _ d => match ← answer (.cadState v d) with
      | .cadState _ _ b => pure (.cadStated src 2 n v d (App.Cad.builtOf b))
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | _ => pure (fail "not asked for a preview")
  send (.app m)
  return true

/-- One answer of the worker, when the view waits for nothing and asks for something. -/
def serveOne : T Bool := do
  let some a := (← pane).next? | return false
  send (.app (← answerTo a))
  return true

/-- Time passes and the workers answer until the view and the preview of a form wait for nothing. -/
def rest : T Unit := do
  for _ in [0:60] do
    send (.tick ((← get).st.nowMs + 400))
    unless ← serveOne do
      unless ← serveTrial do
        if (← pane).dueAt.isNone && !(← get).st.trial?.any (·.stage != .rest) then return

/-- A command. -/
def command (c : UI.Command) : T Unit := send (.app (.command c))

/-- The middle of the picture, in window points. -/
def middle : T (Nat × Nat) := do
  let some (x, y, w, h) := (← get).st.ringView? | throw (IO.userError "no picture")
  return ((x + w / 2).toNat, (y + h / 2).toNat)

/-- A mouse event at a window point. -/
def mousePt (kind : MouseKind) (pt : Nat × Nat) (button : MouseButton := .left) : T Unit := do
  let l := (layout (← get).st).text
  send (.mouse { kind, button, clicks := 1, col := l.x + 4, row := l.y + 4, pt := some pt })

/-- A quick stroke of the right button from the middle of the picture by `(dx, dy)`. -/
def stroke (dx dy : Int) : T Unit := do
  let pt ← middle
  let to := ((pt.1 + dx).toNat, (pt.2 + dy).toNat)
  mousePt .drag pt .none
  mousePt .press pt .right
  mousePt .drag to .right
  mousePt .release to .right

/-- The rows of the menu that a short click of the right button opens in the middle. -/
def menu : T (Array MenuItem) := do
  let pt ← middle
  mousePt .drag pt .none
  mousePt .press pt .right
  mousePt .release pt .right
  let some (.contextMenu m) := (← get).st.overlay | return #[]
  return m.items

/-- A choice of the row `title` in that menu, by the keys. -/
def menuRow (title : String) : T Unit := do
  let items ← menu
  let some i := items.findIdx? (·.title == title) | throw (IO.userError s!"no row {title}")
  send (.key .home)
  for _ in [0:i] do send (.key .down)
  send (.key .enter)

/-- One undo in the document's tab. -/
def undoOnce : T Unit := do
  modify fun w => { w with st := (w.st.switchTab 0).1 }
  command .undo
  modify fun w => { w with st := (w.st.switchTab 1).1 }

/-- A document whose loft is in a definition with a parameter before it. -/
def file (args : String) (eol := "\n") : String :=
  eol.intercalate ["open LeanKernel", "", "-- the ∀ outlines",
    "def ends : List Loft.Outline := [.square 40 0, .square 20 40]", "",
    s!"def post : Res Loft := Loft.through ends{args}", "", "#cad post", ""]

/-- `t` in a new world, in the CAD view of the document `text`. -/
def within (env : Environment) (text : String) (t : T Unit) (draws := false)
    (links := false) (tries := false) : IO Unit := do
  let st := (LeanTests.CadView.start text).openCadView false |>.1
  let go : T Unit := do rest; t
  discard <| go.run
    { st := LeanTests.CadView.settle st, env, doc := (← elaborate env "", "")
      draws, links, tries, scenes := ← IO.mkRef none }

/-- True if `part` is in `t`. -/
def has (t part : String) : Bool := (t.splitOn part).length > 1

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    let p ← pane
    let choices := (p.loft.map (·.choices.map fun c => (c.id, c.now, c.why?))).getD #[]
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; {choices}; \
      {p.failed.map (·.2)}\n{← text}")
  let plain := file ""
  let now (k : Cad.LoftKind) : T Bool := do
    let p ← pane
    return p.shownLoft?.any fun d => d.version == p.version && d.has k
  -- by the ring: each stroke is a choice, the text and the view follow, and each is one undo
  within (draws := true) env plain do
    check "the view draws the loft and knows its kinds" ((← pane).shownScene?.isSome &&
      (← now .smooth) && (← now .leastTwist) && (← now .lowerFree) && (← now .upperFree))
    let steps : List (Int × Int × Cad.LoftKind × String) := [
      (-60, 0, .straight, " (skin := .straight)"),
      (60, 0, .byDirection, " (skin := .straight) (matching := .byDirection)"),
      (-60, 0, .smooth, " (matching := .byDirection)"),
      (0, -60, .upperSquare, " (matching := .byDirection) (above := .square)"),
      (0, 60, .lowerSquare, " (matching := .byDirection) (above := .square) (below := .square)")]
    for (dx, dy, k, args) in steps do
      stroke dx dy
      check s!"a stroke of the ring changes the text: {k.word}" ((← text) == file args)
      rest
      let p ← pane
      check s!"and the view: {k.word}" ((← now k) && p.shownScene?.any (·.version == p.version))
    stroke 60 0
    check "the choice in force changes nothing and says so"
      ((← text) == file ((steps.getLast?.map (·.2.2.2)).getD "") &&
        has (← get).st.message "it is the choice now")
    for (_, _, _, args) in (steps.dropLast.reverse ++ [(0, 0, .smooth, "")]) do
      undoOnce
      check "one undo takes one choice back" ((← text) == file args)
  -- by the menu
  within env plain do
    let steps : List (Cad.LoftKind × String) := [
      (.inOrder, " (matching := .inOrder)"), (.starting, " (matching := .starting [0, 0])"),
      (.byHand, " (matching := .byHand [[0, 1, 2, 3], [0, 1, 2, 3]])"), (.leastTwist, ""),
      (.lowerSquare, " (below := .square)"), (.lowerFree, "")]
    for (k, args) in steps do
      menuRow k.word
      check s!"a choice of the menu changes the text: {k.word}" ((← text) == file args)
      rest
      check s!"and is in force: {k.word}" (← now k)
      check s!"and has the mark in the menu: {k.word}" ((← menu).any fun r =>
        r.title == k.word && r.checked && !r.dim)
      send (.key .esc)
  -- a straight skin: the ends are dim in the menu, and the ring says why
  within env (file " (skin := .straight)") do
    let before ← text
    let rows ← menu
    check "a straight skin: its square ends are dim, and it has the mark"
      (rows.any (fun r => r.title == "Lower End: Square" && r.dim) &&
        rows.any (fun r => r.title == "Straight Skin" && r.checked && !r.dim))
    send (.key .esc)
    stroke 0 60
    check "a straight skin: a square end is refused with the reason" ((← text) == before &&
      has (← get).st.message "only a smooth skin")
  -- a loft that leancad refuses: an error in the file, and the view mends it
  within (draws := true) env (file " (skin := .straight) (below := .square)") do
    check "a refused loft has no scene, and its choices are known"
      ((← pane).shownScene?.isNone && (← pane).shownLoft?.isSome)
    stroke (-60) 0
    check "the ring mends a refused loft" ((← text) == file " (below := .square)")
    rest
    check "and it is drawn" ((← pane).shownScene?.isSome)
  -- the pick of every kind
  within env plain do
    command .cadLoftKind
    for c in "leaning by 15 degrees, held".toList do send (.key (.char c))
    send (.key .enter)
    check "the pick has the choices without a command"
      ((← text) == file " (below := .leaning 15 (hold := 5))")
  -- an edit just now: nothing is written into a text that the view has not read
  within env plain do
    modify fun w =>
      let active := w.st.active
      let (s, _) := { w.st with active := 0 }.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- ∀é\n"⟩] none
      { w with st := { s with active } }
    let edited ← text
    command (.cadLoft .straight)
    check "a choice on an old picture changes nothing" ((← text) == edited &&
      (← get).st.message == RunLoft.readingText)
    rest
    command (.cadLoft .straight)
    check "and is made when the text is read" ((← text) == "-- ∀é\n" ++ file " (skin := .straight)")
  -- CRLF
  within env (file "" "\r\n") do
    command (.cadLoft .straight)
    check "a choice in a CRLF file" ((← text).replace "\r" "" == file " (skin := .straight)")
  -- two calls for one solid: no choice is made for the user
  let two := "open LeanKernel\n\ndef post (k : Bool) : Res Loft :=\n  \
    if k then Loft.through [.square 4 0, .square 2 4] \
    else Loft.through [.square 4 0, .square 3 4]\n\
    \n#cad post true\n"
  within env two do
    command (.cadLoft .straight)
    check "two lofts in one solid are left to the text" ((← text) == two &&
      has (← get).st.message "more than one loft")
  -- a solid that is no loft beside one that is
  within env (file "" ++ "\n#cad Solid.block (vec 0 0 0) (vec 1 1 1)\n") do
    modify fun w => { w with st := (w.st.cadPick 1).1 }
    rest
    let before ← text
    command (.cadLoft .straight)
    check "a solid that is no loft has no kind" ((← text) == before && !(← menu).any fun r =>
      r.title == "Straight Skin")
  out.get

/-- The gestures in a document that Lean elaborates, with the answers of the worker. -/
def gestures (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "loft mode, gestures" failures

/-! ## The ring and the menu in compiled code -/

/-- A loft with a straight skin. -/
def sample : Cad.LoftData :=
  { version := 1, decl := `l, call := (0, 0), range := ((0, 1), (0, 2))
    choices := Cad.LoftKind.all.map fun k =>
      { id := k.id, title := k.word, now := k == .straight || k == .leastTwist || k == .lowerFree ||
          k == .upperFree
        why? := if k == .lowerSquare then some "only a smooth skin can" else none } }

/-- The ring and the menu of a loft. -/
def run (check : Check) : IO Unit := do
  let (title, slots) := RingSets.context (.loft sample)
  let at_ (i : Fin 8) := (slots[i]).map fun x => (x.command, x.now, x.why?.isSome)
  check "loft: the ring has the other skin, the other ends and what is in force"
    (title == "Loft" && at_ 6 == some (.cadLoft .smooth, false, false) &&
      at_ 4 == some (.cadLoft .lowerSquare, false, true) &&
      at_ 0 == some (.cadLoft .upperSquare, false, false) &&
      at_ 1 == some (.cadLoft .leastTwist, true, false)) s!"{repr slots.toArray}"
  let icons := Cad.LoftKind.all.map fun k => (RingSets.slotOf (.cadLoft k)).icon
  check "loft: every kind has its own icon"
    (icons.all (fun i => (RingIcons.icon? i).isSome) && icons.toList.eraseDups.length == icons.size)
    s!"{icons}"
  let rows := ContextMenu.forCad true true (some sample)
  check "loft: the menu has every kind once"
    (Cad.LoftKind.all.all fun k => (rows.filter (·.action == .command (.cadLoft k))).size == 1) ""
  check "loft: no kinds in the menu of another solid"
    (!(ContextMenu.forCad true true).any fun r => r.action matches .command (.cadLoft _)) ""

end LeanTests.LoftMode
