/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.PixelHitPath
import Ideil.UI.RunCadExport

/-!
# The CAD layout as a user meets it

The layout is switched on and off through its command in a window with pixel chrome, and the checks
read the state, the layout of the frame, the frame's hit map and its named targets:

* on: the text at the left with its width, its picture at the right, the ribbon across the window;
* off: the panes, the groups, the tabs and the focus of before, whatever was done meanwhile;
* the ribbon: a press on an entry is its command, an entry that needs something says it, the entries
  that do not fit are in the overflow menu, and no two names of a command disagree;
* the session of a folder remembers the layout and keeps the ordinary window;
* the export of a STEP file says "checked" only when nothing was left open.
-/

namespace LeanTests.CadLayoutUI

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check)

/-- Three files open in a window of `w × h` points, the first one shown. -/
def window (w h : Nat) : State :=
  let s := PixelHitPath.scene w h #["/w/a.lean", "/w/b.lean", "/w/notes.md"]
  PixelHitPath.settle { s with isGui := true, tree := FileTree.ofRoot "/w" "/w" }

/-- `s` after the command `c`. -/
def run1 (s : State) (c : Command) : State := PixelHitPath.run1 s c

/-- `s` with an answer of the worker in the view of `src`: the solid `decl`, shown. -/
def withSolid (s : State) (src : System.FilePath) (sketch : Bool := false) : State :=
  PixelHitPath.settle <| s.modifyCad src fun p =>
    { p with solids := #[{ decl := `base, sketch }], listed := some p.version, pick := some `base }

/-- The names of the open tabs of the two groups, the active ones marked, and the focused group. -/
def tabs (s : State) : String :=
  let g (g : EditorGroup) : String :=
    " ".intercalate (g.docs.mapIdx fun i d =>
      (if i == g.active then "*" else "") ++ d.doc.path.toString).toList
  let (l, r?) := s.sides
  s!"{g l} | {(r?.map g).getD "-"} | {s.activeGroup}"

/-- What the ordinary window is made of, to compare it before and after. -/
def ordinaryLook (s : State) : String :=
  let l := layout s
  s!"{tabs s} {repr s.prefs} {repr l.px} {s.build.visible} {repr s.focus} {s.infoAuto}"

/-- A press on the named target `name` of the frame of `s`, as its command. -/
def pressed? (s : State) (name : String) : Option Command := do
  let h := VM.Hit.Map.of s
  let b ← h.find? name
  match h.actionAt? (b.x + b.w / 2) (b.y + b.h / 2) with
  | some (.cmd c) => some c
  | _ => none

/-- On and off. -/
def switching (check : Check) : IO Unit := do
  let s := window 1440 900
  let on := run1 s .cadLayout
  check "cad layout: on, the text is at the left and its picture at the right, the text focused"
    (tabs on == "*/w/a.lean /w/b.lean /w/notes.md | *" ++
      (RunCad.viewPath "/w/a.lean").toString ++ " | 0") (tabs on)
  let some p := (layout on).px | check "cad layout: pixel layout" false ""; return
  check "cad layout: the ribbon is across the window under the title bar"
    (p.ribbon == ⟨0, VsM.titleH, 1440, VsM.ribbonH⟩ && p.editor.y == VsM.titleH + VsM.ribbonH)
    s!"{repr p.ribbon} {repr p.editor}"
  check "cad layout: the side bar, the panel and the infoview are hidden"
    (!on.prefs.sidebar && !on.build.visible && (layout on).infoview.isEmpty) ""
  let some (l, _) := Layout.Points.proportionsOf (.left 427) 1300 | return
  check "cad layout: the text column is 427 points wide by default"
    (l == 427 && on.cadLayout.widthPt == 427) s!"{l}"
  check "cad layout: a narrow room keeps the least width of both columns"
    ((Layout.Points.proportionsOf (.left 427) 500).any fun (l, r) =>
      l + r == 500 && r ≥ SplitView.Part.editorMinW) ""
  let off := run1 on .cadLayout
  check "cad layout: off gives the ordinary window back exactly"
    (ordinaryLook off == ordinaryLook s && off.buf.cur == s.buf.cur && !off.asRows)
    s!"{ordinaryLook s}\n{ordinaryLook off} {repr off.buf.cur}"
  -- the same with a split, a panel and the second group focused
  let s := run1 (run1 (run1 s .problems) .splitEditor) .focusGroup2
  let back := run1 (run1 (run1 s .cadLayout) .toggleInfoview) .cadLayout
  check "cad layout: off gives a split window with a panel back exactly"
    (ordinaryLook back == ordinaryLook s) s!"{ordinaryLook s}\n{ordinaryLook back}"
  -- another file meanwhile
  let other := run1 (run1 on .nextTab) .cadLayout
  check "cad layout: after another file was shown, off shows that file and no picture"
    (tabs other == "/w/a.lean */w/b.lean /w/notes.md | - | 0") (tabs other)

/-- The columns. -/
def columns (check : Check) : IO Unit := do
  let on := run1 (window 1440 900) .cadLayout
  let next := run1 on .nextTab
  let view (p : System.FilePath) : String := (RunCad.viewPath p).toString
  check "cad layout: another text brings its own picture, and one picture stays"
    (tabs next == s!"/w/a.lean */w/b.lean /w/notes.md | *{view "/w/b.lean"} | 0") (tabs next)
  let notes := run1 next .nextTab
  check "cad layout: beside a text that is not Lean the last picture stays"
    (tabs notes == s!"/w/a.lean /w/b.lean */w/notes.md | *{view "/w/b.lean"} | 0") (tabs notes)
  let pic := run1 on .focusGroup2
  let closed := run1 pic .closeTab
  check "cad layout: Close Tab in the picture closes the part, and another text brings its picture"
    (pic.cur.kind.isCad && !(tabs closed).contains "/w/a.lean" && closed.cur.kind == .text &&
      (Ribbon.picture? closed).isSome) (tabs closed)
  let split := run1 on .splitEditor
  check "cad layout: a split says why it is not made"
    (tabs split == tabs on && (split.message.splitOn "keeps the text at the left").length == 2)
    split.message
  let info := run1 pic .toggleInfoview
  check "cad layout: the infoview opens beside the picture and is about the text"
    (!(layout info).infoview.isEmpty && info.infoTab.doc.path == "/w/a.lean") ""
  let wide := run1 on .cadLeanText
  check "cad layout: Lean Text gives the text more room, and again the width of before"
    ((layout wide).text.w > (layout on).text.w &&
      (layout (run1 wide .cadLeanText)).text.w == (layout on).text.w) ""

/-- The ribbon. -/
def ribbon (check : Check) : IO Unit := do
  -- (a narrower window has the last entries in the menu)
  let on := run1 (window 2800 900) .cadLayout
  let names := (PxTargets.targets on).filterMap fun (n, _) =>
    if n.startsWith "ribbon." then some n else none
  check "ribbon: with room for them every entry is shown, and the menu has only what has no place"
    (names.size == (Ribbon.buttons on).size + 1 && names.contains "ribbon.cadRibbonMore" &&
      (PxRibbon.row on).2.map (·.command) == Ribbon.moreCommands) s!"{names}"
  check "ribbon: a press on an entry is its command"
    ((Ribbon.buttons on).all fun b => pressed? on s!"ribbon.{b.command.key}" == some b.command) ""
  check "ribbon: no entry in the ordinary window"
    (!(PxTargets.targets (window 1440 900)).any (·.1.startsWith "ribbon.")) ""
  check "ribbon: every icon is drawn or is a codicon"
    ((Ribbon.Group.all.flatMap (·.commands)).all fun c =>
      let (icon, name) := RingSets.face c
      !name.isEmpty && ((RingIcons.icon? icon).isSome || Codicon.cp icon != 0)) ""
  -- what is needed
  let s := run1 on .cadExportStep
  check "ribbon: an entry that needs a solid says so and does nothing"
    (s.overlay.isNone && s.message.startsWith "Export STEP needs a solid") s.message
  let solid := withSolid on "/w/a.lean"
  check "ribbon: with a solid the export needs nothing"
    ((Ribbon.needs? solid .cadExportStep).isNone &&
      (Ribbon.needs? solid .cadSketchMode).isSome) ""
  let sketch := withSolid on "/w/a.lean" (sketch := true)
  let tools := SketchBar.tools.map Command.cadSketchTool ++
    #[.cadSketchFinish, .cadSketchDimension, .cadSketchMark, .cadSketchDelete]
  check "ribbon: a sketch in the picture adds no tool to it, and there is no solid to export"
    ((Ribbon.buttons sketch).map (·.command) == (Ribbon.buttons solid).map (·.command) &&
      (Ribbon.buttons sketch ++ Ribbon.moreButtons sketch).all (!tools.contains ·.command) &&
      (Ribbon.needs? sketch .cadExportStep).isSome) ""
  -- the picture's commands from the text
  let top := run1 solid .cadTop
  check "ribbon: a view turns the picture while the text keeps the focus"
    (top.activeGroup == 0 && (top.otherCur?.map (reprStr ·.cad.camera.dir)) !=
      (solid.otherCur?.map (reprStr ·.cad.camera.dir))) ""
  -- the text's commands from the picture
  let inCode := (update (run1 on .unfoldAll) (.key .enter {})).1
  let typed := PixelHitPath.typeIn inCode "x"
  let undone := run1 (run1 typed .focusGroup2) .undo
  check "ribbon: undo acts on the text while the picture has the focus"
    (undone.cur.kind.isCad && (undone.otherCur?.map (·.buf.lines[0]!)) ==
      some (on.buf.lines[0]!) && typed.buf.lines[0]! != on.buf.lines[0]!) ""
  -- the ordinary window
  let ordinary := (PxRibbon.row (run1 (window 1440 900) .cadLayout)).1.map (·.1.command)
  let away := (Ribbon.buttons on).map (·.command) |>.filter fun c =>
    Ribbon.rank c < 2 && !ordinary.contains c
  check "ribbon: at 1440 points every ordinary operation is in the band, Mirror and Pattern too"
    (away.isEmpty && ordinary.contains (.cadOperation "mirror") &&
      ordinary.contains (.cadOperation "pattern")) s!"in the menu: {repr away}"
  check "ribbon: a short name in the band has the whole one in the tooltip"
    ((Ribbon.buttons on).all fun b => Ribbon.label b.command == (RingSets.face b.command).2 ||
      ((Ribbon.tip b).splitOn (RingSets.face b.command).2).length > 1) ""
  -- a narrow window
  let narrow := run1 (window 820 700) .cadLayout
  let (shown, rest) := PxRibbon.row narrow
  check "ribbon: at 820 points the last entries go behind the overflow button"
    (!rest.isEmpty && shown.size + rest.size ==
        (Ribbon.buttons narrow).size + 1 + Ribbon.moreCommands.size &&
      shown.all fun (_, b) => b.x + b.w ≤ 820) s!"{shown.size} {rest.size}"
  let names := shown.map (·.1.command)
  check "ribbon: the exports and undo stay the longest, the approximate features go first"
    ((Ribbon.Group.commands .file).all names.contains &&
      !names.any (Ribbon.rank · == 3) && shown.all fun (b, _) =>
        b.first == (b.command == .cadRibbonMore || Ribbon.Group.all.any fun g =>
          (g.commands.filter names.contains)[0]? == some b.command)) s!"{repr names}"
  check "ribbon: a press on the overflow button is its command"
    (pressed? narrow "ribbon.cadRibbonMore" == some .cadRibbonMore) ""
  let open_ := run1 narrow .cadRibbonMore
  let rows : Array String := match open_.overlay with
    | some (.contextMenu m) => m.items.map (·.title)
    | _ => #[]
  check "ribbon: the menu lists the entries that do not fit, by the same names"
    (rows == rest.map fun b => (RingSets.face b.command).2) s!"{rows}"
  check "ribbon: the tooltip has the title of the palette"
    ((PxRibbon.tip? on "ribbon.cadFit").any (·.startsWith (Command.title .cadFit))) ""

/-- The picture beside the text: what is not on it, where it is seen from, and the words below. -/
def picture (check : Check) : IO Unit := do
  let s := window 1440 900
  let on := run1 s .cadLayout
  let pane (s : State) : Cad.Pane := (Ribbon.picture? s).getD {}
  let iso := ({} : Cad.Camera).standard .iso
  check "cad picture: the first picture of a part is seen from a corner"
    (reprStr (pane on).camera.dir == reprStr iso.dir) (reprStr (pane on).camera.dir)
  let words (s : State) : String :=
    let s := if s.cur.kind.isCad then s else s.swapped
    "\n".intercalate ((List.range s.rows).map (render s s.cols s.rows).rowText)
  let solid := withSolid on "/w/a.lean"
  check "cad picture: the ribbon stands for its toolbar and the rows for its list of solids"
    (!(words solid).contains "[Front]" && !(words solid).contains RunCad.solidsLead &&
      (words solid).contains "Approximate picture") (words solid)
  check "cad picture: a part without a solid says how to begin, and nothing about a picture"
    (let p := { pane on with solids := #[], pick := none, listed := some (pane on).version,
                             dueAt := none, sel := {} }
     !(RunCad.beginLines p).isEmpty && (RunCad.infoLines p 80).isEmpty) ""
  let p := pane solid
  let old := { p with version := p.version + 1, dueAt := some 1 }
  check "cad picture: a picture of an older text says so below it"
    (old.outOfDate && (RunCad.infoLines old 80).any (·.1.startsWith "Out of date"))
    s!"{RunCad.infoLines old 80}"
  -- a cone whose side the mesh gives no triangles
  let withFaces (sides : Nat) : Cad.Pane :=
    let shape : Cad.Shape := { tris := #[0, 1, 2], faces :=
      #[{ tags := #["base.top"], surface := "plane", triCount := 1 },
        { tags := #["tip.side"], surface := "cone", triCount := sides }] }
    { p with scene := some { id := 1, version := p.version, decl := `base, scene := shape } }
  let lines := RunCad.infoLines (withFaces 0) 80
  check "cad picture: a face that the picture lacks is named right under it, in a warning's row"
    (lines[1]?.any (fun (t, k) => t.startsWith "A face is missing in this picture: " && k == 4) &&
      (RunCad.missingText (withFaces 1)).isEmpty && (RunCad.missingText p).isEmpty) s!"{lines}"
  check "cad picture: the tooltip of the short words has the whole text"
    ((PxCad.noteTip? solid).any fun t => t.contains (RunCad.statusText p) &&
      t.contains "Approximate" &&
      (PxTargets.targets solid).any (·.1 == "cad.note")) ""
  let off := run1 solid .cadLayout
  check "cad picture: without the layout a view has its toolbar again"
    ((off.allDocs.filter (·.kind.isCad)).all (!·.cad.inLayout)) ""

/-- The session of a folder. -/
def session (check : Check) : IO Unit := do
  let s := window 1440 900
  let on := run1 s .cadLayout
  let some a := Session.ofState s | check "cad layout: a session" false ""; return
  let some b := Session.ofState on | check "cad layout: a session" false ""; return
  check "cad layout: the session keeps the ordinary window and that the layout is on"
    (!a.cadLayout && b == { a with cadLayout := true }) s!"{b.toText}"
  let read := Session.ofText b.toText
  check "cad layout: the session file reads back" (read == some b) ""
  -- the folder opened again
  let again := { s with cadLayout := { want := true } }
  let (again, _) := update again (.tick 1000)
  check "cad layout: a folder that had the layout opens in it"
    (tabs (PixelHitPath.settle again) == tabs on) (tabs again)
  let tui := { s with cadLayout := { want := true }, pxGeom := none, isGui := false }
  let (tui, _) := update tui (.tick 1000)
  check "cad layout: the terminal keeps the wish and shows the ordinary window"
    (!tui.cadLayout.on && (Session.ofState tui).any (·.cadLayout)) ""

/-- A new part and the export. -/
def files (check : Check) : IO Unit := do
  let s := window 1440 900
  let ask := run1 s .cadNewPart
  let query := match ask.overlay with | some (.quickPick q) => q.query | _ => ""
  check "new part: it asks for the name and offers a free one" (query == "Part1.lean") query
  let empty := run1 { s with docs := s.docs.modify s.active fun d =>
    { d with buf := (Buffer.ofString "import CadView\n\nopen LeanKernel Solid\n").setCursor ⟨3, 0⟩ }
    } .cadLayout
  let first := PixelHitPath.typeIn empty "def a := 1"
  check "new part: the first command is typed where the caret is, in the open row"
    (empty.asRows && first.buf.getLine 3 == "def a := 1") s!"{repr first.buf.lines}"
  let (made, cmds) := Command.run .cadNewPart
    { ask with overlay := none, pickAccepted? := some "bracket" }
  check "new part: a tab with the first lines, saved under the name, in the CAD layout"
    (made.cadLayout.on && made.buf.lines[0]! == "import CadView" &&
      made.buf.lines.contains "open LeanKernel Solid" &&
      cmds.any fun c => c matches .saveAs "/w/bracket.lean" .absent) ""
  -- the export's words
  let r (left : Array String) (fitted : Bool) : String :=
    "\n".intercalate (RunCadExport.resultLines "/w/a.step" (.written 1200 9 left fitted)).toList
  let has (t w : String) : Bool := (t.splitOn w).length > 1
  check "export: checked only when nothing was left open"
    (has (r #[] false) "Checked: " && !has (r #["whether an edge is on its torus"] false) "Checked"
      && has (r #["whether an edge is on its torus"] false) "Not checked"
      && has (r #["the surfaces"] true) "Not checked"
      && has (r #["the surfaces"] true) "- the" && !has (r #["the surfaces"] true) "Checked:")
    (r #["the surfaces"] true)
  check "export: only a STEP file's name"
    ((RunCadExport.stepPath s "a.lean").toOption.isNone &&
      (RunCadExport.stepPath s "a").toOption == some "/w/a.step" &&
      (RunCadExport.stepPath s "b.STP").toOption == some "/w/b.STP") ""
  let on := withSolid (run1 s .cadLayout) "/w/a.lean"
  let (going, _) := on.startStep "/w/a.lean" "/w/a.step" .absent
  let asked? := (Ribbon.picture? going).bind (·.next?)
  check "export: the view asks its worker for the file of the solid shown"
    (asked?.any fun a => a matches .step _ `base "/w/a.step" .absent #[]) s!"{repr asked?}"
  let (done, _) := going.cadSteppedMsg "/w/a.lean" 0 0 "/w/a.step"
    (.refused "nothing is left of it")
  let body := match done.overlay with | some (.prompt d) => d.body | _ => #[]
  check "export: a refusal says that no file was written, and why"
    (body == #["No STEP file was written.", "nothing is left of it"] &&
      (Ribbon.picture? done).any (·.exporting.isNone)) s!"{body}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  switching check
  columns check
  ribbon check
  picture check
  session check
  files check

end LeanTests.CadLayoutUI
