/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunSplit
import Ideil.UI.CadWords
import Ideil.UI.QuickPick
import Ideil.UI.SketchShape

/-!
# CAD view tabs: open, follow the document, the worker's answers, keys and mouse

A CAD view shows one solid of a Lean document whose `#cad` commands make solids: leancad's picture
of it and its edges over the picture, from the separate CAD worker (`Ideil.UI.App.Cad`). Its state
is `EditorDoc.cad` (`Ideil.UI.Cad.Pane`).

* `openCadView side` opens (or focuses) a read-only tab of kind `DocKind.cad src` for the active
  Lean tab, as the Markdown preview opens: **CAD: Open CAD View to the Side** (the palette, the
  View menu, the editor's context menu on a file with `#cad`). With the cursor on the line of a
  `#cad` command, its solid is shown first. The tab has the path `<src> ▸ CAD view` and the name
  `CAD: a.lean`, no engine and no git marks; with `side`, it is in the other editor group.
* `refreshCadViews` (an `update` hook): a view whose document tab changed (another `editGen`, or
  another tab: `EditorDoc.uid`) is out of date at once and takes its text `debounceMs` after the
  last edit, under the next version of its own (`Cad.Pane.version`); a view whose document no tab
  holds keeps its last text and says so.
* `cadViewOpen` and `activeCadView?`: whether a CAD view is open, and the one the focused group
  shows (what a 3D input device steers).
* The answers of the shell: `cadListedMsg`, `cadSceneMsg`, `cadPicturedMsg`, `cadFailedMsg`. An
  answer for another version than the view's is dropped.
* Row 0 is the toolbar `[Front] [Top] [Right] [Iso] [Fit] [Refresh]` (`buttons`), row 1 the
  solids of the document (a press on one shows it), then the picture, then three rows: the view's
  label (`approxText`, the word "approximate"), its status (`statusText`) and the CAD worker's
  words (`workerText?`), each on a row of its own.
* Keys: Esc closes the tab, `f` fits, `[` and `]` show the previous and the next solid.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunCad

/-- The pseudo path of the CAD view of `src`. -/
def viewPath (src : System.FilePath) : System.FilePath := ⟨s!"{src} ▸ CAD view"⟩

/-- `CAD: a.lean` (the title of the tab). -/
def displayName (src : System.FilePath) : String := s!"CAD: {src.fileName.getD src.toString}"

/-- A view takes its document's text again this long after the last edit (each edit moves the time
on). -/
def debounceMs : Nat := 300

/-- A toolbar action. -/
inductive Action where
  /-- Turn the camera to a standard view and fit. -/
  | view (v : Cad.StdView)
  /-- Fit the camera to the scene's box. -/
  | fit
  /-- Fit the camera to the parts selected; without one it stays. -/
  | fitSelection
  /-- Ask the CAD worker again for what failed, and again in a folder trusted since. -/
  | refresh
  /-- End the drawing under way; what is drawn stays. -/
  | stop
  deriving Repr, BEq, Inhabited

/-- The toolbar: (column offset from `l.text.x`, label, action). -/
def buttons : Array (Nat × String × Action) :=
  #[(0, "[Front]", .view .front), (8, "[Top]", .view .top), (14, "[Right]", .view .right),
    (22, "[Iso]", .view .iso), (28, "[Fit]", .fit), (34, "[Refresh]", .refresh),
    (44, "[Back]", .view .back), (51, "[Left]", .view .left), (58, "[Bottom]", .view .bottom),
    (67, "[Fit Selection]", .fitSelection)]

/-- The toolbar of the view `p`: while the user can stop a drawing, `[Stop]` stands in the place of
`[Refresh]`. -/
def buttonsOf (p : Cad.Pane) : Array (Nat × String × Action) :=
  if p.inLayout then #[] else if !p.canStop then buttons else
  buttons.map fun (x, t, a) => if a == .refresh then (x, "[Stop]", .stop) else (x, t, a)

/-- The rows at the top of the area: the toolbar and the solids. The picture of the CAD layout has
none, because the ribbon and the rows of the text stand for them. -/
def topRows (p : Cad.Pane) : Nat := if p.inLayout then 0 else 2

/-- Space for the controller line only when a device is present. -/
def deviceRows (p : Cad.Pane) : Nat :=
  if p.controller == .absent then 0 else if p.controller == .held then 3 else 1

/-- The rows at the bottom of the area: the label, the status and the worker's words, each on at
most `rowsEach` rows (`infoLines`), and the controller. -/
def infoRows (p : Cad.Pane) : Nat := (if p.inLayout then 3 else 6) + deviceRows p

/-- The rows that each text of the info rows may take. -/
def rowsEach : Nat := 2

/-- The editor area of a CAD view: gutter and text. -/
def area (l : Layout) : Rect := ⟨l.gutter.x, l.text.y, l.gutter.w + l.text.w, l.text.h⟩

/-- The cells of the picture: the text columns between the top rows and the info rows. -/
def pictureRect (l : Layout) (p : Cad.Pane := {}) : Rect :=
  let topRows := topRows p
  let infoRows := infoRows p
  if l.text.h < topRows + infoRows + 1 || l.text.w == 0 then {}
  else ⟨l.text.x, l.text.y + topRows, l.text.w, l.text.h - topRows - infoRows⟩

/-- The points of the picture's cells (`pictureRect`) with pixel chrome, `none` without it. -/
def picturePt? (l : Layout) (p : Cad.Pane := {}) : Option PxRect := do
  let px ← l.px
  let r := pictureRect l p
  if r.w == 0 || r.h == 0 then none
  let (x, y) := px.cellPt px.tiles r.x r.y
  let (x1, y1) := px.cellPt px.tiles (r.x + r.w - 1) (r.y + r.h - 1)
  let (x1, y1) := (x1 + px.geom.cellW / 100, y1 + px.geom.cellH / 100)
  if x1 ≤ x || y1 ≤ y then none
  some ⟨x, y, x1 - x, y1 - y⟩

/-- Where the CAD view of `p` draws in the layout `l` with pixel chrome (`Cad.Pane.geom` in the
points of the picture's cells), `none` without it. -/
def geom? (l : Layout) (p : Cad.Pane) : Option Cad.Pane.Geom :=
  (picturePt? l p).map fun r => p.geom r.x r.y r.w r.h

/-- True when the pixels of the CAD view in the active tab of `s` are drawn. With pixel chrome,
menus, lists and dialogs are drawn over them; without it, an overlay is in the cells below a
picture, and the view shows none. The key reference covers the view. -/
def drawsPixels (s : State) (l : Layout) : Bool :=
  s.isGui && !l.tooSmall && (s.overlay.isNone || l.px.isSome) && s.mode == .normal &&
    s.cur.kind.isCad

/-- The view's square of `g` in whole points (left, top, side): where the 3D pass's target is
shown. -/
def squarePt (g : Cad.Pane.Geom) : Nat × Nat × Nat :=
  ((Cad.roundInt g.sx).toNat, (Cad.roundInt g.sy).toNat, (Cad.roundInt g.side).toNat)

/-- The toolbar button of the view `p` under a cell. -/
def buttonAt (l : Layout) (p : Cad.Pane) (col row : Nat) : Option Action :=
  if row != l.text.y || col < l.text.x || l.text.h == 0 then none else
  ((buttonsOf p).find? fun (bx, label, _) =>
    l.text.x + bx ≤ col && col < l.text.x + bx + label.length && bx + label.length ≤ l.text.w).map
      (·.2.2)

/-- The text that opens the solids row. -/
def solidsLead : String := "Solids: "

/-- The most characters of a definition's name that the solids row shows. -/
def nameMax : Nat := 40

/-- The name of a solid in the solids row, made visible-safe: the line of its term (from 1) when the
worker's range of it is a range of the document, else the last part of the definition's name (a
name the command makes holds the module's name, which can be a file's path), at most `nameMax`
characters. The name is the folder's text: the view's status names the solid by its place instead
(`solidPlace`). -/
def solidName (sd : Cad.Solid) : String :=
  match sd.line? with
  | some l => s!"line {l + 1}"
  | none =>
    let n := match sd.decl with
      | .str _ s => s
      | n => n.toString
    let n := if n.length ≤ nameMax then n else (n.take (nameMax - 1)).toString ++ "…"
    Ideil.Term.Screen.safeText n

/-- The solid `sd` of `p` in the view's own words: the line of its term (from 1), else its place
in the solids row (`solid 2`). It holds no text of the folder. -/
def solidPlace (p : Cad.Pane) (sd : Cad.Solid) : String :=
  if p.parts.upTo? == some sd.decl then
    match p.parts.find? sd.decl with
    | some f => s!"the part up to line {f.span.start.line + 1}"
    | none => "the part up to a feature"
  else
  match sd.line? with
  | some l => s!"line {l + 1}"
  | none =>
    match p.solids.findIdx? (·.decl == sd.decl) with
    | some i => s!"solid {i + 1}"
    | none => "the solid"

/-- The labels of the solids row: (column offset from `l.text.x`, label, index of the solid). The
picked solid is `[name]`, the others ` name `. -/
def solidLabels (p : Cad.Pane) : Array (Nat × String × Nat) := Id.run do
  let mut x := solidsLead.length
  let mut out := #[]
  for (sd, i) in p.solids.zipIdx do
    let n := solidName sd
    let t := if p.pick == some sd.decl then s!"[{n}]" else s!" {n} "
    out := out.push (x, t, i)
    x := x + t.length + 1
  return out

/-- The solid under a cell of the solids row. -/
def solidAt (l : Layout) (p : Cad.Pane) (col row : Nat) : Option Nat :=
  if p.inLayout || row != l.text.y + 1 || col < l.text.x || l.text.h < 2 then none else
  ((solidLabels p).find? fun (x, t, _) =>
    l.text.x + x ≤ col && col < l.text.x + x + t.length && x + t.length ≤ l.text.w).map (·.2.2)

/-- The view's own label, on its own row under the picture: what the picture and the lines are. -/
def approxText : String :=
  "Approximate: a picture of the recipe, ray-cast in floating point, and its edges, drawn \
  approximately"

/-- The label for a mesh. The worker's claim about deviation stays in its own message. -/
def gpuText : String := "Approximate: triangles and edges drawn by the GPU in floating point"

/-- The label of the view `p`: `gpuText` while the 3D pass draws the scene shown, else
`approxText`, and `Cad.sketchLabel` for a sketch. Each says "approximate"; none reads a label of the
scene. -/
def labelText (p : Cad.Pane) : String :=
  if p.picksSketch then Cad.sketchLabel else
  if p.gpuShown?.isSome then gpuText else approxText

/-- What a view in a folder that trust refuses says. -/
def restrictedText : String :=
  "Restricted Mode: nothing in this folder is evaluated, so the CAD view shows no geometry \
  (trust the folder, then Refresh)"

/-- The largest number of characters of the worker's words that a view shows. -/
def wordsMax : Nat := 300

/-- `t` as the view shows the CAD worker's words: one line, visible-safe, at most `wordsMax`
characters. -/
def shownWords (t : String) : String :=
  let t := t.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c
  let t := if t.length ≤ wordsMax then t else (t.take (wordsMax - 1)).copy ++ "…"
  Ideil.Term.Screen.safeText t

/-- What a change of the features says when the text of the document changed before it was made. -/
def changeDroppedText : String :=
  "The text changed before the part did, so nothing is written: try once more"

/-- What the words for a change begin with when the CAD worker gave no answer to it: they are no
refusal of the change. -/
def lostLead : String := "The CAD worker gave no answer: "

/-- What the status of a view starts with while what it shows is of an older text of the document
than its tab holds, or of the project before it changed. -/
def staleLead : String :=
  "Out of date (the document or its project changed; the new answer is coming): "

/-- What the status of a view starts with instead of `staleLead` when a request for the new answer
failed. The worker's words say why. -/
def staleFailedLead : String := "Out of date (there is no new answer): "

/-- What the status of a view starts with while no tab holds its document. -/
def goneLead : String :=
  "The document's tab is closed; this is the last text the view took: "

/-- What the status of a view says when the `#cad` command on the line `l`, which it was opened
from, gave no solid, with whether the document has other solids. -/
def noneText (l : Nat) (others : Bool) : String :=
  s!"The #cad command on line {l + 1} gave no solid." ++
    (if others then " The row at the top lists the solids of the other commands." else "")

/-- What the picture of the CAD layout says in place of a solid when the text beside it shows none:
how to begin a part. The first solids stand as buttons between the two lines
(`Ideil.UI.PxBegin`). Empty in every other case, also while the picture shows a sketch. -/
def beginLines (p : Cad.Pane) : Array String :=
  if p.restricted.isSome || p.srcGone || p.dueAt.isSome || p.listed != some p.version ||
      !p.solids.isEmpty || p.picksSketch then #[] else
  #["This part has no solid yet. Begin with one of these:",
    "The ribbon has them too, and Lean Text shows the file."]

/-- The most names of missing bodies in the status. -/
def missingNames : Nat := 3

/-- What the view says after a drawing that ended before it was whole (`Cad.Pane.halted?`): how much
is there, what goes on with it, and which bodies are missing. -/
def haltedText? (p : Cad.Pane) : Option String := do
  let why ← p.halted?
  let own := p.scene.filter fun o => o.version == p.version && some o.decl == p.pick
  let lead := if why == Cad.Pane.stoppedDrawing then "Stopped" else "This took too long"
  let some sc := own | return if p.showsBefore then
      s!"{lead}. {Cad.Pane.beforeText} is shown. Refresh View computes the new one."
    else s!"{lead}: nothing is drawn yet. Refresh View begins again."
  let names := (sc.scene.bodies.filter (·.state == .coming)).map (·.shown)
  if names.isEmpty then
    return s!"{lead}: the picture stays coarse. Refresh View tries again to make it finer."
  let n := sc.scene.bodies.size
  let rest := names.size - missingNames
  let some_ := (names.extract 0 missingNames).toList ++
    (if names.size ≤ missingNames then [] else
      [if rest == 1 then "one more" else s!"{rest} more"])
  return s!"{lead}: {n - names.size} of {n} bodies are drawn. Refresh View goes on with the rest; \
    Keep Bodies leaves fewer to draw. Missing: {Cad.listText some_}."

/-- What the view says while it shows the part before the change and computes the new one: how long
it waits for its first body, or what it waits for before. After Stop it says that. -/
def beforeText? (p : Cad.Pane) : Option String :=
  if !p.showsBefore || p.srcGone then none else
  if p.dueAt.isNone && p.halted?.isSome then haltedText? p else
  if p.dueAt.isNone && p.next?.isNone then none else
  let what := match p.next? with
    | some (.list _) => (p.loading.map (" " ++ ·)).getD ""
    | some (.scene ..) => if p.waitSecs < Cad.Pane.drawingAfter then "" else s!" {p.waitSecs} s"
    | _ => ""
  some s!"{Cad.Pane.beforeText}, computing…{what}"

/-- The view's status, in its own words (never the worker's): the part before the change while the
new one is computed (`beforeText?`); else a closed document tab or out of date first when it is,
then the solid by its place (`solidPlace`), then what is shown or awaited; or that
the command it was opened from gave no solid. -/
def statusText (p : Cad.Pane) : String :=
  if p.restricted.isSome then restrictedText else
  let lead := if p.srcGone then goneLead else
    if !p.outOfDate then "" else
    if p.dueAt.isNone && p.next?.isNone then staleFailedLead else staleLead
  if let some l := p.noneAt.filter fun _ => p.listed == some p.version then
    lead ++ noneText l (!p.inLayout && !p.solids.isEmpty) else
  if p.listed == some p.version && p.solids.isEmpty && p.parts.upTo?.isNone then
    lead ++ "No #cad command of this document gives a solid" else
  if let some t := beforeText? p then t else
  let who := match p.pick with
    | some d =>
      let sd := (p.solids.find? fun (sd : Cad.Solid) => sd.decl == d).getD { decl := d }
      s!"{solidPlace p sd}: "
    | none => ""
  if let some t := p.sketchText? then
    -- the text follows a drag, so the numbers on the screen are those of the source
    (if p.sketch.drag?.isSome then "" else lead) ++ who ++ t else
  if let some t := haltedText? p then lead ++ t else
  let body := match p.waitingText? with
    | some w =>
      if p.pictureAfter > 0 && !p.gpuWanted && p.shownPicture?.isNone then
        "Picture out of date. Waiting for the new view."
      else s!"{who}{w}"
    | none =>
      if p.pick.isNone then (if p.listed.isSome then "No solid" else "Waiting for the CAD worker")
      else
      if let some n := p.gpuShown? then
        let cut := if n.marksCut then " Not all marked parts are shown." else ""
        s!"{who}its triangles and edges, drawn by the GPU's 3D pass.{cut}" else
      if p.gpuWanted then s!"{who}waiting for the GPU's 3D pass…" else
      let gpu := match p.gpuRefused? with
        | some why => s!"{why}. "
        | none => ""
      let who := who ++ gpu
      let pic := p.shownPicture?.isSome
      let edges := !p.overlay.lines.isEmpty
      let what := if pic && edges then "the picture and its edges"
        else if pic then "the picture, without edges"
        else if edges then "no picture; the edges are drawn alone"
        else "no picture and no edges"
      let cut := if p.overlay.cut then s!" Only the first {Cad.maxSegments} segments of the \
        edges are drawn." else ""
      s!"{who}{what}.{cut}"
  lead ++ p.partText?.getD body

/-- Why the newest request for the solid shown failed, in the CAD worker's words, and why it refuses
the sketch shown. -/
def failedWords (p : Cad.Pane) : List String :=
  if p.dueAt.isSome || p.srcGone then [] else
  let mine := p.failed.filter fun (a, why) => a.version == p.version && match a with
    | .list _ => true
    | .scene _ d _ => p.pick == some d && !Cad.Pane.isHalt why  -- (`haltedText?` says it)
    | .sketch _ d => p.pick == some d
    | .links .. | .loft .. | .drag .. | .features _ | .state .. | .picks .. | .edit ..
    | .print .. | .printSave .. => false
    | .picture _ d w .. => p.pick == some d && w == p.way
  let refusal := if p.picksSketch then ((p.sketch.data?.map (·.refusal)).getD "") else ""
  (mine.back?.map (·.2)).toList ++ (if refusal.isEmpty then [] else [refusal])

/-- The words `t` of the worker about its mesh in plain words, for the CAD layout: how far the
drawing can be from the shape. What the bound rests on is told in the CAD view of the ordinary
window. The bound stays one that is computed and not proved. -/
def plainMesh (t : String) : String :=
  match t.splitOn "Mesh bound derived with one assumed step (within " with
  | [a, b] =>
    match b.splitOn ")." with
    | d :: rest =>
      let rest := ").".intercalate rest
      let rest := ["This bounds the triangles and polylines against the boundary in both \
          directions.", "The step is at the edges of faces.",
        "The calculation uses floating point.",
        "Every part is labeled approximate."].foldl (fun r x => r.replace x "") rest
      let rest := " ".intercalate ((rest.splitOn " ").filter (!·.isEmpty))
      s!"{a}The drawing is within {d} of the shape; that is computed, not proved.\
        {if rest.isEmpty then "" else " " ++ rest}"
    | [] => t
  | _ => t

/-- The CAD worker's words for the solid shown: why the newest request that failed failed, then the
message of the scene shown. They are the folder's text: the view writes them on a row of their own,
after `CAD worker:`. -/
def workerText? (p : Cad.Pane) : Option String :=
  -- (what it said of the part before the change is not said of the new one)
  let note := match p.shownScene?.filter fun _ => !p.showsBefore with
    | some sc => if sc.scene.message.isEmpty then [] else [sc.scene.message]
    | none => []
  match failedWords p ++ note with
  | [] => none
  | ws =>
    let ws := if p.inLayout then ws.map plainMesh else ws
    some s!"CAD worker: {shownWords ("; ".intercalate ws)}"

/-- The label of the picture of the CAD layout. The whole text is its tooltip (`noteTip`). -/
def shortLabel (p : Cad.Pane) : String :=
  if p.picksSketch then Cad.sketchLabel else
  "Approximate picture (the pointer here shows how)"

/-- True if the view shows its solid and there is nothing else to say about it: the picture is of
the text as it is, nothing is selected, awaited or failed, and the worker states how far the drawing
can be from the solid. -/
def plainly (p : Cad.Pane) : Bool :=
  !p.outOfDate && !p.srcGone && p.restricted.isNone && p.halted?.isNone && p.noneAt.isNone &&
  p.sketchText?.isNone && p.partText?.isNone && p.waitingText?.isNone && p.parts.upTo?.isNone &&
  p.gpuRefused?.isNone && p.gpuShown?.any (!·.marksCut) && p.shownScene?.any (·.scene.deviation > 0)

/-- What the view says when a face of the solid shown has no triangles, so that the picture has a
hole where the solid has none. It is empty when every face is drawn, and for a scene of edges alone,
of which the status speaks. The faces of a hidden body are not counted. -/
def missingText (p : Cad.Pane) : String :=
  let shape := ((p.meshScene?.filter fun _ => !p.showsBefore).map (·.scene)).getD {}
  let missing := shape.faces.filter fun f =>
    f.triCount == 0 && (shape.bodies[f.body]?).all (·.visible)
  let names := missing.map fun f =>
    if f.tags.isEmpty then f.kindText else f.nameText
  match names.toList with
  | [] => ""
  | [n] => s!"A face is missing in this picture: {n}. The solid has it."
  | ns =>
    let shown := if ns.length > 3 then ns.take 3 ++ ["others"] else ns
    s!"{ns.length} faces are missing in this picture: {Cad.listText shown}. The solid has them."

/-- What the view says when its picture ends before a refused step (`Cad.Parts.stopped?`). -/
def stoppedText (p : Cad.Pane) : String :=
  if p.dueAt.isSome || p.srcGone || p.listed != some p.version then "" else
  match p.parts.stopped? with
  | some x => Ideil.Term.Screen.safeText
      s!"{x.step} is refused. The picture shows the part up to {x.last}."
  | none => ""

/-- What the info rows of the picture of the CAD layout hold, with the kinds of `infoLines`: the
short label, then the faces that the picture lacks, then the status and the worker's words when they
say more than that the solid is shown. A part without a solid has none, because the picture says how
to begin (`beginLines`). -/
def layoutTexts (p : Cad.Pane) : Array (String × Nat) :=
  if !(beginLines p).isEmpty then #[] else
  let quiet := (failedWords p).isEmpty && p.shownScene?.all (·.scene.deviation > 0)
  let worker := if quiet then none else workerText? p
  let missing := missingText p
  let stopped := stoppedText p
  #[(shortLabel p, 0)] ++ (if stopped.isEmpty then #[] else #[(stopped, 4)]) ++
    (if missing.isEmpty then #[] else #[(missing, 4)]) ++
    (if plainly p then #[] else #[(statusText p, 1)]) ++
    (worker.map (·, 2)).toArray

/-- The whole text under the picture of the CAD layout, for the tooltip of its label. -/
def noteTip (p : Cad.Pane) : Option String :=
  if !p.inLayout || !(beginLines p).isEmpty then none else
  let own := [labelText p, stoppedText p, missingText p, statusText p].filter (!·.isEmpty)
  some ("\n".intercalate (own ++ (workerText? p).toList))

/-- The texts `texts`, each with its kind, wrapped to `w` columns in at most `rowsEach` rows, those
of the kind 3 in the rows of the controller. A longer text ends in `…`. -/
def wrapLines (p : Cad.Pane) (texts : Array (String × Nat)) (w : Nat) : Array (String × Nat) :=
    Id.run do
  let w := max w 2
  let extra := deviceRows p
  let mut out := #[]
  for (t, k) in texts do
    let ls := QuickPickState.wrapWords w t
    let ls := ls.map fun l => if l.length ≤ w then l else (l.take w).copy
    let rowsEach := if k == 3 then extra else if p.inLayout && k != 1 && k != 4 then 1 else rowsEach
    let shown := ls.extract 0 rowsEach
    let shown := if ls.size ≤ rowsEach then shown else
      shown.modify (rowsEach - 1) fun l => (l.take (w - 1)).copy ++ "…"
    for l in shown do out := out.push (l, if k == 3 then 1 else k)
  return if p.inLayout then
      -- the controller's lines are the last, and keep their place
      let own := out.size - min out.size extra
      out.extract 0 (min own (infoRows p - extra)) ++ out.extract own
    else out.extract 0 (infoRows p)

/-- What the info rows of a view `w` columns wide hold, each line with its kind (0: the view's
label, 1: status or controller, 2: the worker's words, 4: the faces that the picture lacks). Each
text wraps to `w` columns in at most `rowsEach` rows, plus `deviceRows` for the controller. Longer
texts end in `…`. The label comes first, so the worker's words can never stand in its place. -/
def infoLines (p : Cad.Pane) (w : Nat) : Array (String × Nat) :=
  let texts := (if p.inLayout then layoutTexts p else
      #[(labelText p, 0)] ++ (if (missingText p).isEmpty then #[] else #[(missingText p, 4)]) ++
        #[(statusText p, 1)] ++ ((workerText? p).map (·, 2)).toArray) ++
    (if deviceRows p == 0 then #[] else #[(p.controller.text, 3)])
  wrapLines p texts w

/-- The solid of the `#cad` command on the line `l` of `p`'s text: the solid whose term starts on
that line, else the first whose term starts after it with no other `#cad` command between, nor on
the line of that term (a command whose term starts on a later line). `none` when the command gave no
solid: the solid of another command is never taken for it. The lines are read only in the second
case. -/
def solidOfLine (p : Cad.Pane) (l : Nat) : Option Lean.Name :=
  match p.solids.find? (·.line? == some l) with
  | some sd => some sd.decl
  | none =>
    let after := p.solids.filterMap fun sd => sd.line?.bind fun t =>
      if t > l then some (t, sd.decl) else none
    match after.foldl (fun b x => if b.all (x.1 < ·.1) then some x else b) none with
    | none => none
    | some (t, d) =>
      let lines := (p.text.splitOn "\n").toArray
      if ((Cad.commandLines (lines.extract 0 (t + 1))).extract (l + 1)).any id then none
      else some d

/-- A sketch has its own camera. A second sketch keeps the original return view. -/
def beforeSketch? (p : Cad.Pane) : Option (Cad.Camera × Bool) :=
  if p.picksSketch then p.sketch.before?
  else if p.fitted || p.manualFrame then some (p.camera, p.manualFrame) else none

/-- `p` with the solid to show of its list: the one of the `#cad` command it was opened from
(`solidOfLine`), and none when that command gave none (`Cad.Pane.noneAt`). When the view was opened
from no command (a comment can speak of `#cad`), or its text no longer has one on that line: the
one shown, else the first solid, else the first sketch. Compare with the view before a new list
arrived, as a command can become a sketch without changing its name. -/
def picked (p : Cad.Pane) (previous : Cad.Pane := p) : Cad.Pane :=
  let byLine := p.pickLine.bind (solidOfLine p)
  let noneAt := if byLine.isSome || p.listed.isNone then none else p.pickLine.filter fun l =>
    (Cad.commandLines ((p.text.splitOn "\n").toArray.extract 0 (l + 1))).getD l false
  -- the part shown up to a feature stays until another solid is picked or the feature is gone
  let upTo? := if byLine.isSome || noneAt.isSome then none else p.parts.upTo?
  let p := { p with parts := { p.parts with upTo? } }
  let pick := if noneAt.isSome then none else
    byLine <|> upTo? <|>
      (p.pick.filter fun d => p.solids.any (·.decl == d)) <|>
        (((p.solids.find? (!·.sketch)) <|> p.solids[0]?).map (·.decl))
  -- A new list can rename a solid step. Only entering a sketch needs a new direction.
  let q := { p with pick, noneAt, fitted := p.fitted && pick == p.pick }
  if q.picksSketch && (pick != previous.pick || !previous.picksSketch) then
    { q with fitted := false, manualFrame := false
             sketch := { q.sketch with before? := beforeSketch? previous } }.refreshOverlay
  else q.refreshOverlay

end RunCad

/-- Discard the answers and pending request of a closed or refused worker. Keep the scene
and move counters so that new meshes and gestures cannot reuse old identifiers. -/
def Cad.Pane.withoutWorker (p : Cad.Pane) : Cad.Pane :=
  { p with
    solids := #[], listed := none, pick := none, noneAt := none, failed := #[], asking := none,
    scene := none, kept := #[], picture := none, overlay := {}, gpu := none, pictureAfter := 0,
    fitted := false, sel := {}, seek? := none, links := none,
    picks := none, loft := none, owner := none, ownerButton := .none, sketch := {}, parts := {} }

namespace RunSketch

/-- What a drag says when something else changed the text. -/
def elsewhereText : String := "The text was changed elsewhere, so the drag ended"

/-- The view `p` without a drag. -/
def dropped (p : Cad.Pane) : Cad.Pane :=
  { p with sketch := { p.sketch with drag? := none, hold? := none } }

end RunSketch

/-- The view with the change of the features that it waits for given up: the text is another one, or
it is gone. -/
def Cad.Pane.changeDropped (p : Cad.Pane) : Cad.Pane :=
  match p.writing? with
  | none => p
  | some w =>
    let written : Cad.Written :=
      { serial := w.serial, result := .error RunCad.changeDroppedText }
    { p with writing? := none, written? := some written }

namespace State

/-- `s` with `f` applied to the CAD view of `src` (in either editor group). -/
def modifyCad (s : State) (src : System.FilePath) (f : Cad.Pane → Cad.Pane) : State :=
  match s.docs.findIdx? (·.kind == .cad src) with
  | some i => { s with docs := s.docs.modify i fun d => { d with cad := f d.cad } }
  | none =>
    match s.other? with
    | some g =>
      match g.docs.findIdx? (·.kind == .cad src) with
      | some i =>
        let docs := g.docs.modify i fun d => { d with cad := f d.cad }
        { s with other? := some { g with docs } }
      | none => s
    | none => s

/-- The preview that the picture of the CAD view `p` shows, when it shows one. -/
def trialShown? (s : State) (p : Cad.Pane) : Option Cad.Tried := do
  let t ← s.trial?
  if t.src != p.src then none
  t.shown?

/-- The box of the picture the user sees. A displayed preview takes the place of
the document, even if the latter does not have a scene yet. -/
def cadFitBox? (s : State) (p : Cad.Pane) : Option Cad.Box :=
  match s.trialShown? p with
  | some r => some r.scene.scene.box
  | none => p.viewBox?

/-- The text of the tab `d`. -/
private def tabText (d : EditorDoc) : String := "\n".intercalate d.buf.lines.toList

/-- True if a CAD view is open in either editor group: what a 3D input device steers when one is
shown. -/
def cadViewOpen (s : State) : Bool := s.allDocs.any (·.kind.isCad)

/-- The document of the CAD view that the focused editor group shows, if it shows one. -/
def activeCadView? (s : State) : Option System.FilePath := s.cur.kind.cadSrc?

/-- A new tab with the CAD view of the text tab `d`. With `pickLine`, it first shows the solid of
the `#cad` command on that line. -/
def newCadView (d : EditorDoc) (pickLine : Option Nat := none) : EditorDoc :=
  let src := d.doc.path
  let pane : Cad.Pane :=
    { src, version := 1, text := tabText d, readAt := d.doc.readAt,
      srcGen := some (d.uid, d.editGen), pickLine }
  { doc := { path := RunCad.viewPath src, displayName := RunCad.displayName src, existed := true },
    buf := Buffer.ofLines #[""], readOnly := true, kind := .cad src, gitHunks := some #[],
    lang := .text, cad := pane }

/-- Opens the CAD view of the active Lean tab (or focuses it). With `side`, it opens in the other
editor group, or as a tab here when the window is too narrow for a split. With the cursor on the
line of a `#cad` command, that command's solid is shown, or that it gave none. -/
def openCadView (s : State) (side : Bool) : State × Array Cmd :=
  if let some src := s.cur.kind.cadSrc? then
    s.say s!"This is the CAD view of {src.fileName.getD src.toString}" else
  if s.cur.lang != .lean || s.cur.kind != .text then
    s.say "CAD: Open CAD View to the Side: the active tab is not a Lean file" else
  let d := s.cur
  let src := d.doc.path
  let line := d.buf.cur.line
  let pickLine := if Cad.lineHasCad (d.buf.lines.getD line "") then some line else none
  let newDoc := newCadView d pickLine
  -- a view that exists shows the solid of the line it is opened from
  let repick (s : State) : State := s.modifyCad src fun p =>
    let q := RunCad.picked { p with pickLine }
    if pickLine.isSome && q.pick != p.pick then { q with manualFrame := false } else q
  if side && (s.isSplit || s.splitRefused?.isNone) then
    let (s, c) := s.openInOtherGroup ((s.allDocs.find? (·.kind == .cad src)).getD newDoc)
    (repick s, c)
  else
  let (s, c0) := s.toGroupWith (·.kind == .cad src)
  match s.docs.findIdx? (·.kind == .cad src) with
  | some i =>
    let (s, c) := s.switchTab i
    (repick s, c0 ++ c)
  | none =>
    let s := s.modifyDoc fun x => { x with undo := x.undo.breakGroup }
    ({ s with docs := s.docs.push newDoc, active := s.docs.size, focus := .editor,
              message := RunCad.displayName src }, #[.docSwitched])

/-- True for the tab of the document `src`. -/
def holds (src : System.FilePath) (d : EditorDoc) : Bool :=
  d.kind == .text && d.doc.path == src

/-- The tabs of `src` in identity order. A change of focus can exchange the groups. -/
def tabsOf (s : State) (src : System.FilePath) : Array (Nat × Nat × Nat) :=
  let tabs := (s.allDocs.filter (holds src)).map fun d => (d.uid, d.incarnation, d.editGen)
  tabs.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1

/-- Update hook: each CAD view of the focused group follows its document tab, taking its text
`RunCad.debounceMs` after the last edit under its next version: each edit moves the time on
(`Cad.Pane.dueGen`), and the view is out of date from the edit on (`Cad.Pane.outOfDate`). When the
same text has another place now (`Document.readAt`), the view takes it at once. A view
whose document no tab holds (closed, or its file renamed) keeps its last text and says so
(`Cad.Pane.srcGone`). -/
def refreshCadGroup (s : State) : State := Id.run do
  if !s.docs.any (·.kind.isCad) then return s
  let mut s := s
  for i in [0:s.docs.size] do
    let d := s.docs[i]!
    let some src := d.kind.cadSrc? | continue
    -- Another edit can remove the sketch altogether. End its drag before asking for a list.
    -- A reread can fail before the last move can be retried. Only a refusal for this
    -- version of the list or the picked sketch is relevant. Earlier edits stand.
    let endReason? :=
      if d.cad.sketch.hold?.any (fun h => s.tabsOf src != h.tabs) then
        some RunSketch.elsewhereText
      else if d.cad.sketch.hold?.any (·.released) then
        let p := d.cad
        let failed := p.failure? (.list p.version) <|>
          p.pick.bind fun decl => p.failure? (.sketch p.version decl)
        failed.map fun why =>
          s!"The last move could not be applied. Try Refresh View. {RunCad.shownWords why}"
      else none
    if let some why := endReason? then
      let p := RunSketch.dropped d.cad
      let q := { p.sketch with note := why }
      s := { s with docs := s.docs.set! i { d with cad := { p with sketch := q } } }
    let d := s.docs[i]!
    let some sd := s.allDocs.find? (fun x => x.kind == .text && x.doc.path == src)
      | if !d.cad.srcGone then
          -- (a change that waits has no text to go into)
          let p := d.cad.changeDropped
          let cad := { p.detached with srcGone := true, dueAt := none, dueGen := none }
          s := { s with docs := s.docs.set! i { d with cad } }
          if d.cad.writing?.any (·.use == .write) then
            s := s.withMessage RunCad.changeDroppedText
        continue
    let p := { d.cad with srcGone := false }
    let gen := (sd.uid, sd.editGen)
    -- (a save changes the digest of the origin and not the text: no new scene for it)
    let samePlace (p : Cad.Pane) := p.readAt.map (·.place) == sd.doc.readAt.map (·.place)
    if p.srcGen == some gen && samePlace p then
      if d.cad.srcGone then s := { s with docs := s.docs.set! i { d with cad := p } }
      continue
    let seek? := if samePlace p && s.form?.isNone then p.seekAfter? gen else none
    -- The hold has already passed the check against every source tab above.
    let q := p.unpicked
    let sketch := if samePlace p && p.sketch.hold?.isSome then p.sketch else q.sketch
    let p := { q with seek?, sketch }
    -- a change of the features is made in the text for which it was asked, or not at all
    let dropped? := p.writing?.filter (·.gen != gen)
    let p := if dropped?.isSome then p.changeDropped else p
    if dropped?.any (·.use == .write) then s := s.withMessage RunCad.changeDroppedText
    let wait := if p.sketch.live || p.writing?.isSome then 0 else RunCad.debounceMs
    let due := if p.srcGen == some gen then s.nowMs
      else if p.dueGen == some gen then p.dueAt.getD (s.nowMs + wait)
      else s.nowMs + wait
    let p := if s.nowMs ≥ due then
        let text := tabText sd
        { p.afterSourceEdit text with
          version := p.version + 1, text, readAt := sd.doc.readAt,
          -- (trust is asked again for a text from another place)
          restricted := if samePlace p then p.restricted else none,
          srcGen := some gen, dueAt := none, dueGen := none, failed := #[] }.ofAbove
      else { p with dueAt := some due, dueGen := some gen }
    s := { s with docs := s.docs.set! i { d with cad := p } }
  return s

/-- The form keeps the user's entries. Offers from the previous picture no longer describe this
one. A click that waits for names is kept when the part in front has a reference, which alone tells
it in the next scene. -/
private def forgetOldClicks (s : State) : State := Id.run do
  let some f := s.form? | return s
  let some d := s.allDocs.find? (·.kind == .cad f.src) | return s
  let p := d.cad
  if !p.outOfDate && p.listed == some p.version then return s
  let fields := f.spec.fields.map fun x =>
    match x.kind with
    | .pick kind least most _ =>
      if kind == .body || kind == .edges || x.id == "makers" || x.id == "holes" then
        { x with kind := .pick kind least most #[], seen := "" }
      else x
    | _ => x
  -- Keep the source terms. Only the new names can give them places in the new picture.
  let entries := f.entries.map fun e =>
    match e with
    | .picks ps => Form.Entry.picks (ps.map fun q =>
      if q.kind == .faces || q.kind == .edges then { q with ref? := none, more := #[] } else q)
    | _ => e
  let kept := f.held.filter fun c => (c.hits[0]?.bind (·.2)).isSome
  -- (no scene has the number 0, so the places in the old one are not read again)
  let held := kept.map ({ · with scene := 0 })
  let missed := if kept.size == f.held.size then f.missed else
    "The picture has changed. Click there again."
  let form := { f with
    spec := { f.spec with fields }, held, late? := none, named? := none, marked := none,
    entries, fromTip? := none, missed }
  return { s with form? := some form }

/-- `refreshCadGroup` for both editor groups, including the open form. -/
def refreshCadViews (s : State) : State :=
  let s := s.refreshCadGroup
  let s := if s.isSplit then (s.swapped.refreshCadGroup).swapped else s
  s.forgetOldClicks

/-- `f` applied to the view of `src` for an answer of the session `sid` to the request `n`: the
request is no longer waited for, and an answer of another session than the view's is dropped. -/
def cadAnswer (s : State) (src : System.FilePath) (sid n : Nat) (f : Cad.Pane → Cad.Pane) :
    State × Array Cmd :=
  (s.modifyCad src fun p =>
    if sid != p.sid || p.asking != some n then p else f { p with asking := none }, #[.redraw])

/-- An ordinary read yields its slot even when the source closed or changed during the
request. The view accepts no geometry, names or row details until it takes the new text. -/
def cadReadAnswer (s : State) (src : System.FilePath) (sid n : Nat)
    (f : Cad.Pane → Cad.Pane) : State × Array Cmd :=
  s.cadAnswer src sid n fun p => if p.srcGone || p.dueAt.isSome then p else f p

/-- The solids of the document at `version` (`AppMsg.cadListed`), for the view of `src`. -/
def cadListedMsg (s : State) (src : System.FilePath) (sid n version : Nat)
    (solids : Array Cad.Solid) : State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    if version != p.version then p else
    let previous := p
    let p := { p with solids, listed := some version }
    match p.parts.stopped? with
    | none => RunCad.picked p previous
    | some x =>
      -- the new text is tried as a whole; what was shown stays until then, as out of date
      let scene := p.scene.map ({ · with decl := x.solid })
      RunCad.picked { p with scene, pick := some x.solid
                             parts := { p.parts with upTo? := none, stopped? := none } } previous

/-- The scene for the selected part. A preview keeps its camera while the document
behind it loads. In both layouts the final body completes the automatic fit. -/
def cadSceneMsg (s : State) (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
    (msg : Cad.SceneMsg) : State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    if version != p.version || p.sceneOf? != some decl then p else
    let p := { p with waitFrom? := p.waitFrom?.map fun _ => s.nowMs }
    -- a scene that comes whole just after Stop is no stopped one
    let whole := msg.scene.coming == 0
    let p := if whole then { p with failed := p.failed.filter fun f => !Cad.Pane.isHalt f.2 } else p
    -- the bodies that are drawn stay until the finer scene has all of them
    if msg.scene.coming > 0 && p.scene.any fun o => o.version == version && o.decl == decl &&
        o.scene.coming == 0 && o.divisions < msg.divisions then p else
    let sc := msg.scene.hiding p.hidden
    let id := p.scenes + 1
    -- a finer scene of the same text has the same parts at the same places, once all bodies are
    -- there
    let finer := p.scene.any fun o =>
      o.version == version && o.decl == decl && o.scene.coming == 0 && sc.coming == 0
    let settled := p.load.steps.all (· ≤ msg.divisions) && sc.coming == 0
    let load := if settled then p.load.settled (s.nowMs - p.askedAt) else p.load
    -- the ranges of links are of one text: another one asks again, also for an equal scene
    let links := if finer then p.links.filter (·.sceneHash == sc.sceneHash) else none
    let p := { p with
      scene := some { id, version, decl, scene := sc, divisions := msg.divisions,
                      worker := msg.worker, run := msg.run }, scenes := id,
      load, links, sel := p.sel.follow sc links finer }
    let p := if (s.trialShown? p).isSome then p else if p.picksSketch then
        let first := p.sketch.behind?.isNone
        let p := { p with sketch := { p.sketch with behind? := some p.sketch.above } }
        match p.sketch.data? with
        | some d =>
          if p.manualFrame || (!first && sc.coming != 0) then p else
          { p with camera := p.cameraAt d, fitted := true }
        | none => p
      else if p.halted?.isSome then p.fitVisible sc else p.fitScene sc
    p.refreshOverlay

/-- A picture of the document at `version` (`AppMsg.cadPictured`). -/
def cadPicturedMsg (s : State) (src : System.FilePath) (sid n : Nat) (pic : Cad.Picture) :
    State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    let expected := Cad.Ask.picture pic.version pic.decl pic.way pic.size pic.sceneHash
      pic.marks.utf8ByteSize pic.hidden
    if p.next? != some expected || pic.frame.size != 13 then p else
    ({ p with picture := some pic, pictureAfter := 0 } : Cad.Pane).refreshOverlay

/-- Which source text made the parts of the scene shown (`AppMsg.cadLinked`). Links of another scene
are dropped, and links for another number of faces count as a failure. -/
def cadLinkedMsg (s : State) (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
    (links : Cad.Links) : State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    match p.shownScene? with
    | none => p
    | some sc =>
      if version != p.version || sc.version != version || sc.decl != decl ||
          links.sceneHash != sc.scene.sceneHash then p
      else if links.faces.size != sc.scene.faces.size then
        let ask := Cad.Ask.links version decl links.sceneHash
        { p with failed := p.failed.push (ask, "the links are not those of the scene's faces") }
      else { p with links := some links, sel := p.sel.follow sc.scene links true }

/-- The kinds that a loft of the document can have (`AppMsg.cadLofted`), when it is the solid
picked. -/
def cadLoftedMsg (s : State) (src : System.FilePath) (sid n : Nat) (d : Cad.LoftData) :
    State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    if d.version != p.version || p.pick != some d.decl then p else { p with loft := some d }

/-- A sketch of the document (`AppMsg.cadSketched`), when it is the one picked. -/
def cadSketchedMsg (s : State) (src : System.FilePath) (sid n : Nat) (d : Cad.SketchData) :
    State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    if d.version != p.version || p.pick != some d.decl || !p.picksSketch then p else
    -- (a sketch whose plane is another one is seen square again)
    let moved := p.sketch.data?.any fun o => o.decl == d.decl && o.frame != d.frame
    { p with sketch := p.sketch.reading d, fitted := p.fitted && !moved }

/-- The numbers after a move of the dragged sketch point (`AppMsg.cadDragged`): taken when they are
of the sketch shown, for a move that waits for them (`Cad.MoveCount.takes`), and as many as it
has. -/
def cadDraggedMsg (s : State) (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
    (serial : Nat) (values : Array UInt64) (note : String) : State × Array Cmd :=
  s.cadAnswer src sid n fun p =>
    match p.sketch.data?, p.sketch.drag? with
    | some d, some _ =>
      if version != p.version || d.version != version || d.decl != decl ||
          !p.moves.takes serial then p else
      let p := { p with moves := p.moves.took serial }
      -- (when these are not the numbers of this sketch, the move still counts as answered)
      if values.size != d.values.size then p else
        let d := { d with values := ⟨values.map Float.ofBits⟩, exact := false }
        let q := { p.sketch with data? := some d, moved := true, note }
        { p with sketch := q }
    | _, _ => p

/-- A stopped or failed stream can leave a partial scene on screen. Fit that last box
when the document itself is shown. -/
private def fitStopped (s : State) (p : Cad.Pane) : Cad.Pane :=
  if p.picksSketch || (s.trialShown? p).isSome then p else
  match p.shownScene? with
  | some sc => if sc.scene.coming == 0 then p else p.fitVisible sc.scene
  | none => p

/-- A request of the view of `src` failed with `why` (`AppMsg.cadFailed`). `restricted`: the
folder is not trusted, and the view asks for nothing more until Refresh. -/
def cadFailedMsg (s : State) (src : System.FilePath) (sid n : Nat) (ask : Cad.Ask) (why : String)
    (restricted : Bool) : State × Array Cmd :=
  s.cadAnswer src sid n fun p =>
    if restricted then { p.withoutWorker with restricted := some why } else
    -- A queued export may have taken precedence while this task was running. Its
    -- failure still counts, so it cannot end the new worker just before Write.
    let waiting := p.printing.isSome && ({ p with printing := none } : Cad.Pane).next? == some ask
    -- a move of the pointer since does not make the refusal of a drag another one
    if !waiting && p.next? != some ask && !(ask matches .drag ..) then p else
    if let .drag v _ _ serial .. := ask then
      -- The text may have advanced while the request was in flight. Retry on its new sketch.
      if v != p.version || p.sketch.drag?.isNone || !p.moves.takes serial then p else
      { p with
        moves := p.moves.took serial
        sketch := { p.sketch with note := RunCad.shownWords why } } else
    -- (the rows of the features say whether a state is still to come)
    let parts := { p.parts with stamp := p.parts.stamp + 1 }
    let p := { p with failed := p.failed.push (ask, why), pictureAfter := 0, parts }
    match ask with
    | .scene v d _ =>
      -- a coarse scene of this text stays when the finer one fails, and in the CAD layout the one
      -- before it until the last step that is built is known (`State.partStopped`)
      -- one that only took too long does not say that the part before the change is gone
      if p.scene.any fun o => (p.inLayout || o.version == v || Cad.Pane.isHalt why) && o.decl == d
        then s.fitStopped p else
      ({ p.forget d with scene := none, picture := none } : Cad.Pane).refreshOverlay
    | _ => p

/-- The 3D pass's report `note` of the CAD view of `src` (from the GUI shell, before the frame that
shows it): the view takes it, and its overlay follows (the edges are drawn over the picture of the
CPU only when the pass does not draw the scene). -/
def cadGpuNoted (s : State) (src : System.FilePath) (note : Cad.GpuNote) : State :=
  s.modifyCad src fun p => ({ p with gpu := some note } : Cad.Pane).refreshOverlay

/-- Ends the drawing under way in the active CAD view, or in the one beside the active tab. The
bodies that are drawn stay (`Cad.Pane.halt`). -/
def cadStop (s : State) : State × Array Cmd :=
  let tab := if s.cur.kind.isCad then some s.cur else s.otherCur?.filter (·.kind.isCad)
  match tab.bind fun d => d.kind.cadSrc?.map (·, d.cad) with
  | none => s.say "Not a CAD view"
  | some (src, p) =>
    if !(p.next? matches some (.scene ..)) then s.say "Nothing is being drawn" else
    (s.modifyCad src fun p =>
      (s.fitStopped (p.halt Cad.Pane.stoppedDrawing)).refreshOverlay, #[.redraw])

/-- The action `a` on the active CAD view. -/
def cadAct (s : State) (a : RunCad.Action) : State × Array Cmd :=
  if !s.cur.kind.isCad then s.say "Not a CAD view" else
  if s.cur.cad.restricted.isSome && a != .refresh then (s, #[]) else
  if a == .stop then s.cadStop else
  (s.modifyDoc fun d =>
    let p := d.cad
    let box := s.cadFitBox? p
    let fit (c : Cad.Camera) : Cad.Camera := match box with
      | some b => c.fit b
      | none => c
    let manualFrame := p.manualFrame && a == RunCad.Action.refresh
    let stamp := if a == RunCad.Action.refresh then p.parts.stamp + 1 else p.parts.stamp
    let p := { p with pictureAfter := 0, manualFrame, parts := { p.parts with stamp } }
    let p : Cad.Pane := match a with
      | .view v => { p with camera := fit (p.camera.standard v) }
      | .fit => { p with camera := fit p.camera }
      | .fitSelection => match p.selectionBox? with
        | some b => { p with camera := p.camera.fit b, manualFrame := true }
        | none => p
      | .refresh =>
        -- (after a drawing that ended early, what is drawn stays, and the rest is asked for)
        -- (so does the part before the change until the new one is there)
        if (p.halted?.isSome && !p.outOfDate) || p.showsBefore then { p with failed := #[] } else
        -- Refill the worker's scene cache as well after a timeout or restart.
        { p with failed := #[], restricted := none, scene := none, kept := #[], picture := none }
      | .stop => p
    { d with cad := p.refreshOverlay }, #[.redraw])

/-- Shows the solid `i` of the active CAD view's list. -/
def cadPick (s : State) (i : Nat) : State × Array Cmd :=
  if !s.cur.kind.isCad then (s, #[]) else
  match s.cur.cad.solids[i]? with
  | none => (s, #[])
  | some sd =>
    (s.modifyDoc fun d =>
      if d.cad.pick == some sd.decl then d else
      let p := { d.cad.leaving with
        pick := some sd.decl, pickLine := none, noneAt := none, fitted := false,
        manualFrame := false, scene := none,
        picture := none, sel := {}, links := none, loft := none, sketch := {}
        parts := { d.cad.parts with upTo? := none } }
      let p := if sd.sketch then
          { p with sketch := { p.sketch with before? := RunCad.beforeSketch? d.cad } }.ofAbove
        else p
      { d with cad := p.arriving.refreshOverlay }, #[.redraw])

/-- Shows the solid `k` places after the shown one (`k = -1`: before), round the list. When none is
shown, `k = 1` shows the first and `k = -1` the last. -/
def cadPickStep (s : State) (k : Int) : State × Array Cmd :=
  let p := s.cur.cad
  let n := p.solids.size
  if n == 0 then (s, #[]) else
  let i : Int := match p.solids.findIdx? (some ·.decl == p.pick) with
    | some i => i
    | none => if k > 0 then -1 else 0
  s.cadPick (((i + k) % (n : Int) + n) % n).toNat

/-- Keys on a CAD view: Esc closes it (in the CAD layout it goes to the text beside it), `f` fits,
`[` and `]` show the previous and the next solid. `none`: not a CAD view, or a key for the usual
handler. -/
def cadKey (s : State) (k : Key) (m : Mods) : Option (State × Array Cmd) :=
  if s.focus != .editor || !s.cur.kind.isCad || s.overlay.isSome || s.mode != .normal then
    none else
  if m.ctrl || m.alt then none else
  match k with
  | .esc => some (if s.cadLayout.on then s.focusGroup 0 else s.closeTabNow s.active)
  | .char 'f' => some (s.cadAct .fit)
  | .char '[' => some (s.cadPickStep (-1))
  | .char ']' => some (s.cadPickStep 1)
  | _ => none

/-- The mouse on a CAD view: the toolbar buttons and the solids. Any other press in the area only
focuses the editor. -/
def cadMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if !s.cur.kind.isCad || s.overlay.isSome || s.mode != .normal then none else
  let l := layout s
  if !(RunCad.area l).contains m.col m.row then none else
  let s := { s with focus := .editor }
  match m.kind with
  | .press =>
    if m.button != .left then some (s, #[]) else
    match RunCad.buttonAt l s.cur.cad m.col m.row with
    | some a => some (s.cadAct a)
    | none =>
      match RunCad.solidAt l s.cur.cad m.col m.row with
      | some i => some (s.cadPick i)
      | none => some (s, #[])
  | _ => some (s, #[])

/-- The pointer over a CAD view: `some true` over a button or a solid (a hand), `some false` in
other places of its area, `none` outside or on another tab. -/
def cadPointer? (s : State) (col row : Nat) : Option Bool :=
  if !s.cur.kind.isCad || s.overlay.isSome || s.mode != .normal then none else
  let l := layout s
  if !(RunCad.area l).contains col row then none else
  some ((RunCad.buttonAt l s.cur.cad col row).isSome || (RunCad.solidAt l s.cur.cad col row).isSome)

end State

namespace RunCad

/-- The commands of the CAD view. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .cadViewSide => some (s.openCadView true)
  | .cadFront => some (s.cadAct (.view .front))
  | .cadTop => some (s.cadAct (.view .top))
  | .cadRight => some (s.cadAct (.view .right))
  | .cadIso => some (s.cadAct (.view .iso))
  | .cadBack => some (s.cadAct (.view .back))
  | .cadLeft => some (s.cadAct (.view .left))
  | .cadBottom => some (s.cadAct (.view .bottom))
  | .cadFit => some (s.cadAct .fit)
  | .cadRefresh => some (s.cadAct .refresh)
  | .cadStop => some s.cadStop
  | .toggleSpaceMouse =>
    let on := !(s.spaceMouseChoice.orElse fun _ => s.configSaved.spaceMouse).getD true
    let choice := if on then "on" else "off"
    let message := s!"SpaceMouse {choice}. Axes and buttons are not yet confirmed on a device."
    some ({ s with spaceMouseChoice := some on, message }, #[.redraw])
  | _ => none

end RunCad

end Ideil.UI
