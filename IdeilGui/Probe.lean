/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadDrawn
import Ideil.UI.RunCadTree
import Ideil.UI.State.Groups
import Ideil.UI.State.Layout
import Ideil.UI.State.Access
import Ideil.UI.State.Blueprint
import Ideil.UI.State.Doc
import Ideil.UI.State.Engine
import Ideil.UI.State.Record
import Ideil.UI.PxTargets
import IdeilGui.WebTest
import IdeilGui.Render
import Ideil.UI.MathView
import Ideil.Rt.TestHooks
import Ideil.UI.Panel
import Ideil.UI.Search
import Ideil.UI.Composition
import Ideil.UI.RunCad

/-!
# Scripted GUI assertions: what `expect` and `probe` read

The GUI shell (`IdeilGui.Loop.present`) of the test build leaves here the state and the composed
screen of each presented frame (`lastState`, `lastScreen`: two `IO.Ref` writes). The product keeps
nothing (`wanted`). The `expect <key> … <op> <pattern>` and `probe <key>` steps of a script
(`IdeilGui.Script`) read them through `value`. Thus a run in the real window can make assertions
on behavior, not on pixels. Examples are the active tab, the cursor, the overlay, the text on screen
and the named targets.

## Probe keys

* `tab`, `title`, `file`, `kind`: the name of the active tab, the window title
  (`name • — IDEiL`), its path, its kind.
* `cursor`, `line`, `lines`, `scroll`: `line:col` (1-based), the text of the cursor line, the line
  count, and the first line that the focused editor shows (1-based).
* `composition`, `imerect`: the input method's composition as `text|start|len` (`|0|0` without
  one), with `|k` after it when it takes the place of `k` code points before the caret, and where
  its candidate window goes (`x y w h` in window points, `Composition.rect?`), or `none`.
* `dirty`, `readonly`, `diags`: `true` or `false`, and the diagnostics count.
* `marks`: the declaration marks of the gutter in the first 200 lines of the active document
  (`Chrome.declMark`), as `line:glyph` (1-based) joined by spaces. `none` without one.
* `progress`: `line <n>` when the engine elaborates line n of the file (1-based), else `idle`
  (also before the worker of the file reported anything).
* `tabs`, `tabs2`, `group`, `docs`: the tab names of the focused group (`*` = dirty) joined by
  ` | `, and those of the other group. Then the index of the focused group, and the tab count.
* `focus`, `mode`, `overlay`: the focus (`editor`, `sidebar`, …), the mode, and the overlay (`none`,
  `pick <mode> <query>`, `menu <rows>`, `dialog <title> [<buttons>]` or `popup`).
* `quit-discard`: the Tab presses from the selected button of an open quit question to its button
  that quits without a save (`quitDiscardText`), or `none`.
* `dialogrows`: the lines of the open dialog's body that the box shows, as the GUI draws them
  (`dialogRowsText`), joined by ` | `, or `none`.
* `message`, `clipboard`: the message (the text of the toast), and the internal clipboard.
* `engine`, `workers`: the engine label of the status bar, and the engine workers kept for the open
  documents with their memory (`EngineWorkers.message`).
* `refs`, `refcount`: the rows of the References tab as `<path>:<line>:<col>`, joined by `; `, and
  their number. Lines and columns are 1-based. A `!` follows a row of a file edited after its
  build.
* `panel`, `sidebar`, `infoview`, `prefs`: the tab and height of the panel (`hidden`), if the side
  bar and the infoview show, and the layout preferences.
* `image`: the zoom of the active image tab, as its toolbar names it (`fit`, `300%`), or `none` on a
  different tab.
* `cad`: the first CAD view of either group: `v<version> solids=<n> picture=<bool> edges=<n>
  stale=<bool> restricted=<bool> failed=<n>`, or `none` without one. `bodies` is the number of
  bodies in its scene, `coming` that of those whose picture is not there yet.
  The `pixels`, `refined` and `ms` fields give the CPU picture side, whether that picture
  supersedes a preview, and the editor clock.
* `cadframed` checks whether all eight corners of the mesh box project into the first CAD view.
  It gives `part` or `preview`, then `fits` or `cropped`, and `none` without a mesh.
* `camera`: target, direction, up and half width of the active CAD view.
* `cadtext`: the status row and the worker's row of that view (`RunCad.statusText`,
  `RunCad.workerText?`), joined by ` / `, or `none` without one.
* `cadtrial`: the preview of the open form: the state line, what the picture shows of it
  (`shown=<marks> at <divisions>`, `shown=none`), and the milliseconds from the last change of a
  value to each step (`Ideil.UI.Cad.Trial.stepsText`), then what the worker said of a scene that
  failed; `none` without one.
* `cadsha`: the hash of the complete scene bytes, empty until all bodies are drawn.
* `cadsource`: the document of the first CAD view, also while another tab is active: `dirty=`,
  `undo=<steps>`, `lines=`, `cylinder=<whether that word is in the text>` and `diags=`; `none`
  without one.
* `imagesource`: the lines under the picture of the active image tab, as it draws them
  (`State.imageLines`: the lines of the standing that the file records, then those of the source
  line), joined by ` / `. It is `none` without a record, or on a different tab.
* `pinned`, `paused`, `goals`: the pin and pause of the infoview, and the goal lines.
* `scratch`, `scratchrows`: the input of the Scratchpad (a newline as `⏎`), and its output rows
  (`cmd|ok|err|info: text`, joined by ` / `).
* `restored`: the notice of the active tab when it was restored from its recovery copy (`none`).
* `webtabs`: `id url [detached] [failed]` of each web tab, joined by `; `.
* `freshness`: the freshness of the blueprint (`fresh`, `stale [chapters]`, `building`,
  `unknown`), its status label, and ` building` when a build runs.
* `screen`, `chrome`: `screen` gives the cell text of the frame (rows joined by newlines) and the
  texts of its pixel chrome. `chrome` gives only the texts of the chrome.
* `targets`, `target <name>`, `targetrects`: each named target (`Ideil.UI.PxTargets`), the `x y w h`
  of one (`none`), and each target as `name x y w h` (joined by `; `, for the golden masks).
* `titleinset`: the space in points reserved for traffic lights, or `none` without pixel geometry.
* `tabbutton <name>`: the icon in the frame at the tab's close target (`dirty`, `close` or `none`).
* `cursorpt`, `hover`, `window`, `cell`:
  * the point of the text cursor, and the hover point `x y` of the pointer (both in window points,
    `none`);
  * the window that the frame was laid out for (in points, or `cells <cols> <rows>` without pixel
    chrome);
  * the cell `w h` of the editor font in hundredths of a point (`none`).
* `hovertext`: the signature and doc of the hover box (`none`).
* `theme`, `follow`, `appearance`:
  * the name of the theme;
  * the follow of the macOS appearance (`on` or `off`), and the appearance of the system last read
    (`light`, `dark`, `unread`);
  * the appearance of the window last set, which the title bar and the web tabs show (`light`,
    `dark`, `unset`).
* `themepair`: the Pair view of the theme designer. It is the shown mode, the other mode and the
  name of its theme (`Dark Light IDEiL Light`), `<shown> pending` before it is drawn, or `off`.
* `themeslot`: the selection of the theme designer as the probe line names it (`chrome.status bg`,
  `token.keyword`, `seed keyword`), or `none` on a different tab.
* `math`: `ready R failed F drawn D`. These are the formulas that LeAnTeX laid out and rejected,
  and the formulas drawn in this frame.
* `store`: `ops N pool B dropped D cut C`. This is the op store of the GUI after the last frame
  that sent its chrome. It has its entries, its pool bytes, and the ops that it dropped because it
  had no room (always 0 unless memory ran out). `cut` is the formulas that the frame did not
  include so that its chrome fits (0 unless it held hundreds of thousands of formula ops).
* `fileicons`: `stored N` (the drawn file icons that the shell stored, `IdeilGui.FileIconStore`).
  Then the keys of the drawn file icons that the last frame drew (`fi.<name>.<l|d>.<pixels>`), in
  op order.
* `masks`: `masks N bytes B evicted E refused R within caps` (or `over caps`). This is the mask
  store of the GUI as last read (`IdeilGui.MaskStore.last`). It has its masks and their bytes, and
  the masks that it evicted and refused after the start. `within caps` tells that it holds at most
  `MaskStore.entries` masks and `MaskStore.capBytes` bytes.
* `find`, `search`: the find bar (query, count, the case, word and regex toggles, or `closed`), and
  the Search view (query, hits, ` running`, the toggles).
* `library`: the items of the Library page as `<id> <state> [<buttons>]`, joined by `; `. The state
  is `in <commit>`, `busy <op> <phase> <pct>`, `out`, or the kind. The value is `none` before the
  catalog is read.
* `site`, `picksel`: the URL of the in-process blueprint server (`none`), and the selected row of
  the open quick pick (`none`). Thus a script waits for the condition, and not for a fixed time.
* `page <id> <query>`: the answer of the page (`IdeilGui.WebTest.query`). IDEiL asks again every
  150 ms when an `expect` waits.
* `filecount <path> <text…>`: how many lines of the file contain the text (`0` when the file is
  missing). A path that starts with `$NAME` takes that variable from the environment, with the
  rest added: `$IDEIL_TRUST.restricted`.
* `log <text>`: `true` after a web event line that contains `text` was seen.
* `logcount <text>`: how many of the web event lines seen (the last 400) contain `text`.
* `webholes <id>`: how many holes the mask of web view `id` last got (`0`: none). A scripted shot
  shows the window through each.

Script targets also read here. `mouse <kind> @text:<s>` is the first cell that shows `s`.
`@chrome:<s>` is the first chrome label that contains it. `_` stands for a space
(`Loop.textTargets`).

## References

* `docs/design/testing.md`: the scripted-GUI assertion harness.
-/

namespace IdeilGui.Probe

open Ideil.Core Ideil.Term Ideil.UI

/-- The state of the last presented frame. -/
initialize lastState : IO.Ref (Option State) ← IO.mkRef none
/-- The composed screen of the last presented frame. -/
initialize lastScreen : IO.Ref (Option Screen) ← IO.mkRef none
/-- Page answers by query tag: (the answer, and the ms when the query was last sent, or 0 if never).
-/
initialize pageAnswers : IO.Ref (Array (String × String × Nat)) ← IO.mkRef #[]
/-- The current `expect` or `web` step (`bump`), part of the tag of each query. An answer counts
only for the step that asked, because a page can change after the answer of an earlier step. -/
initialize epoch : IO.Ref Nat ← IO.mkRef 0

/-- A new `expect` step or a page action begins. -/
def bump : IO Unit := epoch.modify (· + 1)
/-- The web event lines seen (`webViewPoll`), for `log`. It keeps the last 400. -/
initialize webLines : IO.Ref (Array String) ← IO.mkRef #[]
/-- The web views shown in the main window (id, then x y w h in points), for the scripted shots'
composite. -/
initialize webShown : IO.Ref (Array (Nat × Nat × Nat × Nat × Nat)) ← IO.mkRef #[]
/-- The holes that the mask of each docked web view last got (id, then x y w h in points,
flattened). They are for the composite of the scripted shots (the window shows through them, as on
screen), and for the `webholes <id>` probe. -/
initialize webHoles : IO.Ref (Array (Nat × Array Nat)) ← IO.mkRef #[]

/-- The appearance of the window last set (`some true` for light, `Loop.present`). The title bar and
the web tabs show it. -/
initialize lastAppearance : IO.Ref (Option Bool) ← IO.mkRef none

/-- Presented frames are kept here (`record`). This is true in the test build only, whose scripts
read them (`Ideil.Rt.TestHooks.isTestBuild`). The product has no reader, and a kept frame costs the
frames after it. These are the two costs:

* a store of the state in a global reference marks what is new in it as shared between threads.
  After an edit of a 500,001-line file, IDEiL walks its new line array.
* the state that it holds stops the next edit from an in-place update of the line array. Each line
  pointer is copied. -/
def wanted : IO Bool := Ideil.Rt.TestHooks.isTestBuild

/-- A frame was presented (`Loop.present`, when `wanted`). -/
def record (st : State) (scr : Screen) : IO Unit := do
  lastState.set (some st)
  lastScreen.set (some scr)

/-- `evalr` lines are answers (`c/ideil_gui_webtest.m`), and they are kept. The rest of the web
lines are also kept. -/
def noteWebLine (l : String) : IO Unit := do
  webLines.modify fun a => (if a.size ≥ 400 then a.extract 1 a.size else a).push l
  match l.splitOn "\t" with
  | "evalr" :: _ :: tag :: rest =>
    let ans := "\t".intercalate rest
    pageAnswers.modify fun a => match a.findIdx? (·.1 == tag) with
      | some i => a.modify i fun (t, _, ms) => (t, ans, ms)
      | none => a.push (tag, ans, 0)
  | _ => pure ()

/-- The cell text of the frame, with rows joined by newlines. The continuation cells of wide
characters are not included. -/
def screenText (scr : Screen) : String :=
  let rows := scr.cells.map fun r =>
    String.ofList (r.toList.filterMap fun c => if c.cont then none else some c.ch)
  "\n".intercalate rows.toList

/-- The texts of the frame's pixel chrome, joined by ` | `. -/
def chromeText (scr : Screen) : String :=
  " | ".intercalate (scr.chrome.toList.filterMap fun
    | .text _ _ t .. | .shift _ _ (.text _ _ t ..) => some t
    | _ => none)

private def b2s (b : Bool) : String := if b then "true" else "false"

/-- Tab names (`*` appended when dirty), joined by ` | `. -/
def tabList (ds : Array EditorDoc) : String :=
  " | ".intercalate (ds.toList.map fun d => d.tabName ++ (if d.doc.dirty then "*" else ""))

/-- The `quit-discard` probe: how many Tab presses move the selection of the open quit question
(`State.quitDialogOpen`) to its button that quits without a save (`DialogAction.discard`: Discard,
or Quit), as a number; `none` when no quit question is open. The script's confirmation of a quit
answers with those Tabs and Enter, the dialog's own keys (`Script.wrap`). -/
def quitDiscardText (s : State) : String :=
  match s.dialog? with
  | some d =>
    if s.mode != .confirmQuit then "none" else
    match d.buttons.findIdx? (·.2 == .discard) with
    | some i => toString ((i + d.buttons.size - d.sel % max 1 d.buttons.size) % d.buttons.size)
    | none => "none"
  | none => "none"

/-- The `dialogrows` probe: the body lines of the open dialog that its box shows, as the GUI lays
them out (`PxDialog.geo?`: a wrapped line is several lines, the cells of a table row are joined
by a blank), joined by ` | `; `none` without a dialog or pixel geometry. -/
def dialogRowsText (s : State) : String :=
  match PxDialog.geo? s with
  | some G => " | ".intercalate ((G.lines.extract G.top (G.top + G.shown)).toList.map fun v =>
      " ".intercalate (v.toList.map (·.2)))
  | none => "none"

/-- The open overlay as the `overlay` probe answers it. -/
def overlayText (s : State) : String :=
  match s.overlay with
  | none => "none"
  | some (.prompt d) => s!"dialog {d.title} [{", ".intercalate (d.buttons.toList.map (·.1))}]"
  | some (.quickPick q) =>
      s!"pick {reprStr q.mode} {q.query}{(q.titleOverride?.map (" | " ++ ·)).getD ""}"
  | some (.contextMenu m) => s!"menu {", ".intercalate (m.items.toList.map (·.title))}"

/-- The Library page's items for the `library` probe (see the module doc). -/
def libraryText (v : LibraryView) : String :=
  if !v.loaded then "none" else
  "; ".intercalate (v.scan.items.map fun it =>
    let st := match it.kind, v.busy?, v.installed? it.id with
      | .get, some b, _ =>
        let op := (reprStr b.op).replace "Ideil.UI.LibraryOp." ""
        if b.id == it.id then s!"busy {op} {b.phase} {b.pct}" else
        match v.installed? it.id with | some i => s!"in {i.commit.take 7}" | none => "out"
      | .get, none, some i => s!"in {i.commit.take 7}"
      | .get, none, none => "out"
      | k, _, _ => (reprStr k).replace "Ideil.UI.LibraryKind." ""
    let bs := (Library.actions v it).map (·.label it.kind)
    s!"{it.id} {st} [{", ".intercalate bs.toList}]").toList

/-- The value of probe `key` (see the module doc) on a frame. Page queries are those of `pageValue`.
-/
def value (s : State) (scr : Screen) (key : String) : String :=
  let cur := s.cur.buf.cursor
  match key.splitOn " " with
  | ["tab"] => s.cur.tabName
  | ["title"] => s!"{s.cur.tabName}{if s.doc.dirty then " •" else ""} — IDEiL"
  | ["file"] => s.doc.path.toString
  | ["kind"] => match s.cur.kind with
    | .text => "text" | .diff _ => "diff" | .themeEditor => "themeEditor" | .welcome => "welcome"
    | .image _ => "image" | .markdown _ => "markdown" | .web w => s!"web {w.id}"
    | .library => "library" | .cad _ => "cad"
  | ["cursor"] => s!"{cur.line + 1}:{cur.col + 1}"
  | ["line"] => s.cur.buf.lines.getD cur.line ""
  | ["lines"] => toString s.cur.buf.lines.size
  | ["scroll"] => toString (s.scrollLine + 1)
  | ["dirty"] => b2s s.doc.dirty
  | ["marks"] =>
    let ms := (List.range (min s.cur.buf.lineCount 200)).filterMap fun l =>
      (Chrome.declMark s l).map fun (g, _) => s!"{l + 1}:{g}"
    if ms.isEmpty then "none" else " ".intercalate ms
  | ["readonly"] => b2s s.readOnly
  | ["diags"] => toString s.diagnostics.size
  -- the engine's progress: the line it elaborates (1-based) while busy, `idle` otherwise
  | ["progress"] => match s.cur.progressLine with | some n => s!"line {n + 1}" | none => "idle"
  | ["tabs"] => tabList s.docs
  | ["tabs2"] => (s.other?.map (tabList ·.docs)).getD "(no split)"
  | ["group"] => toString s.activeGroup
  | ["docs"] => toString s.docs.size
  | ["focus"] => (reprStr s.focus).replace "Ideil.UI.Focus." ""
  | ["mode"] => (reprStr s.mode).replace "Ideil.UI.Mode." ""
  | ["overlay"] => overlayText s
  | ["quit-discard"] => quitDiscardText s
  | ["dialogrows"] => dialogRowsText s
  | ["message"] => s.message
  | ["engine"] => s.engineLabel
  | ["workers"] => EngineWorkers.message s
  | ["clipboard"] => s.clipboard
  -- the References tab's rows: `<file>:<line>:<col>` (1-based), `!` after a stale file's
  | ["refs"] => "; ".intercalate (s.panel.refs.toList.map fun e =>
      s!"{e.path}:{e.pos.line + 1}:{e.pos.col + 1}{if e.stale then "!" else ""}")
  | ["refcount"] => toString s.panel.refs.size
  | ["panel"] =>
    if !s.build.visible then "hidden" else
    s!"{(reprStr s.panel.tab).replace "Ideil.UI.PanelTab." ""} {(layout s).panel.h}"
  | ["sidebar"] => b2s s.prefs.sidebar
  | ["image"] => if s.cur.kind.isImage then Image.scaleText s.cur.img.scalePct else "none"
  | ["cadsha"] =>
    let sc := (s.allDocs.find? (·.kind.isCad)).bind fun d =>
      d.cad.shownScene?.filter fun a =>
        !d.cad.outOfDate && a.version == d.cad.version && a.scene.coming == 0
    (sc.map (·.scene.sceneHash)).getD ""
  -- a CAD view: its version, its solids, the picture and the edges shown, out of date or not
  | ["cad"] =>
    let ds := s.allDocs.filter (·.kind.isCad)
    match ds[0]? with
    | none => "none"
    | some d =>
      let p := d.cad
      s!"v{p.version} solids={p.solids.size} picture={b2s p.shownPicture?.isSome} \
        edges={p.overlay.lines.size} stale={b2s p.outOfDate} \
        restricted={b2s p.restricted.isSome} failed={p.failed.size} \
        pixels={(p.shownPicture?.map (·.size)).getD 0} \
        refined={b2s (p.shownPicture?.any (·.size > Cad.previewSize))} \
        bodies={(p.shownScene?.map (·.scene.bodies.size)).getD 0} \
        coming={(p.shownScene?.map (·.scene.coming)).getD 0} ms={s.nowMs}"
  -- the document of the first CAD view, in whichever tab it is
  | ["cadsource"] =>
    let d? : Option EditorDoc := do
      let v ← s.allDocs.find? (·.kind.isCad)
      s.allDocs.find? fun d => d.kind == .text && d.doc.path == v.cad.src
    match d? with
    | none => "none"
    | some d =>
      let text := "\n".intercalate d.buf.lines.toList
      s!"dirty={b2s d.doc.dirty} undo={d.undo.past.length} lines={d.buf.lines.size} \
        cylinder={b2s ((text.splitOn "cylinder").length > 1)} diags={(s.shownDiags d).size}"
  -- the messages of the tab shown in the other editor group, as IDEiL shows them
  | ["beside"] =>
    match s.otherCur? with
    | none => "(no split)"
    | some d => " / ".intercalate ((s.shownDiags d).map (·.message)).toList
  -- Project the box of the drawn mesh even when a form or the text column has focus.
  | ["cadframed"] =>
    match s.allDocs.find? (·.kind.isCad) with
    | none => "none"
    | some d =>
      let p := s.cadDrawn d.cad
      match p.meshScene? with
      | none => "none"
      | some r =>
        let kind := if (s.trialShown? d.cad).isSome then "preview" else "part"
        let fits := p.camera.half.isFinite && p.camera.half > 0 &&
          (Cad.Camera.corners r.scene.box).all fun v =>
            let (x, y) := p.camera.project v
            x.abs ≤ 1 && y.abs ≤ 1
        kind ++ (if fits then " fits" else " cropped")
  | ["camera"] =>
    if s.activeCadView?.isNone then "none" else
    let c := s.cur.cad.camera
    s!"target={c.target.x},{c.target.y},{c.target.z} dir={c.dir.x},{c.dir.y},{c.dir.z} \
      up={c.up.x},{c.up.y},{c.up.z} half={c.half}"
  | ["cadtext"] =>
    match (s.allDocs.filter (·.kind.isCad))[0]? with
    | none => "none"
    | some d => " / ".intercalate (([RunCad.stoppedText d.cad, RunCad.missingText d.cad,
        RunCad.statusText d.cad].filter (!·.isEmpty)) ++ (RunCad.workerText? d.cad).toList)
  | ["cadtrial"] =>
    match s.trial?, s.form? with
    | some t, some f =>
      let shown := (t.shown?.map fun r => s!"{r.marks.size} at {r.scene.divisions}").getD "none"
      let why := (t.why?.map (" / " ++ ·)).getD ""
      let seen := (f.spec.fields.filter (!·.seen.isEmpty)).toList.map (" / " ++ ·.seen)
      let seen := String.join seen
      s!"{f.status.say} / shown={shown} / {t.stepsText}{why}{seen}"
    | _, _ => "none"
  | ["imagesource"] => match s.cur.kind with  -- the image tab's lines (`State.imageLines`)
    | .image info =>
      let ls := s.imageLines (layout s)
      if info.source.isNone || ls.size == 0 then "none"
      else " / ".intercalate (ls.standing ++ ls.source).toList
    | _ => "none"
  -- the CAD layout: the widths of its columns in points, and the entries of its ribbon
  | ["cadlayout"] =>
    if !s.cadLayout.on then "off" else
    let l := layout s
    let (shown, rest) := PxRibbon.row s l
    s!"on text={s.cadLayout.widthPt} leantext={b2s s.cadLayout.leanText} \
      ribbon={(l.px.map (·.ribbon.w)).getD 0} \
      infoview={b2s (!l.infoview.isEmpty)} shown={shown.size} more={rest.size}"
  | ["cadrows"] =>  -- the rows of the text column on screen, the selected one marked
    let t := if s.cur.kind == .text then s else s.swapped
    " / ".intercalate ((t.rowsShown t.editorRows).map fun v =>
      let marks := (if v.ticked then " ✓✓" else "") ++ (if v.row.isOpen then " (open)" else "") ++
        (if v.lit then " (lit)" else "")
      let said := v.header.said.foldl (fun t w => s!"{t} | {w}") ""
      s!"{if v.selected then "*" else ""}{v.header.name}{marks}: {v.header.detail} | \
        {v.header.state}{said}").toList
  | ["cadsaid"] =>  -- the sentences in the rows of the text column on screen
    let t := if s.cur.kind == .text then s else s.swapped
    " / ".intercalate ((t.rowsShown t.editorRows).filterMap fun v =>
      let said := v.header.said ++ if v.header.tone == .bad then v.header.notes else #[]
      if said.isEmpty then none else
      some s!"{v.header.name}: {" ".intercalate said.toList}").toList
  | ["cadparts"] =>  -- what the view knows of the features, and the requests that failed
    match s.allDocs.find? (·.kind.isCad) with
    | none => "none"
    | some d =>
      let p := d.cad
      let states := p.parts.states.map fun k => s!"{k.decl}={k.built.word}"
      let failed := p.failed.map fun (_, why) => why
      s!"v{p.version} features={(p.parts.of? p.version).map (·.features.size)} {states} \
        failed: {failed} next: {repr p.next?} asked: {p.asking}"
  | ["cadlit"] =>  -- the feature whose faces are selected in the picture
    match s.allDocs.find? (·.kind.isCad) with
    | none => "none"
    | some d =>
      let src := d.kind.cadSrc?.getD ""
      let f? := do (← s.cadFeaturesNow? src).features[← s.cadFeatureOfSelection? src]?
      s!"{(f?.map (·.name)).getD "none"} faces={d.cad.sel.picked.size}"
  | ["infoview"] => b2s s.prefs.infoview
  | ["prefs"] => reprStr s.prefs
  | ["pinned"] => b2s s.infoState.pinned.isSome
  | ["paused"] => b2s s.infoState.paused
  | ["goals"] => " / ".intercalate s.cur.goalsText.toList
  | ["scratch"] => Scratch.shown s.scratch.input
  | ["restored"] => s.cur.restored.getD "none"
  | ["scratchrows"] => " / ".intercalate (s.scratch.rows.toList.map fun r =>
      s!"{(reprStr r.kind).replace "Ideil.UI.ScratchKind." ""}: {Scratch.shown r.text}")
  | ["webtabs"] => "; ".intercalate (s.webTabs.toList.map fun w =>
      s!"{w.id} \
        {w.url}{if w.detached then " detached" else ""}{if w.failed then " failed" else ""}")
  | ["freshness"] =>
    let f := match s.blueprint.freshness with
      | .unknown => "unknown" | .fresh => "fresh" | .building => "building"
      | .stale cs => s!"stale [{", ".intercalate cs.toList}]"
    s!"{f}{if s.blueprint.freshLabel.isEmpty then "" else s!" ({s.blueprint.freshLabel})"}\
      {if s.blueprint.building then " building" else ""}"
  | ["screen"] => screenText scr ++ "\n" ++ chromeText scr
  | ["chrome"] => chromeText scr
  | ["targets"] =>
      " ".intercalate ((PxTargets.lines s).toList.filter (!·.startsWith "#") |>.map fun l =>
      (l.splitOn " ").headD "")
  | ["targetrects"] => "; ".intercalate ((PxTargets.lines s).toList.filter (!·.startsWith "#"))
  | ["hover"] => match s.hoverPt with
    | some (x, y) => s!"{x} {y}"
    | none => "none"
  | ["hovertext"] => match s.hover? with  -- the hover box's signature and doc
    | some h => s!"{h.sig}\n{h.doc}"
    | none => "none"
  | ["site"] => s.site.url?.getD "none"  -- wait for the server, not a fixed time
  | ["library"] => libraryText s.library  -- the Library's items, their states and buttons
  | ["picksel"] => match s.overlay with  -- the quick pick's selected row
    | some (.quickPick q) => (q.selected?.map (·.label)).getD "none"
    | _ => "none"
  | ["math"] =>  -- the formulas laid out and rejected, and the ones drawn this frame
    let (r, f) := s.mathCounts
    s!"ready {r} failed {f} drawn {scr.formulas.size}"
  | ["composition"] =>
    let c := s.composition
    s!"{c.text}|{c.start}|{c.len}" ++ if c.replaces == 0 then "" else s!"|{c.replaces}"
  | ["imerect"] => match Composition.rect? s (layout s) scr with
    | some (x, y, w, h) => s!"{x} {y} {w} {h}"
    | none => "none"
  | ["cursorpt"] => match scr.cursorPt with
    | some (x, y) => s!"{x} {y}"
    | none => "none"
  -- the find bar (query, count, toggles) and the Search tab (query, hits, toggles)
  | ["find"] => match s.find? with
    | some f =>
        s!"{f.query} {f.countText} case={(f.matchCase.map b2s).getD "smart"} \
          word={b2s f.wholeWord} regex={b2s f.regex}"
    | none => "closed"
  | ["search"] =>
    let st := s.panel.search
    s!"{st.query} {st.hits.size}{if st.running.isSome then " running" else ""} \
      case={(st.matchCase.map b2s).getD "smart"} word={b2s st.wholeWord} regex={b2s st.regex}"
  | ["window"] => match s.pxGeom with  -- the window the frame was laid out for (points)
    | some g => s!"{g.winW} {g.winH}"
    | none => s!"cells {s.cols} {s.rows}"
  | ["cell"] => match s.pxGeom with  -- the editor font's cell, hundredths of a point
    | some g => s!"{g.cellW} {g.cellH}"
    | none => "none"
  -- the theme designer's selection: `chrome.status bg`, `token.keyword`, `seed keyword`
  | ["theme"] => s.themeSpec.name
  | ["follow"] =>
    let sys := match s.sysLight? with
      | some l => if l then "light" else "dark"
      | none => "unread"
    s!"{if s.themeFollow.on then "on" else "off"} {sys}"
  | ["themepair"] =>
    if s.cur.kind != .themeEditor || !s.cur.themeEd.pairView then "off" else
    let shown := ThemeEditor.modeName s.themeEdMode
    match s.cur.themeEd.other?, s.cur.themeEd.otherFor? with
    | some o, some (_, sp, _) => s!"{shown} {ThemeEditor.modeName o.mode} {sp.name}"
    | _, _ => s!"{shown} pending"
  | ["themeslot"] =>
    if s.cur.kind != .themeEditor then "none" else
    match s.cur.themeEd.sel with
    | .slot k ch => ThemeEditor.chName k ch
    | .seed sd => s!"seed {sd.key}"
  | ["titleinset"] => (s.pxGeom.map fun g => toString g.titleInset).getD "none"
  | ["tabbutton", n] =>
    match PxTargets.find? s ("tab.close:" ++ n) with
    | none => "none"
    | some r =>
      let icon := scr.chrome.findSome? fun
        | .icon c x y 16 _ _ => if x == r.x + 2 && y == r.y + 2 then some c else none
        | _ => none
      if icon == some PxTabs.cpDirty then "dirty"
      else if icon == some PxIcons.cpClose then "close" else "none"
  | ["target", n] => match PxTargets.find? s n with
    | some r => s!"{r.x} {r.y} {r.w} {r.h}"
    | none => "none"
  | _ => s!"(unknown probe '{key}')"

/-- `@text:<s>` script targets (`Loop.textTargets`): the first cell `(col, row)` where `s` starts
(`_` stands for a space), rows top to bottom. `<s>#<n>` is the n-th occurrence. `ok` filters the
cells (`text:<s>@<target>`). -/
def findText? (scr : Screen) (t : String) (ok : Nat × Nat → Bool := fun _ => true) :
    Option (Nat × Nat) := Id.run do
  -- `<s>#<n>`: the n-th occurrence (1-based), in reading order
  let (t, nth) := match t.splitOn "#" with
    | [a, n] => match n.toNat? with | some k => (a, max k 1) | none => (t, 1)
    | _ => (t, 1)
  let want := (t.replace "_" " ").toList
  if want.isEmpty then return none
  let mut seen := 0
  for r in [0:scr.cells.size] do
    let cs := (scr.cells[r]!.toList.zipIdx).filter (!·.1.cont)
    let chars := cs.map (·.1.ch)
    for i in [0:cs.length] do
      if (chars.drop i).take want.length == want && ok ((cs[i]!).2, r) then
        seen := seen + 1
        if seen == nth then return some ((cs[i]!).2, r)
  return none

/-- `@chrome:<s>` targets: the first pixel chrome text op that contains `s` (`_` = space). The
result is a point inside it (the left part of its line box). -/
def findChrome? (scr : Screen) (t : String) : Option (Nat × Nat) :=
  let want := t.replace "_" " "
  scr.chrome.findSome? fun
    | .text x y txt size .. => if txt.contains want then some (x + 3, y + size / 2 + 1) else none
    | _ => none

/-- `page <id> <query…>`: the last answer to that query (`(pending)` before the first). It asks the
page again (`ask id tag js`) when the last question is older than 150 ms. -/
def pageValue (id : Nat) (words : List String) (ask : Nat → String → String → IO Unit) :
    IO String := do
  let some js := WebTest.query words | return s!"(unknown page query '{" ".intercalate words}')"
  let tag := s!"q{id}.{← epoch.get}:{" ".intercalate words}"
  let now ← IO.monoMsNow
  let a ← pageAnswers.get
  let (ans, sent) := match a.find? (·.1 == tag) with
    | some (_, ans, ms) => (ans, ms)
    | none => ("(pending)", 0)
  if sent == 0 || now ≥ sent + 150 then
    pageAnswers.modify fun a => match a.findIdx? (·.1 == tag) with
      | some i => a.modify i fun (t, x, _) => (t, x, now)
      | none => a.push (tag, ans, now)
    ask id tag js
  return ans

/-- A probe on the last presented frame (`(no frame)` before the first). -/
def probe (ask : Nat → String → String → IO Unit) (key : String) : IO String := do
  match key.splitOn " " with
  | "page" :: id :: words => pageValue (id.toNat?.getD 0) words ask
  | "filecount" :: path :: words =>
    -- lines of `path` (`$NAME` from the environment) that contain the text; 0 when it is missing
    let path ← if path.startsWith "$" then do
        let cs := (path.drop 1).toString.toList
        let name := cs.takeWhile fun c => c.isAlphanum || c == '_'
        let rest := String.ofList (cs.drop name.length)
        pure (((← IO.getEnv (String.ofList name)).getD "") ++ rest)
      else pure path
    let t := " ".intercalate words
    let text ← try IO.FS.readFile path catch _ => pure ""
    return toString ((text.splitOn "\n").filter (·.contains t)).length
  | ["webholes", id] =>
    -- the holes web view `id`'s mask was last given (what a scripted shot punches through it)
    let hs := (((← webHoles.get).find? (·.1 == id.toNat?.getD 0)).map (·.2)).getD #[]
    return toString (hs.size / 4)
  | "log" :: words =>
    let t := " ".intercalate words
    return b2s ((← webLines.get).any (·.contains t))
  | "logcount" :: words =>
    -- how many of the web event lines seen contain the text
    let t := " ".intercalate words
    return toString ((← webLines.get).filter (·.contains t)).size
  | ["store"] =>
    -- the op store after the last frame that sent the chrome, and the formulas the frame left out
    let (n, b, d) ← IdeilGui.storeLast.get
    let cut := ((← lastScreen.get).map (·.formulasCut)).getD 0
    return s!"ops {n} pool {b} dropped {d} cut {cut}"
  | ["masks"] =>
    -- the mask store as last read: its masks, bytes, evictions and refusals, and whether it
    -- stays within its caps
    let (n, b, e, r) ← MaskStore.last.get
    let ok := n ≤ MaskStore.entries && b ≤ MaskStore.capBytes
    return s!"masks {n} bytes {b} evicted {e} refused {r} {if ok then "within" else "over"} caps"
  | ["fileicons"] =>
    let keys := ((← lastScreen.get).map fun scr => scr.chrome.toList.filterMap fun op =>
      match (ChromeOp.unshift op).2.2 with
      | .bitmap k .. => if k.startsWith "fi." then some k else none
      | _ => none).getD []
    return s!"stored {(← FileIconStore.stored.get).1.size} {" ".intercalate keys}"
  | ["appearance"] =>
    return match ← lastAppearance.get with
      | some l => if l then "light" else "dark"
      | none => "unset"
  | _ =>
    let (some st, some scr) := (← lastState.get, ← lastScreen.get) | return "(no frame)"
    return value st scr key

end IdeilGui.Probe
