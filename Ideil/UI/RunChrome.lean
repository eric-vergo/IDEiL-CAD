/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunMenu
import Ideil.UI.RunInfoview
import Ideil.UI.RunNav
import Ideil.UI.CodeActions
import Ideil.UI.Chrome
import Ideil.UI.View
import Ideil.UI.PxChrome
import Ideil.UI.Outline
import Ideil.UI.RunBlueprintFresh
import Ideil.UI.Panel

/-!
# VS Code chrome: presses and the symbols request

* `kick` (a hook in `State.update`): when the outline section or the breadcrumbs are shown, it asks
  for the symbols of the active document. It asks one time for each text version
  (`EditorDoc.editGen`). This is an automatic navigation request that waits for a free slot. It
  never goes over an unanswered request or a pending completion. The answer is cached in
  `EditorDoc.symbols` (`RunNav`).
* `mouse`: left presses on the breadcrumbs, the OUTLINE section of the sidebar and the status items.
  It is a hook in `State.updateCore`, before the panes' own handlers, and `run` is
  `Command.run`. Also the `⌖ ‖` and `[ Restart File ]` of the infoview, and the ` ⤢ ×` of the panel.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunChrome

/-- IDEiL sends an unanswered symbols request again after this many milliseconds. -/
def retryMs : Nat := 3000

/-! ### The syntactic outline -/

/-- Above this many lines (or `Outline.bigBytes` bytes, `Outline.isBig`), the syntactic outline is
calculated again at most every `synThrottleMs`, in a task (`synJob`). A scan of such a file takes
longer than a frame. -/
def synBigLines : Nat := Outline.bigLines
/-- The shortest time between two syntactic outlines of a big file (ms). -/
def synThrottleMs : Nat := 250
/-- IDEiL stops the wait for the outline task of a big file that does not answer in this many
milliseconds (its answer was lost). Then a new task can start. -/
def synJobLostMs : Nat := 5000

/-- Asks for the syntactic outline of text version `g` of the active tab in a task, as a new job
(`AppJob.leanOutline`, `State.nextJob`). `outlineAnswer` gets the answer. It does nothing when a
task already calculates one. -/
def synJob (s : State) (g : Nat) : State × Array Cmd :=
  if s.cur.symbolsSynJob.any fun (_, t) => s.nowMs < t + synJobLostMs then (s, #[]) else
  let (s, job) := s.nextJob
  (s.modifyDoc fun d => { d with symbolsSynJob := some (job, s.nowMs) },
   #[.io (.leanOutline s.doc.path g job s.buf.lines)])

/-- The syntactic Lean outline for the current text, when no answer of the engine is shown (the
symbols of the tab are empty or syntactic).

* It does not touch `symbolsGot` or `symbolsAsk`, so the engine request below still goes out. A
  non-empty answer replaces it (`RunNav`).
* A file over `synBigLines` lines or `Outline.bigBytes` bytes gets it from a task (`synJob`), at
  most every `synThrottleMs`. `Outline.isBig` is asked only when the outline is older than the text.
-/
def synKick (s : State) (g : Nat) : State × Array Cmd :=
  let d := s.cur
  if d.lang != .lean then (s, #[]) else
  let big (_ : Unit) : Bool := Outline.isBig d.buf.lines
  -- engine rows for an older text follow the current one at once (deleted or
  -- undone declarations go, moved ones re-anchor), until the next answer replaces them
  if !(d.symbols.isEmpty || d.symbolsSyn) then
    if d.symbolsGot.isNone || d.symbolsGot == some g || (d.symbolsSynAt.map (·.1)) == some g then
      (s, #[]) else
    let big := big ()
    if big && (d.symbolsSynAt.any fun (_, t) => s.nowMs < t + synThrottleMs) then (s, #[]) else
    if big then synJob s g else
    (s.modifyDoc fun d =>
      { d with symbols := Outline.reanchorLean d.symbols (Outline.symbols .lean d.buf.lines)
                 d.buf.lines,
               symbolsSynAt := some (g, s.nowMs) }, #[])
  else
  let due := match d.symbolsSynAt with
    | some (sg, t) => sg != g && (s.nowMs ≥ t + synThrottleMs || !big ())
    | none => true
  if !due then (s, #[]) else
  if big () then synJob s g else
  (s.modifyDoc fun d =>
    { d with symbols := Outline.symbols .lean d.buf.lines, symbolsSyn := true,
             symbolsSynAt := some (g, s.nowMs) }, #[])

/-- The syntactic outline `syms` of a big file, for text version `g`, arrived for job `job`
(`AppMsg.leanOutline`, asked for by the tab of `path`).

* It goes to the tab that asked for it with that job, whatever its path is now. It never goes to
  another tab of the same path, because a job number is never given two times.
* It is applied as `synKick` applies a scan. Engine rows for an older text are anchored again on it.
  Otherwise, it shows as the outline.
* It is dated at the time of the request, so the next request waits `synThrottleMs` from there.

An answer that nothing waits for is removed. -/
def outlineAnswer (s : State) (_path : System.FilePath) (g job : Nat) (syms : Array UISymbol) :
    State :=
  s.mapAllDocs fun d =>
    match d.symbolsSynJob with
    | some (j, t) =>
      if j != job then d else
      let d := { d with symbolsSynJob := none }
      if d.lang != .lean then d else
      if !(d.symbols.isEmpty || d.symbolsSyn) then
        if d.symbolsGot == some d.editGen then d else
        { d with symbols := Outline.reanchorLean d.symbols syms d.buf.lines,
                 symbolsSynAt := some (g, t) }
      else { d with symbols := syms, symbolsSyn := true, symbolsSynAt := some (g, t) }
    | none => d

/-- Asks for the symbols when they are shown and are older than the text. -/
def kick (s : State) : State × Array Cmd :=
  let c := s.prefs.chrome
  let l := layout s
  let shown := c.breadcrumbs && !l.breadcrumbs.isEmpty || c.outlineSection && !l.sidebar.isEmpty
  -- read-only tabs get the pure outlines too (no engine request below)
  if !shown || s.mode != .normal || !(s.cur.kind matches .text) then (s, #[]) else
  let g := s.cur.editGen
  if s.cur.symbolsGot == some g then (s, #[]) else
  -- a language without an engine gets its outline here, purely
  if !s.cur.lang.hasEngine then
    (s.modifyDoc fun d =>
      { d with symbols := Outline.symbols d.lang d.buf.lines, symbolsGot := some g }, #[])
  else
  -- Lean shows its syntactic outline at once; the engine's answer replaces it (also the
  -- external engine's, `textDocument/documentSymbol`)
  let (s, cmds) := synKick s g
  if s.readOnly then (s, cmds) else
  -- asked for this version less than `retryMs` ago: wait (the bridge drops a request made
  -- before it knows the document, and an engine still elaborating answers no symbols, which
  -- are not cached, so the request is repeated)
  if s.cur.symbolsAsk.any fun (_, ag, t) => ag == g && s.nowMs < t + retryMs then (s, cmds) else
  let mine (id : Nat) := s.cur.symbolsAsk.any (·.1 == id)
  let free := s.completionPending?.isNone && s.navReq?.all fun r =>
    r.id ≤ s.navAnswered || mine r.id
  if !free then (s, cmds) else
  let id := s.navNextId
  let s := s.navRequest .symbols (auto := true)
  (s.modifyDoc fun d => { d with symbolsAsk := some (id, g, s.nowMs) }, cmds)

/-- The first codepoint index of `pat` in `t`. -/
def findSub (t pat : String) : Option Nat := Id.run do
  let cs := t.toList.toArray
  let ps := pat.toList.toArray
  if ps.isEmpty then return none
  for i in [0:cs.size + 1 - min cs.size ps.size] do
    if (List.range ps.size).all fun j => cs[i + j]! == ps[j]! then return some i
  return none

/-- What a status item does. -/
inductive StatusHit
  /-- The cursor position (`Ln N, Col M`): Go to Line. -/
  | gotoLine
  /-- The problem counts: the Problems tab. -/
  | problems
  /-- The branch: the git menu. -/
  | gitRefresh
  /-- The language item (`{} Markdown`, or `| Markdown` of the plain bar): Change Language Mode. -/
  | lang
  /-- The end-of-line item (`LF`, `CRLF`): Change End of Line Sequence. -/
  | eol
  /-- The blueprint item (`▤ blueprint [:port]`, or `| blueprint` of the plain bar). On its
  freshness suffix, it opens the stale menu (`bpStatusClick?`). Otherwise, it runs Blueprint: Open.
  -/
  | blueprint
  /-- The engine label (both bars): Restart Engine. -/
  | engine
  /-- The check label: the check menu. -/
  | check
  /-- `N fixes`: Quick Fix…. -/
  | fixes
  /-- `F1 commands` (`f1Hint`): the command palette, as F1. -/
  | help
  /-- The file name: its menu. -/
  | file
  /-- The item of the sorry tracker (`? N sorries`, or `| ? N sorries` of the plain bar). -/
  | sorries
deriving Repr, BEq, Inhabited

/-- The last codepoint index of `pat` in `t`. -/
def findSubLast (t pat : String) : Option Nat := Id.run do
  let cs := t.toList.toArray
  let ps := pat.toList.toArray
  if ps.isEmpty || ps.size > cs.size then return none
  let mut found := none
  for i in [0:cs.size + 1 - ps.size] do
    if (List.range ps.size).all fun j => cs[i + j]! == ps[j]! then found := some i
  return found

/-- The cells (first column, width) of the language item in the shown status text, in both chrome
modes. `t` is the status text, when the caller has it. -/
def langItemCols (s : State) (t : String := statusText s) : Option (Nat × Nat) :=
  let name := s.cur.lang.name
  if s.prefs.chrome.statusItems then
    let item := "{} " ++ name
    (findSubLast t item).map fun i => (i, item.length)
  else
    let lp := statusLangPart s
    if lp.isEmpty then none else
    (findSubLast t lp).map fun i => (i + 3, name.length)

/-- The cells (first codepoint index, width) of the end-of-line item (`LF`, `CRLF`) in the shown
status text. Only the bar with `prefs.chrome.statusItems` shows it, right before the language item.
The value is `none` when the bar has no such item. -/
def eolItemCols (s : State) (t : String := statusText s) : Option (Nat × Nat) :=
  if !s.prefs.chrome.statusItems || s.cur.kind != .text then none else
  let eol := if s.doc.crlf then "CRLF" else "LF"
  (findSubLast t (eol ++ "  {} " ++ s.cur.lang.name)).map fun i => (i, eol.length)

/-- The cells (first codepoint index, width) of the blueprint item in the shown status text, in both
chrome modes. The value is `none` when the bar has no such item. -/
def blueprintItemCols (s : State) (t : String := statusText s) : Option (Nat × Nat) :=
  let item := if s.prefs.chrome.statusItems then
    Chrome.blueprintItem (Chrome.bpOf s) else " | " ++ Chrome.blueprintPlain (Chrome.bpOf s)
  if item.trimAscii.isEmpty then none else
  (findSubLast t item).map fun i => if s.prefs.chrome.statusItems then
    (i, item.length) else (i + 3, item.length - 3)

/-- The cells (first codepoint index, width) of the sorry item in the shown status text, in both
chrome modes. The value is `none` when the bar has no such item. -/
def sorryItemCols (s : State) (t : String := statusText s) : Option (Nat × Nat) :=
  let item := Chrome.sorryItem s.sorries
  if item.isEmpty then none else
  let pat := if s.prefs.chrome.statusItems then item else " | " ++ item
  (findSubLast t pat).map fun i => if s.prefs.chrome.statusItems then
    (i, item.length) else (i + 3, item.length)

/-- The ranges of the status items in the status text `t` (codepoint indices `[from, to)`), in the
order in which a column is compared with them:

* the language, end-of-line, blueprint and sorry items;
* the labels that both bars carry (`| engine ✓ |`, the check label, `N fixes`, `F1 commands`, the
  file name);
* with `prefs.chrome.statusItems`, the position, the problem counts and the branch.

The ranges do not depend on the column. Thus a caller that asks about many columns calculates them
one time (`PxTargets.statusHits`). -/
def statusRanges (s : State) (t : String) : Array (StatusHit × Nat × Nat) := Id.run do
  let mut out : Array (StatusHit × Nat × Nat) := #[]
  let item (h : StatusHit) : Option (Nat × Nat) → Array (StatusHit × Nat × Nat)
    | some (i, w) => #[(h, i, i + w)]
    | none => #[]
  -- the language, `▤ blueprint` / `| blueprint`, `? N sorries` items, both modes
  out := out ++ item .lang (langItemCols s t) ++ item .eol (eolItemCols s t) ++
    item .blueprint (blueprintItemCols s t) ++ item .sorries (sorryItemCols s t)
  let found (h : StatusHit) (pat : String) : Array (StatusHit × Nat × Nat) :=
    if pat.isEmpty then #[] else item h ((findSub t pat).map (·, pat.length))
  -- the engine / check / fixes / help / file items
  let eng := engineShown s
  let engShort := match eng.splitOn " (pid " with | a :: _ :: _ => a | _ => eng
  -- (without a check item the engine is the last one of the bar's text, with no `|` after it)
  let alone := if s.plainWords && (checkShown s).isEmpty then found .engine ("| " ++ eng) else #[]
  out := out ++ alone ++ found .engine ("| " ++ eng ++ " |") ++
    found .engine ("| " ++ engShort ++ " |") ++
    found .check (checkShown s) ++
      found .check (compactCheck (checkShown s)) ++
    found .fixes s.fixesStatus ++ found .help f1Hint
  -- the file name: the whole shown path (it may be shortened to `…/dir/File.lean`), from the
  -- double-space boundary before its last component to that component's end, before the `Ln` item
  if s.cur.kind == .text && !s.cur.untitled then
    let base := (System.FilePath.mk s.doc.displayName).fileName.getD s.doc.displayName
    let lnAt := (findSub t "Ln ").getD t.length
    if let some i := findSub t base then
      if i < lnAt then
        let cs := t.toList.toArray
        let mut start := i
        while start > 0 && !(start ≥ 2 && cs[start - 1]! == ' ' && cs[start - 2]! == ' ') do
          start := start - 1
        out := out.push (.file, start, i + base.length)
  if !s.prefs.chrome.statusItems then return out
  out := out ++ found .gotoLine s!"Ln {s.buf.cur.line + 1}, Col {s.buf.cur.col + 1}"
  let (e, w) := Chrome.problemCounts s
  out := out ++ found .problems s!"⊗ {e} ⚠ {w}"
  if !s.git.branch.isEmpty then out := out ++ found .gitRefresh s!"⑂ {s.git.branch}"
  return out

/-- The status item under cell column `col` of status text `t`, from its ranges `rs`
(`statusRanges s t`). -/
def statusHitIn (rs : Array (StatusHit × Nat × Nat)) (t : String) (col : Nat) : Option StatusHit :=
  -- the bar may hold a wide glyph (`▤`): the cell becomes a codepoint index
  let col := Ideil.Term.listColAtWidth t.toList col
  (rs.find? fun (_, a, b) => a ≤ col && col < b).map (·.1)

/-- The status item under column `col` (with `prefs.chrome.statusItems`, and the language and
blueprint items in both modes). `t` is the status text, when the caller has it. -/
def statusHit (s : State) (col : Nat) (t : String := statusText s) : Option StatusHit :=
  statusHitIn (statusRanges s t) t col

/-- The status item under a mouse event. With a point and the pixel status bar
(`PxChrome.statusCol?`), this is the item under the point. Otherwise, it is `statusHit` of its
column. -/
def statusHitM (s : State) (m : Mouse) : Option StatusHit :=
  match m.pt, s.pxGeom with
  | some (x, y), some _ =>
    if (layout s).px.any (·.status.contains x y) then
      (PxChrome.statusCol? s x y).bind (fun c => statusHit s c) else statusHit s m.col
  | _, _ => statusHit s m.col

/-- The button of the panel header under column `col`: `some true` for `⤢` (maximize), `some false`
for `×` (hide), and `none` elsewhere. -/
def panelButtonAt (s : State) (l : Layout) (col : Nat) : Option Bool :=
  if !s.prefs.chrome.panelButtons || l.panel.w < 8 then none else
  let x := l.panel.x + l.panel.w
  if col + 3 == x || col + 4 == x then some true
  else if col + 1 == x || col + 2 == x then some false
  else none

/-- `⤢`: the panel takes all but 5 rows, or back to its previous height. -/
def toggleMaxPanel (s : State) : State :=
  match s.panelRowsPrev with
  | some p =>
    { s with prefs := { s.prefs with panelRows := p }, panelRowsPrev := none }.clampScroll
  | none => { s with prefs := { s.prefs with panelRows := some (s.rows - min s.rows 5) },
                     panelRowsPrev := some s.prefs.panelRows }.clampScroll

/-- `‖`: pauses or resumes the goal requests. -/
def togglePause (s : State) : State :=
  let paused := !s.cur.info.paused
  let s := s.modifyDoc fun d => { d with info := { d.info with paused } }
  s.withMessage (if paused then "Infoview paused (‖ resumes)" else "Infoview resumed")

/-- A left press on a part of the chrome, or `none` if the press is not on one. When the message
line of the terminal shows a message, a press on it shows the whole message with the messages before
it. This is the command Notifications: Show Recent Messages. -/
def mouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome || m.kind != .press || m.button != .left ||
      m.mods.ctrl || m.mods.shift then none else
  let l := layout s
  let c := s.prefs.chrome
  match l.hit m.col m.row s.isGui with
  | some .breadcrumbs =>
    match Chrome.crumbAt s (m.col - l.breadcrumbs.x) with
    -- quick open with the scan (as Ctrl-P), filtered to that folder
    | some (.dir pfx) => some (s.openQuickOpen pfx)
    | some (.symbol _) =>
      -- the cached symbols at once, the current one selected
      let (s', c) := run .outline s
      match s'.overlay, Chrome.currentSymbol? s with
      | some (.quickPick q), some k =>
        if s.cur.symbols.isEmpty then some (s', c) else
        let q := { q with symbols := State.symbolItems s.cur.symbols }.refresh
        some ({ s' with overlay := some (.quickPick (q.moveSel k s.rows)) }, c)
      | _, _ => some (s', c)
    | _ => some (s, #[])
  | some .sidebar =>
    let rc := Chrome.outlineRect s l
    if !rc.contains m.col m.row then none else
    if m.row == rc.y then
      some ({ s with outlineOpen := !s.outlineOpen, focus := .sidebar }, #[]) else
    -- the drawn row (the row shown in part under the last whole one: `Mouse.nextRow`)
    let k := Chrome.outlineScroll s (rc.h - 1) + (m.row - rc.y - 1) + m.nextRow
    match s.cur.symbols[k]? with
    | some x => some (s.jumpTo x.selection.1)
    | none => some (s, #[])
  | some .status =>
    match statusHitM s m with  -- a point on the pixel status bar, else the cell
    | some .gotoLine => some (run .gotoLine s)
    | some .problems => some (run .problems s)
    -- the git menu
    | some .gitRefresh =>
      some (s.showMenu (ContextMenu.forStatusBranch s.isGui) m.col m.row .status, #[])
    | some .lang => some (run .changeLanguage s)
    | some .eol => some (run .changeEol s)
    -- the stale menu
    | some .blueprint =>
      some ((s.bpStatusClick? m.col m.row).map (·, #[]) |>.getD (run .blueprintOpen s))
    | some .engine => some (run .restartEngine s)
    | some .check =>
      some (s.showMenu (ContextMenu.forStatusCheck (checkShown s) s.isGui) m.col m.row .status, #[])
    | some .fixes => some (run .quickFix s)
    | some .help => some (run .palette s)
    | some .file =>
      some
        (s.showMenu
          (ContextMenu.forStatusFile s.active (s.absPath s.doc.path) s.isGui (!s.readOnly)) m.col
          m.row .status, #[])
    | some .sorries => some (run .sorryTracker s)
    | none => none
  -- the terminal's message line: its message whole (a long one is cut on the line)
  | some .message =>
    if s.isGui || s.message.isEmpty then none else some (run .showRecentMessages s)
  | some .infoview =>
    if !c.infoButtons then none else
    match RunInfoview.rowUnder s m.col m.row m.nextRow with
    | some 0 =>
      match Infoview.titleButtonAt s.infoState (m.col - l.infoview.x - 1) with
      | some Infoview.Toggle.pin => some (RunInfoview.pin s)
      | some .pause => some (togglePause s, #[])
      | _ => none
    | some i =>
      if (s.infoState.rowToggles s.infoWidth).getD i none == some .restart then
        some (run .restartEngine { s with focus := .infoview })
      else none
    | none => none
  | some .panelHeader =>
    match panelButtonAt s l m.col with
    | some true => some (toggleMaxPanel s, #[.redraw])
    | some false => some (s.hidePanel)
    | none => none
  -- the panel's button row (`[Cancel]` on a running build)
  | some .panel =>
    if m.row == l.panel.y + 1 then
      (Panel.buttonAt s.panel.tab s.build.data.running (m.col - l.panel.x)).map (run · s)
    else none
  | _ => none

/-- True if the GUI pointer is a hand, because it is over a panel button. -/
def panelRowButton (s : State) (col row : Nat) : Bool :=
  let l := layout s
  !l.panel.isEmpty && row == l.panel.y + 1 && col ≥ l.panel.x &&
    (Panel.buttonAt s.panel.tab s.build.data.running (col - l.panel.x)).isSome

/-- True if the GUI pointer is a hand over the `⌖ ‖` and `[ Restart File ]` of the infoview. -/
def infoClickable (s : State) (col row : Nat) : Bool :=
  s.prefs.chrome.infoButtons &&
  match RunInfoview.rowUnder s col row with
  | some 0 => (Infoview.titleButtonAt s.infoState (col - (layout s).infoview.x - 1)).isSome
  | some i => (s.infoState.rowToggles s.infoWidth).getD i none == some .restart
  | none => false

/-- Enter on the `[ Restart File ]` row of the infoview. -/
def infoKey (run : Command → State → State × Array Cmd) (s : State) (k : Key) :
    Option (State × Array Cmd) :=
  if s.focus != .infoview || k != .enter || !s.prefs.chrome.infoButtons then none else
  let st := s.infoState
  if (st.rowToggles s.infoWidth).getD st.sel none == some .restart then some (run .restartEngine s)
  else none

/-- The height of the OUTLINE section for a sash drag to `y`. `grab` is the points between the
pointer and the top of the section at the press. The height is the bottom of the card less the new
top of the section, clamped (`State.outlineClamp`). The split view of VS Code also follows the
pointer from where it was pressed. -/
def outlineSashTo (s : State) (grab y : Nat) : State :=
  match s.sideRowsPt? (layout s) with
  | some (top, bottom) =>
    let t := y - min y grab
    let pt := State.outlineClamp top bottom (bottom - min bottom t)
    { s with prefs := { s.prefs with outlinePt := pt } }.clampScroll
  | none => s

/-- The sash of the OUTLINE section (`PxSide.outlineSash?`). The value `none` means that the event
is not on the sash.

* A left press takes the sash. A double click gives the section back its automatic height. A double
  click on the sash of VS Code also resets the sizes of the panes.
* A drag moves the top of the section with the pointer.
* The release ends the drag. -/
def outlineSashMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  match m.kind, s.drag, m.pt with
  | .drag, some (.outlineSash g), some (_, y) => some (outlineSashTo s g y, #[])
  | .release, some (.outlineSash _), _ => some ({ s with drag := none }, #[])
  | .press, _, some (x, y) =>
    if m.button != .left || m.mods.ctrl || m.mods.shift then none else
    let l := layout s
    match l.px with
    | none => none
    | some p =>
      match PxSide.outlineSash? s l p (PxSide.headerFlags s l) with
      | none => none
      | some r =>
        if !r.contains x y then none
        else if m.clicks ≥ 2 then
          some ({ s with prefs := { s.prefs with outlinePt := 0 }, drag := none }.clampScroll,
            #[.redraw])
        else some ({ s with drag := some (.outlineSash (y - min y (r.y + 2))) }, #[])
  | _, _, _ => none

/-- The overflow menu of the panel header (`Command.panelTabsMore`, the `...` button). It lists the
tabs that do not fit (`PxPanel.moreItems`), and hangs from the cell of the button. When all tabs
fit, IDEiL shows a message. -/
def panelTabsMore (s : State) : State × Array Cmd :=
  let l := layout s
  match l.px with
  | none => s.say "Every panel tab is shown"
  | some p =>
    match PxPanel.more? s p l with
    | none => s.say "Every panel tab is shown"
    | some (b, hidden) =>
      let col := l.panel.x + (b.x - min b.x p.panel.x) * 100 / max p.geom.cellW 1
      (s.showMenu (PxPanel.moreItems s hidden) col l.panel.y .panelHeader, #[])

/-- The commands of the chrome (the overflow menu of the panel), or `none` for the other commands.
-/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .panelTabsMore => some (panelTabsMore s)
  | _ => none

end RunChrome

end Ideil.UI
