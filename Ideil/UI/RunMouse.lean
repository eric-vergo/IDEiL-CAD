/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunChrome
import Ideil.UI.RunSplit
import Ideil.UI.RunDiff
import Ideil.UI.RunFold
import Ideil.UI.RunDialog
import Ideil.UI.RunTreeOps
import Ideil.UI.Scrollbar
import Ideil.UI.Panel

/-!
# Mouse on scrollbars, gutter, tab strip, breadcrumbs, panel and outline

`State.barsMouse` is hooked in the mouse chain of `Update.updateCore`, before the handler of the
split editor:

* **Scrollbars** (`Ideil/UI/Scrollbar.lean`): a press on a thumb starts `Drag.scrollbar`, and a drag
  moves the pane (`Scrollbar.topFor`). A press in the track above or below the thumb jumps there and
  holds the thumb (`Scrollbar.jump`, the default of VS Code).
* **Gutter**: a left press on the marker cell. A diagnostic mark shows its message (and the Quick
  Fix list when the line has fixes). The lightbulb runs Quick Fix…. A git bar opens the hunk menu
  (`Show diff / Revert hunk / Diff with HEAD`). On a declaration mark, the press shows its status in
  the message line. For `✗ ? !`, it also opens the Problems tab on its row.
* **Tab strip**: the wheel scrolls it, a middle press closes the tab, and `‹` and `›` scroll it.
* **Breadcrumbs**: the file segment opens a menu with Reveal in Sidebar, Copy Path and the files
  next to it.
* **Panel**: the `[+]` and `[⟳]` of the header (`Panel.headerButtons`). A press on a Build row with
  an entry jumps to the entry.
* **Outline**: the wheel scrolls the OUTLINE section (`State.outlineScroll?`).

`State.hunkTreeMsg` (the `.app` chain) applies `Revert hunk` after the HEAD text arrived, and takes
the answers of the tree operations (`RunTreeOps.treeMsg`). `State.barsPointer?` is the GUI pointer
rule (`IdeilGui.Loop.shapeAt`). `State.scrollbarDecosView` gives the thumbs (`View.decorations`).
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-! ### Scrollbars -/

/-- The scrollbar drag in progress, if any. -/
def sbDrag? (s : State) : Option Layout.ScrollPane :=
  match s.drag with | some (.scrollbar p) => some p | _ => none

/-- Scrollbar presses and drags in points, with pixel chrome and an event that carries its point.
The value `none` means that this is not such an event.

* A press on the thumb of a slider grabs it at that point.
* A press in its track outside the thumb centers the thumb there and holds it (`PxScroll.press`).
* A drag keeps the grabbed point of the thumb under the pointer (`PxScroll.dragTo`), as the scroll
  bars of VS Code do. -/
def scrollbarMousePt (s : State) (m : Mouse) : Option (State × Array Cmd) := do
  let (_, y) ← m.pt
  let l := layout s
  let _ ← l.px
  let slider (p : Layout.ScrollPane) := (PxScroll.sliders s l).find? (·.pane == p)
  match m.kind, s.sbDrag?, s.sbGrabPt? with
  | .drag, some p, some grab =>
    match slider p with
    | some sl => return (PxScroll.dragTo s l sl (y - min y grab), #[])
    | none => return (s, #[])
  | .press, _, _ =>
    if m.button != .left then none
    -- the hit map put the press on the slider's track cell (nothing is drawn over it there)
    let (p, _, _) ← s.scrollbarAt m.col m.row
    let sl ← slider p
    let (s, grab) := PxScroll.press s sl y
    return ({ s with drag := some (.scrollbar p), sbGrab? := none, sbGrabPt? := some grab }, #[])
  | _, _, _ => none

/-- Scrollbar presses and drags, or `none` if the event is not on a scrollbar. In cells (the
terminal UI, a scripted cell event), the thumb moves by track rows (`Scrollbar.topFor`,
`Scrollbar.jump`). With pixel chrome and a point, it moves by points (`scrollbarMousePt`). -/
def scrollbarMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome || !s.scrollbarsOn then none else
  s.scrollbarMousePt m <|>
  match m.kind, s.sbDrag? with
  | .drag, some p =>
    match s.scrollTrack? p, s.scrollInfo p with
    | some r, some i =>
      let row := min (m.row - min m.row r.y) (r.h - 1)
      let off := row - min row (s.sbGrab?.getD 0)
      some (s.setScrollTop p (Scrollbar.topFor i.total i.visible r.h off), #[])
    | _, _ => some (s, #[])
  | .release, some _ => some ({ s with drag := none, sbGrab? := none, sbGrabPt? := none }, #[])
  | .press, _ =>
    if m.button != .left then none else
    match s.scrollbarAt m.col m.row with
    | some (p, _, .thumb grab) =>
      some ({ s with drag := some (.scrollbar p), sbGrab? := some grab, sbGrabPt? := none }, #[])
    | some (p, r, _) =>
      -- off the thumb: VS Code's default (no paging) centres the thumb on the press and holds it
      match s.scrollInfo p with
      | some i =>
        let (top, grab) := Scrollbar.jump i.total i.visible r.h (m.row - min m.row r.y)
        some ({ s.setScrollTop p top with
                  drag := some (.scrollbar p), sbGrab? := some grab, sbGrabPt? := none }, #[])
      | none => none
    | none => none
  | _, _ => none

/-! ### Gutter -/

/-- What the marker cell of the gutter shows for buffer `line` (with the precedence of
`View.drawEditorRow`). -/
inductive GutterMarker
  /-- The mark of a diagnostic (the first diagnostic on the line). -/
  | diag (d : Diag)
  /-- The Quick Fix lightbulb. -/
  | bulb
  /-- The elaboration progress bar, from the line that Lean still elaborates to the end of the file.
  A press on it does nothing. -/
  | progress
  /-- A git change bar (added, modified or deleted lines). A press opens the hunk menu. -/
  | git
deriving Repr, BEq, Inhabited

/-- The marker that the gutter shows on buffer `line`, or `none` for a blank marker cell. -/
def gutterMarker? (s : State) (line : Nat) : Option GutterMarker :=
  let diags := s.marksOnLine line
  let bulb := s.lightbulbLine? == some line
  let strong := diags.any (·.severity != .info)
  match diags[0]? with
  | some d => if strong || !bulb then some (.diag d) else some .bulb
  | none =>
    if bulb then some .bulb
    else if s.cur.progressLine.any (· ≤ line) then some .progress
    else if (s.cur.gitHunks.bind (Git.gutterMark · line s.buf.lineCount)).isSome then some .git
    else none

/-- The gutter cell under (col, row): `(line, onMarker, onDeclMark)`. The value is `none` outside
the gutter or below the text. -/
def gutterCell? (s : State) (col row : Nat) : Option (Nat × Bool × Bool) :=
  let l := layout s
  if l.gutter.isEmpty || !l.gutter.contains col row || s.cur.kind != .text then none else
  -- math preview: a display block's row is no line
  match (s.viewRows l.gutter.h).rowAt (row - l.gutter.y) with
  | some (line, .text) =>
    let numW := l.gutter.w - min l.gutter.w 2
    let free := numW - min numW (toString (line + 1)).length
    let onMarker := col == l.gutter.x + numW + 1
    let onDecl := col < l.gutter.x + free && (Chrome.declMark s line).isSome
    some (line, onMarker, onDecl)
  | _ => none

/-- True if a press at (col, row) in the gutter does something (there the GUI pointer is a hand). -/
def gutterClickable (s : State) (col row : Nat) : Bool :=
  match s.gutterCell? col row with
  | some (line, onMarker, onDecl) =>
    onDecl ||
      (onMarker &&
        match s.gutterMarker? line with | some .progress => false | some _ => true | none => false)
  | none => false

/-- The status of a declaration in words. It has these parts:

* its name. An entry of kind `other` is what the engine found at a command that is not a
  declaration, by its name alone. Without a name, the word is `declaration`.
* the words of the elaborator;
* the words of the second check, with the separator before them (`none` when the second check adds
  nothing). -/
def declStatusParts (d : UIDeclStatus) : String × String × Option (String × String) :=
  let st := match d.status with
    | .pending =>
      "elaborating" | .error => "error" | .sorry => "contains sorry" | .warning => "warning"
    | .accomplished => "no errors reported by Lean's elaborator" | .ok => "no errors reported"
  let k := match d.kernel with
    | .verified => some (", ", "accepted by a second checker")
    | .failed => some (", ", "rejected by the re-check")
    | .pending => some (", ", "second check pending")
    | .fileRejected => some (", ", "not accepted: the re-check rejected this file")
    | .notJudged =>
      let why := "; ".intercalate (d.unjudged.map UnjudgedKind.words).toList
      some ("; ", s!"not judged by con-leche: {why}, so only Lean's own kernel can have checked it")
    | .notRun => match d.status with
      | .accomplished | .ok => some ("; ", "not checked by a second checker")
      | _ => none
  let head := if d.kind != "other" then s!"{d.kind} {d.name}"
    else if d.name.isEmpty then "declaration" else d.name
  (head, st, k)

/-- The words of the status of a declaration for the message line (`declStatusParts`). These are its
name, the words of the elaborator, then the words of the second check. -/
def declStatusText (d : UIDeclStatus) : String :=
  let (head, st, k) := declStatusParts d
  s!"{head}: {st}{(k.map fun (sep, w) => sep ++ w).getD ""}"

/-- The short form of `declStatusText d` (`State.withMessageShort`), when the second check qualifies
or contradicts what the elaborator reported. It gives the declaration, then the words of the second
check, then the words of the elaborator. An example is "theorem t: not checked by a second checker;
no errors reported by Lean's elaborator". Thus a cut never shows the words of the elaborator alone.

The value is `none` when a second checker accepted the declaration, or when the second check adds
nothing. -/
def declStatusShort? (d : UIDeclStatus) : Option String := do
  if d.kernel == .verified then none
  let (head, st, k) := declStatusParts d
  let (_, w) ← k
  return s!"{head}: {w}; {st}"

/-- A press on a declaration mark shows its status (with `declStatusShort?` as its short form). For
`✗ ? !`, it also opens the Problems tab on its row. -/
def declMarkPress (s : State) (line : Nat) : State × Array Cmd :=
  match Chrome.declShown s line with
  | none => (s, #[])
  | some d =>
    let s := s.withMessageShort (declStatusText d) ((declStatusShort? d).getD "")
    if d.status == .error || d.status == .sorry || d.status == .warning || d.kernel == .failed then
      let s :=
        { s with build := { s.build with visible := true },
                 panel := { s.panel with tab := .problems } }
      let ps := s.problems
      let path := s.absPath s.doc.path
      match ps.findIdx?
        (fun p => s.absPath p.path == path && d.sel.line ≤ p.pos.line && p.pos.line ≤
          d.stop.line) with
      | some k => ({ s with panel := s.panelSelect k ps.size s.panelBody (part := false) }, #[])
      | none => (s, #[])
    else (s, #[])

/-- Left presses on the marks of the gutter. `none` means a plain gutter press (the cursor goes
there). -/
def gutterMouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome || m.kind != .press || m.button != .left ||
    m.mods.ctrl || m.mods.shift then none else
  match s.gutterCell? m.col m.row with
  | none => none
  | some (line, onMarker, onDecl) =>
    if onMarker then
      match s.gutterMarker? line with
      | some (.diag d) =>
        let msg := d.message.map fun c => if c == '\n' then ' ' else c
        let s :=
          { s.setCursorAt d.start with focus := .editor, message := s!"{d.severity.word}: {msg}" }
        -- the fixes of the line, when the engine has them for this text
        let s := if s.caretHidden then s.ensureVisible else s
        if s.hasCodeActions then some (s.openQuickFixPick, #[]) else some (s, #[])
      | some .bulb =>
        let s := { s.setCursorAt ⟨line, s.buf.cur.col⟩ with focus := .editor }
        some (run .quickFix s)
      | some .git =>
        some (s.showMenu (ContextMenu.forGitHunk line s.isGui) m.col m.row .gutter, #[])
      | some .progress | none => none
    else if onDecl then some (s.declMarkPress line)
    else none

/-! ### Tab strip -/

/-- The first tab that the strip shows. -/
def tabFirstShown (s : State) : Nat :=
  let (_, _, items) := s.tabBarItems (layout s).tabBar.w
  (items[0]?.map (·.1)).getD 0

/-- Scrolls the strip by `d` tabs. It is possible that the active tab leaves the view. -/
def tabStripScroll (s : State) (d : Int) : State :=
  let n := s.docs.size
  if n ≤ 1 then s else
  let f := Int.toNat (max 0 (min (Int.ofNat (n - 1)) (Int.ofNat s.tabFirstShown + d)))
  { s with tabFirst? := some (f, s.active) }

/-- The `‹` or `›` cells of the strip under column `col` (`some true` is `‹`). -/
def tabArrowAt (s : State) (col row : Nat) : Option Bool :=
  let r := (layout s).tabBar
  if r.isEmpty || row != r.y then none else
  let (left, more, _) := s.tabBarItems r.w
  if left && col == r.x then some true
  else if more && col + 1 == r.x + r.w then some false
  else none

/-- Moves tab `i` to position `j` in the focused group (`RunSplit.reorderTabRaw`). The release of
the drag does this. -/
def reorderTab (s : State) (i j : Nat) : State := s.reorderTabRaw i j

/-- The wheel, a middle press, and `‹` and `›` on the tab strip of the focused group. -/
def tabStripMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  let l := layout s
  if l.tabBar.isEmpty || !l.tabBar.contains m.col m.row then none else
  match m.kind with
  | .wheelUp | .wheelLeft | .wheelDown | .wheelRight =>
    -- the pixel strip by points (one-point rows), the cell strip a tab a notch
    let (d, s) := s.wheelRows .tabStrip m (s.wheelUnit (some 1) Wheel.notchU)
    some (if s.pxGeom.isSome then s.tabStripScrollPx d else s.tabStripScroll d, #[])
  | .press =>
    if m.button == .middle then
      match s.tabAt l.tabBar.x m.col with
      | some (i, _) => some (s.closeTab i)
      | none => some (s, #[])
    else if m.button == .left && !m.mods.ctrl && !m.mods.shift then
      match s.tabArrowAt m.col m.row with
      | some left => some (s.tabStripScroll (if left then -1 else 1), #[])
      | none => none
    else none
  | _ => none

/-! ### Breadcrumbs -/

/-- The files next to `p` in the listing of its directory in the tree (`none` if the directory is
not listed yet). -/
def siblingFiles? (s : State) (p : System.FilePath) : Option (Array System.FilePath) :=
  (p.parent.bind fun d => s.tree.node? (Path.normPath d)).bind fun n =>
    n.children.map fun cs => (cs.filter (!·.isDir)).map (·.path)

/-- A left press on the file segment of the breadcrumbs: the file menu. -/
def crumbMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome || m.kind != .press || m.button != .left ||
    m.mods.ctrl || m.mods.shift then none else
  let l := layout s
  if l.breadcrumbs.isEmpty || !l.breadcrumbs.contains m.col m.row then none else
  if Chrome.crumbAt s (m.col - l.breadcrumbs.x) != some .file then none else
  if s.cur.kind != .text || s.cur.untitled || s.doc.path.toString.isEmpty then none else
  let p := s.absPath s.doc.path
  match s.siblingFiles? p with
  | some sibs =>
    some (s.showMenu (ContextMenu.forCrumbFile p sibs s.isGui) m.col m.row .breadcrumbs, #[])
  | none =>
    -- not listed yet: the two file rows now, the listing for the next time
    let d := p.parent.getD p
    let (s, c) := s.showMenu (ContextMenu.forCrumbFile p #[] s.isGui) m.col m.row
      .breadcrumbs |>.withTree (s.tree.request (Path.normPath d))
    some (s, c)

/-! ### Panel -/

/-- The `[+]` or `[⟳]` of the header under column `col` (with the panel buttons of the chrome). -/
def panelHeaderButtonAt (s : State) (col row : Nat) : Option Command :=
  let l := layout s
  if !s.prefs.chrome.panelButtons || l.panel.isEmpty || row != l.panel.y || col < l.panel.x then
    none else
  Panel.headerButtonAt s.panel.tab s.build.data.running l.panel.w (col - l.panel.x)

/-- The header buttons, and a press on a Build row that has an entry. -/
def panelHeaderMouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome || m.kind != .press || m.button != .left then none else
  let l := layout s
  match s.panelHeaderButtonAt m.col m.row with
  | some c => some (run c s)
  | none =>
  if l.panel.isEmpty || !l.panel.contains m.col m.row || m.row == l.panel.y || s.panel.tab !=
    .build then none else
  let b := Panel.buttonRows .build s.build.data.running
  if m.row < l.panel.y + 1 + b then none else
  let body := s.panelBody
  let li := s.build.firstLine body + (m.row - l.panel.y - 1 - b)
  match s.build.data.entries.findIdx? (·.outLine == li) with
  | some i => let (s', c) := s.jumpToBuildEntry i; some ({ s' with focus := .editor }, c)
  | none => none

/-! ### Outline -/

/-- The wheel over the OUTLINE section scrolls it.

* With pixel chrome, it scrolls by points over its 22 point rows, as the Outline view of VS Code
  scrolls by pixels (`State.outlineSub`). It stays between the top and the first row of the last
  page, because the section is a whole number of rows high.
* In the terminal, it scrolls by rows. -/
def outlineMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  let l := layout s
  let rc := Chrome.outlineRect s l
  if rc.isEmpty || !rc.contains m.col m.row || !s.outlineOpen then none else
  match m.kind with
  | .wheelUp | .wheelDown =>
    let body := rc.h - 1
    let n := s.cur.symbols.size
    let mx := n - min n body
    let cur := Chrome.outlineScroll s body
    if s.pxGeom.isSome then
      let (d, s) := s.wheelRows .outline m Wheel.unitsPerPt
      let (k, sub) := RowScroll.move (fun _ => VsM.rowH) mx cur (Chrome.outlineSub s body) d
      some ({ s with outlineScroll? := some k, outlineSub := sub }, #[])
    else
    let (d, s) := s.wheelRows .outline m (s.wheelUnit (some VsM.rowH))
    some ({ s with outlineScroll? := some (wheelTo cur d mx) }, #[])
  | _ => none

/-! ### The hooks -/

/-- The mouse on the scrollbars, the gutter, the tab strip, the breadcrumbs, the panel header and
the outline (see the module doc). It is hooked in `Update.updateCore`, before the handler of the
split editor. `none` means that the event is not on one of them. -/
def barsMouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) :=
  s.scrollbarMouse m <|> s.tabStripMouse m <|> s.foldMouse m <|> s.gutterMouse run m <|>
    s.crumbMouse m <|> s.panelHeaderMouse run m <|> s.outlineMouse m

/-- The answers of the shell that this module handles: the HEAD text of a pending `Revert hunk`, and
the tree operations. -/
def hunkTreeMsg (s : State) (m : AppMsg) : Option (State × Array Cmd) :=
  match m, s.revertHunk? with
  | .gitShown p t?, some (q, line) =>
    if p != q then none else
    -- `hunkRevertApply` reads the line through `hunkAt`; hand it the hunk's line
    let s := { s with revertHunk? := none }
    match s.cur.gitHunks with
    | none => some (s.say "Revert hunk: no git information for this file")
    | some hs =>
      match t? with
      | none => some (s.say "Revert hunk: no HEAD version of this file")
      | some text =>
        let head := Document.decodeLayout text true
        let live := s.cur.layout
        -- Git counts only LF and CRLF. Check its line coordinates before applying a hunk.
        if !sameLines head.lines (Document.leanLines text) ||
            live.separators.values.contains .cr then
          some (s.say "Revert hunk: a lone carriage return changes Git line numbers")
        else
          let result : Option (Array String × Nat × EndChange) := do
            let i ← Git.hunkAt hs line s.buf.lineCount
            let h ← hs[i]?
            let (lines, cur) ← Git.revertHunk hs i head.lines s.buf.lines
            let start := if h.newCount == 0 then h.newStart else h.newStart - 1
            let stop := start + h.newCount
            let first := Git.oldStart hs i - 1
            let change ← if h.oldCount == 0 then live.eraseBlock start stop else
              let tags := head.separators.slice first (first + h.oldCount)
              let nl := if stop == live.lines.size then tags.size == h.oldCount
                else live.finalNewline
              let atEnd := min start live.separators.size
              let ins := if start > atEnd then
                (head.separators.slice (first - 1) first).append tags else tags
              some (EndChange.mk atEnd (min stop live.separators.size - atEnd) ins nl live.crlf)
            let _ ← live.editEnds lines [change]
            return (lines, cur, change)
          match result with
          | none => some (s.say "Revert hunk: the hunk could not be matched")
          | some (lines, cur, change) =>
            match s.tryEdit (fun _ => (Buffer.ofLines lines).setCursor ⟨cur, 0⟩)
                .other (some [change]) with
            | .error why => some (s.say s!"Hunk not reverted: {why}")
            | .ok (s', cs) =>
              some (s'.withMessage
                s!"Hunk reverted ({s.keyOf .save} saves, {s.keyOf .undo} undoes)", cs)
  | _, _ => s.treeMsg m

/-- The GUI pointer rule for the targets of this module. A hand (`some true`) shows over a thumb, a
gutter mark, `‹` or `›`, and a panel header button. `none` means that the point is not on one of
these targets. -/
def barsPointer? (s : State) (col row : Nat) : Option Bool :=
  if s.mode != .normal || s.overlay.isSome then none else
  match s.scrollbarAt col row with
  | some (_, _, .thumb _) => some true
  | some _ => some false
  | none =>
    if s.gutterClickable col row || s.foldClickable col row || (s.tabArrowAt col row).isSome ||
      (s.panelHeaderButtonAt col row).isSome then some true
    else none

end State

end Ideil.UI
