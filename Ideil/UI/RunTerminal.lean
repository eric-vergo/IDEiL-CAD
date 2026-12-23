/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Reduce
import Ideil.UI.KeyMap
import Ideil.UI.FileTree
import Ideil.UI.Panel

/-!
# Integrated terminal: reducer

The reducer side of `Ideil/UI/Terminal.lean`.

* When the terminal tab is shown and the panel has the focus (`termCaptures`), keys go to the shell
  (`termKey`). `Update.dispatchKey` calls it before the Esc stack of the overlays and the key map.
  The exception is the pass-through set: any Cmd chord in the GUI, F6 and Shift-F6, Ctrl-Q, the
  toggle itself and zoom.
* Shell output (`termMsg`) goes to the emulator. The replies of the emulator (DSR, DA) go directly
  back as `ptyInput`.
* `termSync` runs after each `update`. It resizes the pty when the body size changed (window resize,
  header drag, zoom, sidebar).
* `toggleTerminal` (Alt-` or Ctrl-`) shows, focuses and starts the shell. When the terminal has the
  keys, the same key hides the panel.

## References

* `docs/design/terminal.md`: the design of the terminal panel.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- `s` with the terminal state `t`. -/
def setTerm (s : State) (t : TerminalState) : State := { s with term := t }

/-- True if the terminal tab is on the screen. -/
def termVisible (s : State) : Bool :=
  s.build.visible && s.panel.tab == .terminal && (layout s).panel.h > 1

/-- True if the keys go to the shell. -/
def termCaptures (s : State) : Bool :=
  s.mode == .normal && s.overlay.isNone && s.focus == .panel && s.termVisible

/-- True if the IDE keeps the key when the terminal has the focus. The IDE keeps these keys:

* each Cmd chord (the macOS app's own keys, and a key that the menu bar took,
  `IdeilGui.Menu.eventOf`);
* the keys of the pane moves, quit, the terminal toggle and zoom;
* the command palette (F1). The terminal of VS Code also leaves it to the app.

All other keys, Control chords included, go to the shell. -/
def termPassThrough (s : State) (k : Key) (m : Mods) : Bool :=
  m.cmd || (match KeyMap.lookup .panel (.key k m) (KeyMap.macGui s.isGui) with
    | some c => [Command.focusNext, .focusPrev, .quit, .toggleTerminal, .zoomIn, .zoomOut,
        .zoomReset, .palette].contains c
    | none => false)

/-- The working directory for a new shell: the root of the tree, or otherwise the directory of the
active file. -/
def termCwd (s : State) : System.FilePath :=
  if !s.tree.root.toString.isEmpty then s.tree.root else
  let p := s.doc.path
  if p.toString.isEmpty || s.doc.path.toString == "untitled.lean" then "" else
  ((Path.absOf p s.tree.cwd).parent).getD ""

/-- Starts a shell sized to the panel body. When the panel is too small to show (fewer than 12
rows), this shows only a message. `termSync` starts the shell when the panel comes into view. -/
def spawnTerminal (s : State) : State × Array Cmd :=
  let b := Terminal.bodyRect (layout s)
  if b.h == 0 || b.w == 0 then
    s.say s.panelTooSmallMsg
  else
    let t := s.term
    let cwd := s.termCwd
    let t := { t with vt := Vt.VtScreen.new b.w b.h, scroll := 0, alive := false,
                      spawnRequested := true, exit? := none, cwd }
    (s.setTerm t, #[.io (.spawnShell t.id cwd b.w b.h)])

/-- Shows the terminal tab and gives it the focus. If no shell runs, it starts one. When the
terminal already has the keys, it hides the panel. -/
def toggleTerminal (s : State) : State × Array Cmd :=
  if s.termCaptures then
    ({ s with build := { s.build with visible := false } }.normalizeFocus, #[])
  else
    let s :=
      { s with build := { s.build with visible := true },
               panel := { s.panel with tab := .terminal } }
    if (layout s).panel.h ≤ 1 then
      s.say s.panelTooSmallMsg
    else
    let s := { s with focus := .panel }
    if s.term.alive || s.term.spawnRequested then (s, #[]) else s.spawnTerminal

/-- Terminal: Kill Shell. The shell answers with `ptyExited`. -/
def killTerminal (s : State) : State × Array Cmd :=
  if s.term.alive || s.term.spawnRequested then
    (s.withMessage "Shell killed", #[.io (.ptyKill s.term.id)])
  else s.say "No shell is running"

/-- The bytes of key `k` with `m` to a live shell: the view goes back to the bottom, the selection
ends, and the bytes go to the pty (nothing for a key without bytes). -/
def termSend (s : State) (k : Key) (m : Mods) : State × Array Cmd :=
  let t := s.term
  let b := Terminal.keyBytes t k m
  let s := s.setTerm { Terminal.clearSel t with scroll := 0 }
  (s, if b.isEmpty then #[] else #[.io (.ptyInput t.id ⟨b⟩)])

/-- The answer to the question about a paste of more than one line (`DialogAction.terminalPaste`):
the text that waits (`TerminalState.pastePending?`) goes to the shell as a paste, without its line
breaks when `oneLine` (`PasteWarning.oneLine`). Nothing goes when no text waits or the shell is no
longer live. -/
def termPaste (s : State) (oneLine : Bool) : State × Array Cmd :=
  let t := s.term
  let s := s.setTerm { t with pastePending? := none }
  match t.pastePending? with
  | some text =>
    if t.alive || t.spawnRequested then
      s.termSend (.paste (if oneLine then PasteWarning.oneLine text else text)) {}
    else (s, #[])
  | none => (s, #[])

/-- A key for the shell when `termCaptures` (`none` for the pass-through set). When the shell is
live, the key goes to it (`termSend`). A paste first follows the rule of the multi-line paste
warning (`PasteWarning.decide` with the setting `pasteWarning` and the shell's bracketed paste): it
goes to the shell, as given or as its first line, or it waits in `TerminalState.pastePending?` for
the answer to the question (`PasteWarning.dialog`). When the shell ended, Enter starts a new shell,
and other keys do nothing. -/
def termKey (s : State) (k : Key) (m : Mods) : Option (State × Array Cmd) :=
  if !s.termCaptures || s.termPassThrough k m then none else
  let t := s.term
  if t.alive || t.spawnRequested then
    match k with
    | .paste text =>
      match PasteWarning.decide s.pasteWarning t.vt.modes.bracketedPaste text with
      | .send text => some (s.termSend (.paste text) m)
      | .ask ls ctl =>
        some ((s.setTerm { t with pastePending? := some text }).openDialog
            (PasteWarning.dialog ls ctl),
          #[])
    | _ => some (s.termSend k m)
  else if k == .enter then some s.spawnTerminal
  else some (s, #[])

/-- The answers of the shell. -/
def termMsg (s : State) (msg : AppMsg) : Option (State × Array Cmd) :=
  let t := s.term
  match msg with
  | .ptySpawned id ok err =>
    if id != t.id then some (s, #[]) else
    if ok then some (s.setTerm { t with alive := true, spawnRequested := false }, #[])
    else
      some ({ s.setTerm { t with alive := false, spawnRequested := false, exit? := some 127 } with
                 message := s!"Cannot start the shell: {err}" }, #[])
  | .ptyOutput id bytes =>
    if id != t.id then some (s, #[]) else
    let (vt, replies) := (t.vt.feed bytes.data).takeReplies
    some (s.setTerm { Terminal.clearSel t with vt, scroll := 0 },  -- output ends a selection
      if replies.isEmpty then #[] else #[.io (.ptyInput t.id ⟨replies⟩)])
  | .ptyExited id code =>
    if id != t.id then some (s, #[]) else
    some
      (s.setTerm { t with alive := false, spawnRequested := false, exit? := some code, scroll := 0,
                             busy := false }, #[])
  | .ptyBusy id b =>
    if id != t.id then some (s, #[]) else some (s.setTerm { t with busy := b }, #[])
  | _ => none

/-- The mouse over the terminal body:

* The wheel scrolls the scrollback by its distance in rows (`State.wheelRows`). In the terminal UI,
  this is three rows for each notch, and Option gives five times as many. In the alternate screen,
  the wheel sends that many Up or Down keys, as the alternateScroll of xterm does.
* A left press focuses the terminal and starts a selection. A drag extends the selection (also past
  the edges of the body, clamped), and the release ends it.
* A drag that did not start in the body (the resize drag of the header) continues. -/
def termMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome || !s.termVisible then none else
  let b := Terminal.bodyRect (layout s)
  let t := s.term
  let cell : Nat × Nat := (min (m.row - b.y) (b.h - 1), min (m.col - b.x) (b.w - 1))
  if t.selecting && (m.kind == .drag || m.kind == .release) then
    some (s.setTerm { t with selHead := cell, selecting := m.kind == .drag }, #[])
  else
  -- the blank strip left of the body (under the file tree, no region of its own)
  -- belongs to the body's rows: a press there starts the selection at the row's first column
  let leftStrip := m.kind == .press && m.col < b.x && m.row ≥ b.y && m.row < b.y + b.h &&
    (s.hitAt m.col m.row).isNone
  let m := if leftStrip then { m with col := b.x } else m
  let cell : Nat × Nat := if leftStrip then (m.row - b.y, 0) else cell
  if !b.contains m.col m.row then none else
  -- rows of the terminal's cell height (three a notch in the terminal UI); Option multiplies
  -- by 5, as in the editor (VS Code's `terminal.integrated.fastScrollSensitivity`)
  let wheel : State × Array Cmd :=
    let (d, s) := s.wheelRows .terminal m s.wheelUnit
    let up := d < 0
    if t.vt.modes.altScreen then
      if !(t.alive || t.spawnRequested) || d == 0 then (s, #[]) else
      let one := Terminal.keyBytes t (if up then .up else .down) {}
      let keys := (List.replicate d.natAbs one).foldl (· ++ ·) ByteArray.empty
      (s, #[.io (.ptyInput t.id ⟨keys⟩)])
    else
      -- `scroll` counts rows up from the bottom
      (s.setTerm { Terminal.clearSel t with scroll := wheelTo t.scroll (-d) t.vt.maxScroll }, #[])
  match m.kind with
  | .wheelUp | .wheelDown => some wheel
  | .press =>
    if m.button == .left then
      some ({ s.setTerm { t with selAnchor? := some cell, selHead := cell, selecting := true } with
              focus := .panel }, #[])
    else none
  -- motion and release go on (a header drag may pass over the body)
  | .drag | .release => none
  | .wheelLeft | .wheelRight | .pinch => none

/-- After each update, the pty follows the body size. A shown terminal tab without a shell starts
one (clicked in the header, or the panel grew past 12 rows). This does not occur when the last shell
ended. Then Enter starts the shell. -/
def termSync (s : State) : State × Array Cmd :=
  if !s.termVisible then (s, #[]) else
  let t := s.term
  if !(t.alive || t.spawnRequested) then
    if t.exit?.isNone then s.spawnTerminal else (s, #[])
  else
  let b := Terminal.bodyRect (layout s)
  if b.w == 0 || b.h == 0 || (b.w == t.vt.cols && b.h == t.vt.rows) then (s, #[]) else
  let vt := t.vt.resize b.w b.h
  (s.setTerm { t with vt, scroll := min t.scroll vt.maxScroll }, #[.io (.ptyResize t.id b.w b.h)])

end State

namespace RunTerminal

/-- The terminal commands (toggle, Kill Shell, New Shell, and Copy and Paste when the terminal has
the focus), or `none` for the other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .toggleTerminal => some s.toggleTerminal
  | .killTerminal => some s.killTerminal
  | .newTerminal =>
    let s :=
      { s with build := { s.build with visible := true },
               panel := { s.panel with tab := .terminal } }
    if (layout s).panel.h ≤ 1 then some (s.say s.panelTooSmallMsg) else
    let s := { s with focus := .panel }
    if s.term.alive || s.term.spawnRequested then
      let (s, c1) := s.killTerminal
      let (s, c2) := (s.setTerm { s.term with id := s.term.id + 1 }).spawnTerminal
      some (s.withMessage "New shell", c1 ++ c2)
    else some s.spawnTerminal
  -- Copy / Paste while the terminal has the focus
  | .copy =>
    if s.focus != .panel || !s.termVisible then none else
    let t := Terminal.selText s.term
    if t.isEmpty then some (s.say "Nothing selected in the terminal (drag to select)")
    else
      some
        ({ s with clipboard := t, message := s!"Copied {t.length} characters" }, #[.setClipboard t])
  | .paste =>
    if s.focus != .panel || !s.termVisible || !(s.term.alive || s.term.spawnRequested) then
      none else
    some (s, #[.requestPaste])
  | _ => none

end RunTerminal

end Ideil.UI
