/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadInput
import Ideil.UI.Run
import Ideil.UI.RunCadPreview
import Ideil.UI.RunCadTree
import Ideil.UI.RunSmooth
import Ideil.UI.RunImageSource
import Ideil.UI.ThemePreview.Kick
import Ideil.UI.ThemeCheck.Depth

/-!
# Reducer

`update` is pure. It maps an event to a new state, plus commands for the IO shell (`Ideil.UI.App`).
It can be tested without a terminal. `updateKey` is the entry for keys only (some tests drive it).
Both go through `keyEvent`.

The key dispatch (`keyEvent`), in order:

1. An open dialog takes each key, before the modes.
2. The modes that capture keys (`confirmQuit`, `confirmClose`, the key reference `help`).
3. `dispatchKey`: an open overlay (quick pick, context menu). Otherwise, the focused terminal
   (`termKey`) and the input of the focused scratchpad (`scratchKey`). Then the completion popup and
   hover box (`navPopupKey`), and the find bar when it has the focus.
4. `commandKey`:
   * a pending `Ctrl-K` chord;
   * the keys of the special tabs (theme editor, image, Markdown preview, Welcome);
   * the text keys of the macOS GUI (`macTextKey`);
   * `KeyMap.lookup` for the focused pane → `Command.run`.
5. `modKey` (Shift-selection, Alt-1..9).
6. The text-editing keys (`baseKey`: `normalKey`, or the keys of the focused pane). An unbound
   Alt+char is replayed as Esc and then the char (what a terminal sends for it).

The building blocks are in `Ideil/UI/Reduce.lean`.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The text-editing keys for the focused pane. -/
def baseKey (s : State) (k : Key) : State × Array Cmd :=
  -- Esc closes a diff tab (read-only, never dirty: no prompt)
  if s.focus == .editor then
    (if k == .esc && s.cur.kind.isDiff then s.closeTabNow s.active else normalKey s k) else
  -- the panel's tabs and list rows
  match s.panelKey k with
  | some r => r
  | none =>
  -- the file tree
  match s.treeKey k with
  | some r => r
  | none =>
  match RunChrome.infoKey Command.run s k with  -- Enter on `[ Restart File ]`
  | some r => r
  | none =>
  -- Enter on a message row, Left/Right on a toggle row of the infoview
  match RunInfoview.key s k with
  | some r => r
  | none => paneKey normalKey s k

/-- Undo a go-to-line preview: the cursor goes back to where the quick pick opened. -/
def restorePreview (s : State) (q : QuickPickState) : State :=
  match q.previewOrigin? with
  | some o => if s.buf.cur == o then s else
    let s := (s.setBuf (s.buf.setCursor o)).setAnchor none
    -- (the start of a row is where its header puts the caret)
    match s.selectedRow? with
    | some i =>
      let atHead := s.cur.fold.rows[i]?.any (⟨·.found.head, 0⟩ == o)
      if s.caretHidden || atHead then s.selectRow i else s
    | none => s
  | none => s

/-- Shows the go-to-line target when the user types (`:` in quick open, or Ctrl-G). -/
def previewLine (s : State) (q : QuickPickState) : State :=
  if q.previewOrigin?.isNone then s else
  match q.effMode, q.lineTarget? with
  | .line, some p => { (s.setBuf (s.buf.setCursor p)).setAnchor none with centerJump := true }
  | _, _ => s.restorePreview q

/-- Enter in a quick pick: run the selected command, switch to the tab, jump to the line. -/
def quickPickAccept (s : State) (q : QuickPickState) : State × Array Cmd :=
  let s0 := { s with overlay := none }
  match s0.compareAccept? q with  -- "Compare: Active File with…" picked the other file
  | some r => r
  | none =>
  match s0.workspacePickAccept? q with  -- path prompt rows, recent projects, forget
  | some r => r
  | none =>
  match q.effMode with
  | .input _ onAccept =>
    match onAccept q.query with
    | some c => c.run { s0 with pickAccepted? := some q.query }  -- rename's new name
    | none => (s0, #[])
  | _ =>
    match (q.selected?.map (·.action) : Option PickAction) with
    -- MRU
    | some (.command c) => s0.recordThen c (q.effMode == .commands) fun s =>
      c.run (s.restorePreview q)
    | some (.forgetMru k) => s0.forgetMruInPick q k  -- an MRU row's ×
    | some (.tab i) => (s0.restorePreview q).switchTab i
    | some (.openPath p) => (s0.restorePreview q).openPath p
    | some (.codeAction i) => (s0.restorePreview q).applyCodeAction i
    | some (.cadLoft id) =>  -- a kind of the loft in a CAD view
      match s0.cur.kind.cadSrc? with
      | some src =>
        let (s, cs) := s0.loftChoose src id
        (s.noticed s0, cs)
      | none => (s0, #[])
    | some (.cadInsert id after) => s0.insertOperation id after  -- a step of a part
    -- the bodies of the part in a CAD view
    | some (.cadBody n) => s0.cadBodyToggle n
    | some (.cadBodyColorOf ns) => s0.cadBodyColorPick ns
    | some (.cadBodyColor ns c?) => s0.cadBodyColorWrite ns c?
    | some (.leanDecl root n) =>  -- a web page's declarations
      (s0.withMessage s!"Looking for {n} in the project…", #[.io (.findDecl root n)])
    | some (.openAt p pos ro) =>  -- a definition target
      s0.gotoLocation { path := p, selection := (pos, pos), readOnly := ro }
    | some (.openSymbol p l c u ro) =>  -- a workspace symbol
      (s0.restorePreview q).openSymbol p l c u ro
    | some (.jump p) =>
      -- go to line (and other quick-pick jumps) can be undone with Go Back
      let s0 := { s0 with nav := s0.nav.push ⟨s0.doc.path, q.previewOrigin?.getD s0.buf.cur⟩,
                          centerJump := true }
      ((s0.setBuf (s0.buf.setCursor p)).modifyDoc fun d =>
        { d with anchor := none, undo := d.undo.breakGroup,
                 fold := { d.fold with parked? := none } },
       #[])
    | _ => (s0.restorePreview q, #[])

/-- The keys when a quick pick is open. Other keys are ignored.

* Typed text filters (and switches the mode on the `>`, `@` and `:` prefixes of Ctrl-P).
* Up, Down, PgUp and PgDn select, and Enter accepts.
* Esc closes (and puts back a go-to-line preview).
* F1 toggles the palette, and Ctrl-Q still quits.

The query is the text as typed, with no Unicode abbreviations (they expand only in the editor, as in
VS Code). Enter in Go to File, when the workspace scan still runs and nothing matches yet, waits for
the scan (`QuickPickState.acceptOnScan`, `scanArrived`). -/
def quickPickKey (s : State) (q : QuickPickState) (k : Key) (m : Mods) : State × Array Cmd :=
  let rows := q.itemRows s.rows
  let put (q : QuickPickState) : State × Array Cmd :=
    ({ s with overlay := some (.quickPick q) }, #[])
  let edit (query : String) : State × Array Cmd :=
    let q := { q with query, selectAll := false, selFrom := 0, acceptOnScan := false }.refresh
    ({ s.previewLine q with overlay := some (.quickPick q) }, #[])
  -- with the query selected, typing / pasting replaces the selected part and Backspace clears it;
  -- a prefilled file name left as it was gives way to an absolute path typed or pasted after it
  let base := if q.selectAll then String.ofList (q.query.toList.take q.selFrom) else q.query
  let fresh (t : String) : String :=
    if !q.prefill.isEmpty && q.query == q.prefill && t.startsWith "/" then "" else base
  match s.pathPickKey? q k with  -- Tab / Right complete in the path prompt
  | some r => r
  | none =>
  match k with
  -- Esc also ends a "Compare: Active File with…" pick and a Close Tab dialog's pending save
  | .esc =>
    ({ (s.restorePreview q).clearCloseAfterSave with overlay := none, compareFrom? := none }, #[])
  | .enter =>
    -- the query's matches are not all there yet: open the top one when the scan arrives
    if q.effMode == .files && q.scanning && q.selected?.isNone then
      put { q with acceptOnScan := true }
    else s.quickPickAccept q
  | .char c => if m.alt || m.ctrl then (s, #[]) else edit ((fresh c.toString).push c)
  | .paste t =>
    edit (fresh t ++
      String.ofList (t.toList.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c))
  | .backspace => if q.query.isEmpty then (s, #[]) else
    edit (if q.selectAll then base else String.ofList q.query.toList.dropLast)
  | .ctrl 'a' => put { q with selectAll := !q.query.isEmpty, selFrom := 0 }
  | .left | .right => put { q with selectAll := false }  -- keep the text
  | .up => put (q.moveSel (-1) rows)
  | .down => put (q.moveSel 1 rows)
  | .pageUp => put (q.moveSel (-(Int.ofNat rows)) rows)
  | .pageDown => put (q.moveSel (Int.ofNat rows) rows)
  | .home => put ({ q with selectAll := false }.moveSel (-(Int.ofNat q.filtered.size)) rows)
  | .endKey => put ({ q with selectAll := false }.moveSel (Int.ofNat q.filtered.size) rows)

  | .fn 1 =>
    let s := { s.restorePreview q with overlay := none }
    if q.effMode == .commands && !q.quickOpen then (s, #[]) else (s.openQuickPick .commands, #[])
  | .ctrl 'q' => Command.quit.run { s.restorePreview q with overlay := none }
  | .fn 5 => s.quickOpenRescan q
  -- Ctrl-V / Cmd-V pastes the platform clipboard (it comes back as `.paste`)
  | .ctrl 'v' => (s, #[.requestPaste])
  | _ => (s, #[])

/-- The answer of the workspace scan (`RunTree.appMsg`). A Go to File Enter that came before it
(`QuickPickState.acceptOnScan`) now opens the top match of the query. When nothing matches (Enter on
an empty list), the picker stays open. -/
def scanArrived (s : State) (ps : Array String) : State × Array Cmd :=
  let (t, cs) := s.appMsg (.treeScanned ps)
  let s := RunCadLayout.nameFollow t s
  match s.overlay with
  | some (.quickPick q) =>
    if !q.acceptOnScan || q.scanning then (s, cs) else
    let q := { q with acceptOnScan := false }
    if q.selected?.isNone then ({ s with overlay := some (.quickPick q) }, cs) else
    let (s', c2) := s.quickPickAccept q
    (s', cs ++ c2)
  | _ => (s, cs)

/-- Name of a key for messages (`Ctrl-K x is not bound`). -/
def keyName : Key → String
  | .char c => c.toString
  | .ctrl c => s!"Ctrl-{c.toUpper}"
  | .fn n => s!"F{n}"
  | .tab => "Ctrl-I"
  | k => (repr k).pretty

/-- The second key of a `Ctrl-K` chord as the user pressed it, for the "is not bound" message.

* With Cmd held (the macOS app reads Cmd as Ctrl), it is `Cmd-P`, not `Ctrl-P`.
* In the macOS app (`mac`), a letter is in upper case, as VS Code writes it. The terminal keeps
  `Ctrl-K x`. -/
def chordKeyName (k : Key) (m : Mods) (mac : Bool := false) : String :=
  let n := match k with
    | .char c => if mac then c.toUpper.toString else c.toString
    | k => keyName k
  if !m.cmd then n
  else if n.startsWith "Ctrl-" then "Cmd-" ++ (n.drop 5).toString
  else "Cmd-" ++ n

/-- The macOS text-navigation keys in the GUI editor, as the defaults of VS Code on macOS. They come
before the key map, whose `Ctrl-` rows are Cmd keys there. The value is `none` for other keys.

* Cmd-Left goes to the line start (the first non-blank, as a toggle, `cursorHome`), and Cmd-Right to
  the line end.
* Cmd-Up and Cmd-Down go to the top and bottom of the file.
* With Shift, each of these selects. Option-Shift-Left and Option-Shift-Right select by word.
* Cmd-Backspace and Cmd-Delete delete to the start and end of the line (`deleteAllLeft`,
  `deleteAllRight`).
* Control-1..9 switch to tab n from any pane (the `openEditorAtIndex` of VS Code). Option-`<digit>`
  types a character on macOS. Cmd-3..9 do nothing (there is no third group).

Only the macOS GUI (`KeyMap.macGui`) uses these. Keys that are commands (Option-Left and
Option-Right word moves, Control-minus Go Back) are rows of `KeyMap.table` of the macOS GUI instead.
Thus the menus and the palette show what runs. -/
def macTextKey (s : State) (k : Key) (m : Mods) : Option (State × Array Cmd) :=
  if !KeyMap.macGui s.isGui || s.mode != .normal || s.overlay.isSome then none else
  -- Control-<digit> (Cmd-1 / Cmd-2 are the editor groups' keys in the key map)
  let digit := match k with
    | .char c => if '1' ≤ c && c ≤ '9' then some (c.toNat - '1'.toNat) else none
    | _ => none
  if let some i := digit then
    if m.ctrl && !m.cmd && !m.alt && !m.shift then
      some (if i < s.docs.size then s.switchTab i else s.say s!"No tab {i + 1}")
    else if m.cmd && i ≥ 2 then some (s, #[])
    else none
  else
  if s.focus != .editor then none else
  let sh := m.shift
  if m.cmd && !m.alt then
    match k with
    | .left => some (s.moveSel sh Ideil.Edit.LineOps.homeToggle)
    | .right => some (s.moveSel sh (·.moveEnd))
    | .up => some (s.moveSel sh (·.moveDocStart))
    | .down => some (s.moveSel sh (·.moveDocEnd))
    | .backspace => if sh then none else some (s.deleteWord (·.moveHome))
    | .delete => if sh then none else some (s.deleteWord (·.moveEnd))
    | _ => none
  else if m.alt && !m.ctrl && sh then
    match k with
    | .left => some (s.moveSel true (·.wordLeft))
    | .right => some (s.moveSel true (·.wordRight))
    | _ => none
  else none

/-- Steps 3-5 of the dispatch (no overlay open). -/
def commandKey (s : State) (k : Key) (m : Mods) : State × Array Cmd :=
  let e := Event.key k m
  match s.chord? with
  | some _ =>
    let s := { s with chord? := none }
    if k == .esc then (s, #[]) else
    match KeyMap.lookupChord s.focus e (KeyMap.macGui s.isGui) with
    | some c => c.run s
    | none =>
      s.say s!"{s.shellKey "Ctrl-K"} {chordKeyName k m (KeyMap.macGui s.isGui)} is not bound"
  | none =>
    if KeyMap.isChordPrefix e then
      ({ s with chord? := some k,
                message := s!"{s.shellKey "Ctrl-K"} was pressed; waiting for the second key" },
        #[])
    else
    -- the header of a row, the theme editor tab and its picker, an image tab, a Markdown preview
    match s.rowDragKey k <|> s.featureRowKey Command.run k m <|> s.headerKey k m <|>
        s.themeEditorKey k m <|> s.imageSourceKey k m <|> s.imageKey k m <|> s.mdKey k m <|>
        s.cadLayerKey Command.run k m <|> s.cadKey k m <|> s.featureFaceKey Command.run k m with
    | some r => r
    | none =>
    match s.welcomeKey Command.run k m with  -- Enter / Esc on the Welcome tab
    | some r => r
    | none =>
    match s.libraryKey k m with  -- Left / Right / Enter / Esc on the Library tab
    | some r => r
    | none =>
    match s.macTextKey k m with
    | some r => r
    | none =>
    match KeyMap.lookup s.focus e (KeyMap.macGui s.isGui) with  -- the macOS GUI's own rows
    | some c => c.run s
    | none =>
      match s.modKey k m with
      | some r => r
      | none =>
        match k with
        | .char c =>
          -- an unbound Ctrl / Cmd chord on a character key (Cmd-0, Cmd-3, Control-0, …) types
          -- nothing, as in VS Code
          if m.ctrl then (s, #[])
          else if m.alt then
            let (s1, c1) := s.baseKey .esc
            let (s2, c2) := s1.baseKey (.char c)
            (s2, c1 ++ c2)
          else s.baseKey k
        | _ => s.baseKey ((Event.key k m).toKey?.getD k)

/-- A key with no capturing mode. An open overlay takes it. Otherwise, `commandKey` takes it. -/
def dispatchKey (s : State) (k : Key) (m : Mods := {}) : State × Array Cmd :=
  match s.overlay with
  | some (.quickPick q) =>
    let (s', c) := s.quickPickKey q k m
    -- the `@` outline asks for symbols, `#` for the workspace's; a directory typed in the path
    -- prompt is listed
    let (s', c2) := s'.kickSymbols.wsSync.searchTypeTick
    let (s', c3) := s'.pathKick
    (s', c ++ c2 ++ c3)
  | some (.prompt d) => s.dialogKey Command.run d k m  -- (normally taken in `keyEvent` first)
  -- the context menu; a key it does not take closes it and acts as usual
  | some (.contextMenu cm) =>
    match s.menuKey Command.run cm k m with
    | some r => r
    | none => { s with overlay := none }.commandKey k m
  | none =>
    match s.formKey Command.run k m with  -- the form of an operation while it has the keys
    | some r => r
    | none =>
    -- the focused terminal takes the keys (except its pass-through set)
    match s.termKey k m with
    | some r => r
    | none =>
    match s.scratchKey k m with  -- the focused scratchpad's input
    | some r => r
    | none =>
    -- the completion popup and the hover box come first in the Esc stack
    match s.navPopupKey k m with
    | some r => r
    | none =>
    -- the find bar takes the keys while focused; Esc closes it first otherwise
    match s.find? with
    | some f =>
      if f.focused then s.findKey (fun s k m => s.commandKey k m) f k m
      else if k == .esc && s.focus == .editor then (s.findClose, #[])
      else s.commandKey k m
    | none => s.commandKey k m

/-- The keys in the key reference (`Mode.help`). Esc and F1 close it. The movement keys scroll it by
whole rows (the last position of the pixel page is its end in points, `VM.Help.pxMax`). Ctrl-Q still
quits. The reference takes all other keys. -/
def helpKey (s : State) (k : Key) : State × Array Cmd :=
  let page := max 1 (s.rows / 2)
  let scrollTo (n : Nat) : State × Array Cmd :=
    match (layout s).px with
    | some p =>
      let (mx, mxSub) := VM.Help.pxMax p VM.Help.guiRows.size
      let (t, sub) := if n < mx || (n == mx && mxSub == 0) then (n, 0) else (mx, mxSub)
      ({ s with helpScroll := t, helpSub := sub }, #[])
    | none => ({ s with helpScroll := min n (KeyMap.helpMaxScroll s.rows s.isGui) }, #[])
  match k with
  | .esc | .fn 1 => ({ s with mode := .normal, helpScroll := 0, helpSub := 0 }, #[])
  | .ctrl 'q' => Command.quit.run { s with mode := .normal }
  | .down => scrollTo (s.helpScroll + 1)
  | .up => scrollTo (s.helpScroll - 1)
  | .pageDown => scrollTo (s.helpScroll + page)
  | .pageUp => scrollTo (s.helpScroll - page)
  | .home | .ctrlHome => scrollTo 0
  | _ => (s, #[])

/-- True if a key or a command brings the view of the editor to its caret. The key or command took
the state from `before` to `s`, with commands `cmds`. This is true when one of these occurred:

* it moved the caret;
* it changed the text (`Cmd.docChanged`, which also increments the `EditorDoc.editGen` of the tab);
* it switched, opened or closed a tab, or changed the editor group;
* a jump asked for it (`State.centerJump`). -/
def revealWanted (s before : State) (cmds : Array Cmd) : Bool :=
  s.centerJump || cmds.contains .docChanged || s.active != before.active ||
    s.activeGroup != before.activeGroup || s.docs.size != before.docs.size ||
    s.buf.cur != before.buf.cur || s.buf.lineCount != before.buf.lineCount

/-- After a key or a command, the editor scrolls to its caret (`ensureVisible`) when `revealWanted`
says so. Otherwise, it keeps the scroll that the user gave it, clamped to the end of the document
(`clampScroll`). VS Code also keeps the scroll of an editor for the commands that do not change its
caret and text. Examples are a toggle of a pane or the panel, Esc, and a copy without a selection.
Each key, menu command and dialog answer ends here (`keyEvent`, `menuCommand`). -/
def revealAfterKey (s before : State) (cmds : Array Cmd) : State :=
  if revealWanted s before cmds then s.ensureVisible else s.clampScroll

/-- The key reducer with modifiers. It clears the transient message on each key, then dispatches on
the mode. -/
def keyEvent (s : State) (k : Key) (m : Mods := {}) : State × Array Cmd :=
  -- an open dialog takes every key (its own keys, Enter / Esc / arrows), before the modes. The
  -- quit key never answers a quit question (`quitDialogOpen`: it is ignored there, as VS Code's
  -- modal dialog takes no quit shortcut), so a double press or a key repeat loses nothing; on any
  -- other dialog it closes it unanswered and quits (at once while copies are kept, else through
  -- the quit question)
  match s.dialog? with
  | some d =>
    if k == .ctrl 'q' && s.quitDialogOpen then (s, #[]) else
    if k == .ctrl 'q' then
      let (s', cmds) := Command.quit.run s.dialogLeave
      (s'.normalizeFocus, cmds)
    else
    let s := { s with centerJump := false }
    let (s', cmds) := s.dialogKey Command.run d k m
    (s'.normalizeFocus.findRefresh.revealAfterKey s cmds |>.dropStaleAbbrev, cmds)
  | none =>
  let s := s.setOverwriteArmed false
  let s := { s with centerJump := false }  -- only the jump's own key centres
  let (s', cmds) := match s.mode with
    | .confirmClose _ =>
      match k with
      | .esc => ({ s with mode := .normal, message := "" }, #[])
      | _ => dispatchKey { s with mode := .normal, message := "" } k m
    | .confirmQuit =>
      match k with
      -- a quit request never answers the quit question
      | .ctrl 'q' => (s, #[])
      -- Save All from the prompt: the saves, then the quit when every save succeeded
      | .ctrl 's' => ({ s with mode := .normal, message := "" }, #[Cmd.saveAll, Cmd.quitIfSaved])
      | .esc => ({ s with mode := .normal, message := "" }, #[])
      | _ => dispatchKey { s with mode := .normal, message := "" } k m
    | .help => s.helpKey k
    | .normal => dispatchKey s.clearMessage k m
  let s' := s.navAfterKey s' k m cmds  -- popups follow the key; auto completion
  let s' := s'.normalizeFocus.findRefresh
  -- the find matches follow the edit; a pending abbreviation the key ended is dropped
  (s'.revealAfterKey s cmds |>.dropStaleAbbrev, cmds)

/-- A menu-bar command. First these close: any open mode (key reference, close or quit prompt) and
overlay (palette, quick pick, prompt, popup). Also a pending chord, and the hover and completion
popups. Then `c` runs as its key does, with the same clean-up as `keyEvent`. The find bar stays
(Find from the menu focuses it again). -/
def menuCommand (s : State) (c : Command) : State × Array Cmd :=
  s.recordThen c true fun s =>  -- the menu bar records the command (MRU)
  -- Quit chosen while the quit question is up does nothing, nor does Close Tab while the question
  -- about a close is: neither answers it
  match s.dialog?, s.mode, c with
  | some _, .confirmQuit, .quit | some _, .confirmClose _, .closeTab => (s, #[])
  | _, _, _ =>
  let s := s.dialogLeave
  match s.mode, c with
  -- Edit ▸ Paste (Cmd-V's menu item) pastes into an open quick pick's query
  | .normal, .paste =>
    match s.overlay with
    | some (.quickPick _) => (s, #[.requestPaste])
    | _ =>
           if let some r := s.formCommand? Command.run c then r else
           let s := { s with mode := .normal, overlay := none, chord? := none, hover? := none,
                             completion? := none, message := "", centerJump := false }
           let (s', cmds) := c.run s
           (s'.normalizeFocus.findRefresh.revealAfterKey s cmds |>.dropStaleAbbrev, cmds)
  | _, _ =>
  match s.formCommand? Command.run c with  -- the Edit menu for the form that has the keys
  | some r => r
  | none =>
  let s := { s with mode := .normal, overlay := none, chord? := none, hover? := none,
                    completion? := none, message := "", centerJump := false }
  let (s', cmds) := c.run s
  (s'.normalizeFocus.findRefresh.revealAfterKey s cmds |>.dropStaleAbbrev, cmds)

/-- The key reducer without modifiers (for some tests and callers). -/
def updateKey (s : State) (k : Key) : State × Array Cmd := s.keyEvent k {}

/-- The outlines of the tabs that `replaced` picks (the tabs whose outline an answer replaces). When
they are large (`Outline.bigLines` symbols or more), they go to a job thread for release
(`AppJob.releaseSymbols`). The release of half a million symbols took about 20 ms of the frame that
used the answer. -/
def releaseOutlines (s : State) (replaced : EditorDoc → Bool) : Array Cmd :=
  let olds := s.allDocs.filterMap fun d =>
    if replaced d && d.symbols.size ≥ Outline.bigLines then some d.symbols else none
  if olds.isEmpty then #[] else #[.io (.releaseSymbols olds)]

/-- The `n` code points before the caret replaced by the text that the input method commits next
(`Event.replace`). The replacement is text input, so it first cancels a pending chord (as VS Code's
text input does): the committed text that follows goes into the text, not to the chord.

* Where the editor takes the text (`editorTakesText`), the selection goes, and one delete removes
  exactly the code points from `col - min n col` to the caret on the caret's line (a Backspace
  key would delete to an indent stop or join lines). The delete starts a new undo step, and the
  typed text that follows joins it (`Undo.replacing`): one undo step gives back the text before
  the replacement.
* Elsewhere (the inputs of the pixel chrome, the terminal), `n` Backspace keys go to the text box
  that has the caret, as typed ones do. -/
def replaceBefore (s : State) (n : Nat) : State × Array Cmd := Id.run do
  let s := { s with chord? := none }
  if s.editorTakesText then
    let s0 := { s with mode := .normal, centerJump := false, completion? := none,
                       hover? := none }.clearMessage.setOverwriteArmed false
    if s.onHeader && !s.readOnly then return s0.say s0.headerText
    let s1 := (s0.modifyDoc fun d => { d with undo := d.undo.breakGroup }).setAnchor none
    let p := s1.buf.cur
    let (s2, cmds) := s1.editDelete fun b => b.deleteRange ⟨p.line, p.col - min n p.col⟩ p
    let s2 := s2.modifyDoc fun d => { d with undo := d.undo.replacing }
    return (s2.findRefresh.revealAfterKey s cmds |>.dropStaleAbbrev, cmds)
  let mut s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  let mut cmds : Array Cmd := #[]
  for _ in [0:n] do
    let (s', c) := s.keyEvent .backspace {}
    s := s'
    cmds := cmds ++ c
  return (s.modifyDoc fun d => { d with undo := d.undo.replacing }, cmds)

/-- A line break (`tab` false) or a tab (`tab` true) typed outside a key event (`Event.typedBreak`,
`Event.typedTab`: dictation's "new line" and "tab", an input method). It is typed text, as in VS
Code, not the Return or Tab key. Typed text cancels a pending chord (as in `replaceBefore`); then:

* the terminal, when it takes the keys (`termCaptures`, no dialog), gets Return or Tab as from
  the keyboard;
* where the editor takes the text (`editorTakesText`), an open completion popup closes without
  its suggestion, and the editor makes the edit of its Return or Tab key without a popup: the line
  breaks with the indent rule (`Indent.insertNewline`), or the tab goes in (`Indent.tab`), over the
  selection when there is one;
* elsewhere (a dialog, the quick pick and its inputs, the find widget, the Explorer's name input,
  a pane) nothing happens: a single-line input ignores a typed line break. -/
def typedBreak (s : State) (tab : Bool) : State × Array Cmd :=
  let k := if tab then Key.tab else .enter
  let s := { s with chord? := none }
  if s.dialog?.isNone && s.termCaptures then s.keyEvent k {}
  else if s.editorTakesText then { s with completion? := none }.keyEvent k {}
  else (s, #[])

/-- The event reducer, without the work on the title (see `update`):

* Keys go to `keyEvent` (Shift-Tab does nothing).
* `.closeRequest` (the close button, a quit request of the system) does nothing while a quit
  question is open (`quitDialogOpen`). Else it quits at once when recovery copies are kept
  (`closeRequestQuit`). Otherwise, it is Ctrl-Q, after a dialog without an answer for Ctrl-Q
  closes (`dialogLeave`).
* `.resize` is `State.resize`.
* `.tick` records the clock, and runs the navigation tick (engine answers, the hover of the mouse at
  rest).
* Mouse events go through the handlers of the dialog, menu, quick pick, bar, split and panes.
* App messages (the answers of the shell) go to their handlers.
* `.compose` keeps the input method's composition, which the GUI shows at the caret.
* `.replace` deletes the code points before the caret that the committed text replaces
  (`replaceBefore`).
* `.typedBreak` and `.typedTab` are a line break and a tab typed outside a key event
  (`typedBreak`).
* `.focus true` (the terminal came back to the front) asks for every input of the followed tab's
  check to be looked at again (`State.wantInputs`); `.focus false` does nothing. -/
def updateCore (s : State) (e : Event) (fuel : Nat := 1) : State × Array Cmd :=
  -- the answers of the worker of a preview
  if let some r := (match e with | .app m => s.trialMsg? m | _ => none) then r else
  match e with
  -- CSI Z
  | .key .tab m => if m.shift && !s.termCaptures && !s.formHasKeys then (s, #[]) else
    s.keyEvent .tab m
  | .key k m => s.keyEvent k m
  -- a quit question that is open takes no quit request (`quitDialogOpen`); else, with recovery
  -- copies kept: quit at once, never held up by another dialog (`closeRequestQuit`); without: the
  -- quit key, which closes another dialog without an answer (`dialogLeave`)
  | .closeRequest =>
    if s.quitDialogOpen then (s, #[])
    else s.closeRequestQuit.getD (s.updateKey (.ctrl 'q'))
  | .resize cols rows => (s.closeMenu.resize cols rows, #[.redraw])  -- the menu closes
  | .compose c => ({ s with composition := c }, #[])
  | .replace n => s.replaceBefore n
  | .typedBreak => s.typedBreak false
  | .typedTab => s.typedBreak true
  | .tick now =>
    let s := s.dragAutoScroll  -- a selection drag held past the text's edge keeps scrolling
    -- engine answers, mouse-rest hover; the quick pick's typed-search delays
    let (s, c) := { s with nowMs := now }.ringTick.navTick
    let (s, c2) := s.wsSync.searchTypeTick
    (s, c ++ c2)
  | .mouse m =>
    -- a dialog takes the mouse (buttons), the key reference ([×], wheel, outside closes), the
    -- completion popup / hover box (rows, wheel, link) before everything else
    match s.dialogMouse Command.run m <|> s.helpMouse m <|> s.popupMouse m with
    | some r => r
    | none =>
    -- an open context menu takes the mouse; a press outside closes it and goes on
    match s.menuMouse Command.run m with
    | some r => r
    | none =>
    -- the form of an operation under the pointer; a press elsewhere can take the keys from it
    let (s, inForm) := s.formMouse m
    match inForm with
    | some r => r
    | none =>
    -- the layer of a CAD view that took the press gets every event until the release
    let (s, held) := s.cadOwned Command.run m
    match held with
    | some r => r
    | none =>
    -- a pinch, and a trackpad scroll event without a distance (the fingers came down or were
    -- lifted), are for a CAD view only
    if m.kind == .pinch || (m.precise && m.amount == 0) then s.cadPinch Command.run m else
    -- the Explorer's inline name input: a press elsewhere commits (or cancels) it first
    match s.treeInlineMouse? m with
    | some (_, .inside) => (s, #[])
    | some (q, .blur commit m') =>
      let (s1, c1) := if commit then quickPickAccept s q else (s.pickClosed restorePreview q, #[])
      match fuel with
      | n + 1 => let (s2, c2) := s1.updateCore (.mouse m') n; (s2, c1 ++ c2)
      | 0 => (s1, c1)
    | none =>
    -- rows, ×, wheel; a press outside closes it and goes on
    match s.quickPickMouse quickPickAccept restorePreview m with
    | some r => r
    | none =>
    let s := s.quickPickOutside restorePreview m
    -- a press closes the menu and ends a sash drag that missed its release
    let s := if m.kind == .press then { s.closeMenu with sash? := none, pressPt? := m.pt } else s
    -- a left press also ends the drag of a row that missed its release
    let s := if m.kind == .press && m.button == .left then { s with rowDrag? := none } else s
    -- a press closes the popups; Ctrl-click goes to the definition; motion (GUI) rests
    let s := { s.navMouseClose m with centerJump := false }
    -- scrollbars, the gutter's marks, the tab strip's wheel / middle press / ‹ ›, the
    -- breadcrumbs' file menu, the panel header's buttons and Build rows, the outline's wheel
    -- (a scroll bar lies over the rows of a CAD document: a press on it is for none of them)
    match s.rowDragMouse m <|> s.scrollbarMouse m <|> s.featureRowMouse Command.run m <|>
      s.barsMouse Command.run m with
    | some r => r
    | none =>
    -- the split editor (border, tab drag); a press in the other group focuses it and goes
    -- again (once), a wheel there goes again on the swapped groups and the focus stays
    match s.splitMouse m (match fuel with
        | n + 1 => some fun s' => s'.updateCore (.mouse m) n
        | 0 => none) with
    | some r => r
    | none =>
    -- the layers of a CAD view, over its picture
    let s := s.cadPointerLeft Command.run m
    match s.cadPointer Command.run m with
    | some r => r
    | none =>
    -- a right press opens the context menu of the region under it
    if m.kind == .press && m.button == .right && !m.mods.ctrl && s.mode == .normal &&
      s.overlay.isNone then
      ((s.findBlur m).openContextMenu m.col m.row (textRow := some (s.textRowOf m)), #[])
    else
    match RunCore.commandBarMouse Command.run s m <|> s.trustBannerMouse m <|>
      RunChrome.outlineSashMouse s m <|> RunChrome.mouse Command.run s m <|>
      s.boundaryMouse m with
    | some r => r
    | none =>
    -- the theme editor, an image tab's toolbar, a Markdown preview, a web tab's toolbar
    match s.themeEditorMouse m <|> s.imageSourceMouse m <|> s.imageMouse m <|> s.mdMouse m <|>
      s.cadMouse m <|> s.webMouse m with
    | some r => r
    | none =>
    match s.welcomeMouse Command.run m with
    | some r => r
    | none =>
    match s.libraryMouse m with  -- the Library tab's buttons, rows and wheel
    | some r => r
    | none =>
    match s.navMouse m with
    | some r => r
    | none =>
    -- the find bar and the panel's tabs / rows first; then drop a stale pending abbreviation
    let s := s.findBlur m
    match s.termMouse m with  -- wheel and press on the terminal body
    | some r => r
    | none =>
    match s.scratchMouse m with  -- wheel, input row, output rows of the scratchpad
    | some r => r
    | none =>
    match s.findPanelMouse m with
    | some (s', c) => (s'.dropStaleAbbrev, c)
    | none =>
    match s.treeMouse m with  -- rows and wheel of the file tree
    | some (s', c) => (s'.dropStaleAbbrev, c)
    | none =>
    match RunInfoview.press s m with  -- toggles and message rows of the infoview
    | some (s', c) => (s'.findRefresh.dropStaleAbbrev, c)
    | none => let (s', c) := s.mouseEvent m; (s'.findRefresh.dropStaleAbbrev, c)
  | .app (.command c) => s.menuCommand c  -- the macOS menu bar
  | .app (.openOperation id) => s.openOperation id  -- the form of a CAD operation
  | .app (.themeSaved ok f) => s.themeSavedMsg ok f  -- names the path written
  | .app (.signalQuit sig) => ({ s with message := s!"Quitting on signal {sig}" }, #[.quit])
  -- the terminal's colours, for the theme designer's contrast figures
  | .app (.termColors ws) => ({ s with termColors? := some ws }, #[.redraw])
  -- the macOS appearance, for the theme that follows it
  | .app (.appearance light) => s.followSystem light
  | .app (.configSaved ok f) => s.configSavedMsg ok f
  | .app (.sessionLoaded r ss n) => s.sessionLoadedMsg r ss n
  | .app (.backupsLoaded r items bad) => s.backupsLoadedMsg r items bad
  | .app (.sessionIgnored why) => s.say s!"session file ignored: {why}"
  | .app (.sessionSaved ok f) => s.sessionSavedMsg ok f
  | .app (.webEvent k i u) =>  -- web tabs (id > 0) and the terminal's viewer
    -- a `jump` with no tab is a page jump too
    if i > 0 || k.startsWith "viewer" || k == "jump" then s.webTabEvent k i u else s.webMsg k u
  | .app (.siteServed d u e m) =>  -- the in-process site server
    -- a refused serve of the generated site waits for the trust prompt as its open does
    if u.isNone && e == Trust.refusal .site && s.noVersoBlueprint then
      s.codeSiteTrustRefused ((s.site.pending?.map fun o => { o with serveAsked := false }).getD {})
    else s.siteServedMsg d u e m
  -- Reveal in Blueprint
  | .app (.revealFound n l) => (s.codeSiteRevealFound? n l).getD (s.revealFoundMsg n l)
  | .app (.readyPageFound p) => s.readyPageFoundMsg p  -- Blueprint: Ready to Prove
  | .app (.webDecls id page ds) => s.webDeclsMsg id page ds  -- the web toolbar's Lean
  -- the site against its sources
  | .app (.blueprintChecked why v) => s.bpCheckedMsg why v
  | .app (.docsServed u e bs) => s.docsServedMsg u e bs  -- Help: Documentation
  -- a source link of the manual: IDEiL's own source, read-only
  | .app (.ownSourceFound rel root loc?) => s.ownSourceFoundMsg rel root loc?
  -- Custom Theme re-reads the file
  | .app (.themeRead sp? p) => s.themeReadMsg sp? p
  | .app (.themeOwner k sc sh o) => ThemePreview.ownerMsg s k sc sh o  -- the designer's preview
  | .app (.themePairs k ps) => ThemePreview.pairsMsg s k ps
  | .app (.themeReach k bs) => ThemePreview.reachMsg s k bs
  | .app (.themeRecipe k r o) => s.recipeMsg k r o  -- the designer's recipe
  | .app (.themeWork k w) => s.workMsg k w  -- a heavier edit's work
  | .app (.themeMap k mp sh) =>  -- the preview's decoded probe; a press kept meanwhile is made
    let (s, c) := ThemePreview.mapMsg s k mp sh
    (s.pickPending, c)
  | .app (.themeDepth k ps) => ThemeCheck.depthMsg s k ps  -- the Check page at a reduced depth
  -- a VS Code colour theme imported (shown in the designer's preview) or exported
  | .app (.themeImported p r? e) => s.themeImportedMsg p r? e
  | .app (.themeExported _ m) => s.themeExportedMsg m
  | .app (.themeExportAsk p link) => (s.themeExportAskMsg p link, #[])
  -- the sorry scan's answer
  | .app (.sorriesScanned root hits) => s.sorriesMsg root hits
  | .app (.texMacrosRead root stamp defs?) => s.texMacrosMsg root stamp defs?
  | .app (.declFound n l) => s.declFoundMsg n l  -- a jump's declaration
  | .app (.symbolTarget p pos ro) => s.symbolTargetMsg p pos ro  -- a workspace symbol's column
  -- workspace trust: a check's answer, the prompt's Trust recorded
  | .app (.trustChecked i) =>  -- a finished Library download's check opens the prompt for it
    match s.libraryTrustChecked i with
    | some s => (s, #[.redraw])
    | none => s.trustCheckedMsg i
  | .app (.trustGranted ps ok) => State.libraryAfterGrant ps (s.trustGrantedMsg ps ok)
  | .app (.trustRevoked rs ok) => s.trustRevokedMsg rs ok
  | .app (.restrictedRemembered ps ok) => s.restrictedRememberedMsg ps ok
  | .app (.restrictedForgotten ps ok) => s.restrictedForgottenMsg ps ok
  -- the Library: the catalogue and downloads, a download's progress and end
  | .app (.libraryScanned sc) => s.libraryScannedMsg sc
  | .app (.libraryProgress id ph p) => s.libraryProgressMsg id ph p
  | .app (.libraryDone id op ok msg inst?) => s.libraryDoneMsg id op ok msg inst?
  | .app (.verifyProgress run p) => s.verifyProgressMsg run p
  | .app (.verifyDone run r) => s.verifyDoneMsg run r
  | .app (.autoBlueprintDone r ok m) => s.autoBlueprintDoneMsg r ok m  -- Extract from Code
  | .app (.scaffoldDone _ d m) => s.scaffoldDoneMsg d m  -- Create from Code
  | .app (.scaffoldAsk r d f) => (s.scaffoldAskMsg r d f, #[.redraw])  -- Create from Code
  | .app (.comparatorMigrated r a ok ls) => s.comparatorMigratedMsg r a ok ls  -- the migration
  -- the generated blueprint site
  | .app (.codeSiteDone r ok refused m d sh) => s.codeSiteDoneMsg r ok refused m d sh
  | .app (.codeSiteChecked r verso d stale chs) => s.codeSiteCheckedMsg r verso d stale chs
  | .app (.codeSiteBusy r who) => s.codeSiteBusyMsg r who
  | .app (.codeSiteProgress r l sh) => s.codeSiteProgressMsg r l sh
  | .app (.treeScanned ps) => s.scanArrived ps  -- the workspace scan; a pending Go to File Enter
  | .app (.imageProbed id p info? why) => s.imageProbedMsg id p info? why  -- an image tab's file
  | .app (.imagesChanged cs) => s.imagesChangedMsg cs  -- image files changed on disk
  -- the CAD worker's answers for a CAD view
  | .app (.cadListed p sid n v ss) => s.cadListedMsg p sid n v ss
  | .app (.cadSceneRead p sid n v d sc) => s.cadSceneMsg p sid n v d sc
  | .app (.cadSceneWaits p sid n _ _) => s.cadAnswer p sid n id  -- it asks again
  | .app (.cadPictured p sid n pic) => s.cadPicturedMsg p sid n pic
  | .app (.cadLinked p sid n v d ls) => s.cadLinkedMsg p sid n v d ls
  | .app (.cadLofted p sid n d) => s.cadLoftedMsg p sid n d
  | .app (.cadFeatured p sid n f) => s.cadFeaturedMsg p sid n f
  | .app (.cadStated p sid n v d b) => s.cadStatedMsg p sid n v d b
  | .app (.cadPicked p sid n v d x) => s.cadPickedMsg p sid n v d x
  | .app (.cadEdits p sid n i es) => s.featureEdits p sid n i es
  | .app (.cadFailed p sid n (.edit _ i _) why r) => s.featureRefused p sid n i why r
  | .app (.cadPrinted p sid n i r) => s.cadPrintedMsg p sid n i r
  | .app (.cadSketched p sid n d) =>
    let (s, c) := s.cadSketchedMsg p sid n d
    let (s, c') := (s.sketchShown p).sketchKeep p
    (s, c ++ c')
  | .app (.cadDragged p sid n v d i xs note) =>
    let before := (s.cadPane? p).map (·.sketch.dragged)
    let (s, c) := s.cadDraggedMsg p sid n v d i xs note
    if before == (s.cadPane? p).map (·.sketch.dragged) then (s, c) else
    let (s, c') := s.sketchFollow p
    (s, c ++ c')
  | .app (.cadFailed p sid n a why r) =>
    let before := (s.cadPane? p).map (·.sketch.dragged)
    let (s, c) := s.cadFailedMsg p sid n a why r
    if !(a matches .drag ..) || before == (s.cadPane? p).map (·.sketch.dragged) then (s, c) else
    let (s, c') := s.sketchFollow p
    (s, c ++ c')
  | .app m =>
    -- a large file's syntactic outline, from its task
    match m with
    | .leanOutline p g j ss =>
      (RunChrome.outlineAnswer s p g j ss,
        releaseOutlines s fun d => d.symbolsSynJob.any (·.1 == j))
    -- the lexer's catch-up; a large file's merged outline
    | .lexAhead p a => RunLexAhead.answer s p a
    | .outlineMerge p _ j ss =>
      (s.outlineMergeAnswer p j ss, releaseOutlines s fun d => d.outlineMerge? == some j)
    | .findBatch id hits upTo done capped cut => (s.findBatch id hits upTo done capped cut, #[])
    | _ =>
    -- a pending Revert hunk's HEAD text, the tree operations' answers
    match s.hunkTreeMsg m with
    | some r => r
    | none =>
    match s.searchMsg m with  -- search / replace answers (stale ids dropped)
    | some r => r
    | none =>
    match s.diffMsg m with  -- HEAD text and file text for diff tabs
    | some r => r
    | none =>
    match s.gitMsg m with  -- git status / diff / commit answers (stale ids dropped)
    | some r => r
    | none =>
    match s.termMsg m with  -- shell output, spawn and exit
    | some r => r
    | none =>
    match s.scratchMsg m with  -- the scratchpad history file
    | some r => r
    | none =>
    match s.workspaceMsg m with  -- dialog answers, the path prompt's listings
    | some r => r
    | none => s.appMsg m  -- directory listings, workspace scan
  | .focus gained => (if gained then s.wantInputs else s, #[])

/-- The reducer on events (`updateCore`), plus `Cmd.setTitle` whenever the title
(`IDEiL - name*`: active tab, dirty mark) changed. A wheel event reaches the wheel's classifier
first (`WheelState.accept`). A save among the commands asks for every input of the followed tab's
check to be looked at again (`State.wantInputs`). -/
def update (s : State) (e : Event) : State × Array Cmd :=
  -- the wheel classifier sees each OS event once, before any surface takes it
  let s := match e with | .mouse m => { s with wheel := s.wheel.accept m } | _ => s
  -- with smooth scrolling on, the eases (`RunSmooth`); otherwise the reducer itself
  let (s', cmds) := s.smoothStep (fun s e => s.updateCore e) e
  -- a question about unsaved work stays about the same tab
  let s' := s'.settleQuestion s
  -- a visible sidebar lists its root
  let (s', cmds) := let (s'', c) := s'.treeKick; (s'', cmds ++ c)
  let (s', cmds) := let (s'', c) := s'.gitKick e cmds; (s'', cmds ++ c)
  -- a save asks for every input of the followed tab's check to be looked at again
  let s' := if cmds.any (fun | .save | .saveAs .. | .saveAll => true | _ => false) then
    s'.wantInputs else s'
  let (s', cmds) := let (s'', c) := s'.comparatorKick; (s'', cmds ++ c)
  -- re-scan on save / F5
  let (s', cmds) := let (s'', c) := s'.sorriesKick e cmds; (s'', cmds ++ c)
  let s' := s'.codeActionsKick e cmds  -- edit generation, debounced code-action requests
  -- the outline's symbols, once per text version
  let (s', cmds) := let (s'', c) := RunChrome.kick s'; (s'', cmds ++ c)
  -- the find bar's search of a large document, in a task
  let (s', cmds) := let (s'', c) := s'.findKick; (s'', cmds ++ c)
  -- Markdown previews follow their source (300 ms) and the width
  let s' := s'.refreshPreviews
  -- the CAD layout keeps its columns in order; the session of a folder can ask for it
  let (s', cmds) := if e matches .app (.sessionLoaded ..) then (s', cmds) else
    let (s'', c) := s'.wantedCadLayout; (s'', cmds ++ c)
  let (s', cmds) := let (s'', c) := s'.arrangeCad; (s'', cmds ++ c)
  let (s', cmds) := let (s'', c) := s'.infoOnText; (s'', cmds ++ c)
  -- CAD views take their document's text (300 ms after an edit) under their next version
  let s' := if cmds.any (· matches .restartEngine) then
      s'.allDocs.foldl (fun t d => match d.kind.cadSrc? with
        | some src => t.modifyCad src (·.again)
        | none => t) s'
    else s'
  let s' := s'.refreshCadViews RunSketch.elsewhereText
  -- the selection of a CAD view follows its scene, its links and the cursor in its source
  let s' := s'.cadFollow
  -- the rows of the CAD layout follow the features, and the row and the picture one another
  let s' := s'.treeFollow
  -- a command that waited for the features, the picture and an open form after a change of the text
  let (s', cmds) := let (s'', c) := s'.partFollow Command.run s e; (s'', cmds ++ c)
  -- the preview of a form, in the picture
  let (s', cmds) := let (s'', c) := s'.trialFollow; (s'', cmds ++ c)
  -- the form of an operation: its picks marked in the picture, its keys, its place in view
  let (s', cmds) := let (s'', c) := s'.formFollow s; (s'', cmds ++ c)
  let (s', cmds) := let (s'', c) := s'.termSync; (s'', cmds ++ c)  -- pty follows the panel
  -- closed web tabs leave `webTabs` (the GUI closes their views)
  let s' := s'.pruneWebTabs
  -- a blueprint open after its build
  let (s', cmds) := let (s'', c) := s'.siteKick; (s'', cmds ++ c)
  -- the generated blueprint site: a Verso blueprint or not, stale after a Lake build
  let (s', cmds) := let (s'', c) := s'.codeSiteKick e cmds; (s'', cmds ++ c)
  -- workspace trust: a new root or Lean file is checked; the prompt when nothing else is up
  let (s', cmds) := let (s'', c) := s'.trustKick; (s'', cmds ++ c)
  -- the project's TeX macros: a new root, its trust known, a save, the focus back
  let (s', cmds) := let (s'', c) := s'.texMacrosKick e cmds; (s'', cmds ++ c)
  -- build end, rebuild on save, page loads
  let (s', cmds) := let (s'', c) := s'.bpKick e cmds; (s'', cmds ++ c)
  let (s', cmds) := let (s'', c) := s'.configKick (cmds.any (· matches .quit)); (s'', c ++ cmds)
  let (s', cmds) := let (s'', c) := s'.sessionKick (cmds.any (· matches .quit)); (s'', c ++ cmds)
  -- the theme designer's preview: nothing unless the designer is the active tab
  let (s', cmds) := let (s'', c) := ThemePreview.kick s'; (s'', cmds ++ c)
  -- the designer's Check page: its report, the colour depth's job and view
  let (s', cmds) := let (s'', c) := ThemeCheck.kick s'; (s'', cmds ++ c)
  -- a CAD result in the message line goes with the tab, the text and the check that it is of
  let s' := s'.settleQuote
  -- the words of an open row that its header has no room for, below it
  let s' := s'.fitResults
  -- a caret that left the header of its row is in the code
  let s' := s'.settleHeader
  -- a row that an undo opened, and the light on the rows that it changed
  let s' := s'.settleRestored s <| match e with
    | .key .. | .app (.command _) | .app (.openOperation _) => true
    | .mouse m => m.kind == .press
    | _ => false
  -- a selection of closed rows that are not all on screen says so
  let s' := s'.noteSelection s
  -- the recent messages stay for Notifications: Show Recent Messages after the line is cleared
  let s' := s'.noteRecentMessage
  -- a dialog's list says when it scrolls (the window's size can change it)
  let s' := s'.fitListHint
  if s'.title != s.title then (s', cmds.push (.setTitle s'.title)) else (s', cmds)

/-- The step after a batch of events went through `update`. Both shells call it one time for each
batch, after the tick and events of the batch. It advances the eases of smooth scroll to the tick of
the batch (`State.easeFrame`), so that a press in the batch met the drawn state. The value is `s`
itself when no ease is due. -/
def afterEvents (s : State) : State × Array Cmd :=
  if s.smooth.due.isNone then (s, #[]) else
  let (s', cmds) := s.easeFrame (fun s e => s.updateCore e)
  if s'.title != s.title then (s', cmds.push (.setTitle s'.title)) else (s', cmds)

end State

export State (update updateKey)

end Ideil.UI
