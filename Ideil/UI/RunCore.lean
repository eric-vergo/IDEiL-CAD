/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Reduce
import Ideil.UI.KeyMap
import Ideil.UI.EngineWorkers

/-!
# Core command handlers

`RunCore.handle c s` runs the basic commands:

* save, quit, undo and redo, and the clipboard;
* build and restart;
* the tabs, the goals pane and the sidebar width;
* the focus cycle, the recovery copy, the error lens and the math preview;
* the quick-pick boxes (palette, Go to Line, Quick Open, outline).

It is the last handler that `Command.run` (`Ideil/UI/Run.lean`) asks. Thus a command family that
overrides one of these commands comes before it in `Command.handlers`.

## Main definitions

* `RunCore.handle`: the dispatcher.
* `State.openQuickPick`, `State.withInputRow`: open a quick-pick box, and give an input prompt its
  accept row (many families use them).
* `State.toggleInfoview`, `State.sidebarWidthBy`, `State.deleteWord`: the core commands with more
  than one line of logic.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- How long ago `ms` milliseconds were, in words. -/
private def ago (ms : Nat) : String :=
  if ms < 60000 then "less than a minute ago"
  else if ms < 3600000 then s!"{ms / 60000} min ago"
  else s!"{ms / 3600000} h ago"

/-- Notifications: Show Recent Messages. It shows the recent messages in a dialog with a Close
button (`State.recentMessages`, with the message on the line among them). The newest comes first.
Each message is whole, with a blank line between messages. A message that quotes a CAD result has
before it how long ago it was first on the line.

* In the GUI, each message is one body line, which the dialog wraps to its width.
* In the terminal, each message is wrapped here to the width of the dialog (at most 76 columns). A
  body taller than the terminal scrolls with Page Up, Page Down and the wheel
  (`Dialog.cellScrollMax`). -/
def showRecentMessages (s : State) : State × Array Cmd :=
  let noted := s.noteRecentMessage
  -- A CAD result in the list can be of a text or an import that is gone: it says how old it is.
  let ms := (noted.recentMessages.mapIdx fun i m =>
    if !quotesCadResult m then m else
      s!"Shown {ago (s.nowMs - noted.recentTimes[i]?.getD s.nowMs)}: {m}").reverse
  if ms.isEmpty then s.say "No message has been shown yet" else
  let w := max 20 (min 76 (s.cols - min s.cols 6))
  let one (m : String) : Array String :=
    if s.isGui then #[Ideil.Core.Text.oneLine m] else
      (wrapItems w ' ' (· == ' ') (Ideil.Core.Text.oneLine m).toList (indent := 0)).map
        String.ofList
  let body := ms.foldl (fun b m => (if b.isEmpty then b else b.push "") ++ one m) #[]
  (s.openDialog { title := "Recent Messages", body, buttons := #[("Close", .cancel)] }, #[])

/-- Quick-open items for the open documents: the tab name (with `*` when dirty) and the path. -/
def openFileItems (s : State) : Array PickItem :=
  s.docs.zipIdx.map fun (d, i) =>
    { label := d.tabName ++ (if d.doc.dirty then "*" else ""), detail := d.doc.displayName,
      action := .tab i }

/-- `s` with a quick pick open in `mode` on `query`. `quickOpen` lets the prefix of Ctrl-P switch
the mode. Go to Line and Quick Open show a preview of their target as the selection moves. -/
def openQuickPick (s : State) (mode : QuickPick.Mode) (quickOpen : Bool := false)
    (query : String := "") : State :=
  let preview := match mode with | .line => true | _ => quickOpen
  let q : QuickPickState := {
    -- A pre-filled input prompt (rename) starts with its text selected, so typing replaces it;
    -- in the GUI the palette shows the GUI's keys and its own commands
    selectAll := (match mode with | .input _ _ => !query.isEmpty | _ => false), gui := s.isGui,
    mode, quickOpen, query, files := s.openFileItems, lineCount := s.buf.lineCount,
    curLine := s.buf.cur.line, previewOrigin? := if preview then some s.buf.cur else none,
    mru := s.commandMru }
  { s with overlay := some (.quickPick q.refresh), mode := .normal, chord? := none }

/-- `s` with the open `.input` prompt given its clickable accept row `label` (`[Search]`,
`[Replace]`, `[Rename]`, `[Commit]`, `[Save]`). A press on it accepts the query as Enter does
(`QuickPickState.inputRow?`), as the `[Create]` and `[Rename]` rows of the Explorer prompts do. If
no quick pick is open, `s` does not change. -/
def withInputRow (s : State) (label : String) : State :=
  match s.overlay with
  | some (.quickPick q) =>
    { s with overlay := some (.quickPick { q with inputRow? := some label }.refresh) }
  | _ => s

/-- Shows or hides the goals pane (F9). The status line tells why a shown pane is not visible: the
tab kind hides it, or the window or the split leaves no room. The choice sets the automatic show to
off. -/
def toggleInfoview (s : State) : State × Array Cmd :=
  let s' := s.setShowGoals !s.showGoals
  let message := if s'.showGoals && s.cur.kind == .themeEditor then
    "The infoview is hidden on the Color Theme tab (it shows again on file tabs)"
    else if s'.showGoals && s.cur.kind == .welcome then
    "The infoview is hidden on the Welcome tab (it shows again on file tabs)"
    else if s'.showGoals && s.cur.kind.isDiff then
    "The infoview is hidden on diff tabs (it shows again on file tabs)"
    else if s'.showGoals && !s'.goalsVisible && s'.isSplit && Layout.infoFits s'.prefs s.cols then
    -- the infoview yields to the split; it shows once both fit
    s!"The infoview does not fit beside the split (needs \
      {Layout.splitMinCols + s'.prefs.infoWidth} editor columns); \
      Join Editors or widen the window"
    else if s'.showGoals && !s'.goalsVisible then
    s!"Goals pane needs a window at least {s'.goalsMinCols} columns wide (now {s.cols})"
    else ""
  -- a user's choice: from then on the infoview does not open or close by itself
  ({ s' with message, infoAuto := false }, #[.redraw])

/-- Changes the sidebar width by `d` columns (never below the minimum). When the sidebar is hidden,
Ctrl-Shift-Left and Ctrl-Shift-Right keep their word selection (`word`) instead. -/
def sidebarWidthBy (s : State) (d : Int) (word : Buffer → Buffer) : State × Array Cmd :=
  if (layout s).sidebar.w == 0 then
    if s.focus == .editor then s.moveSel true word else (s, #[])
  else
    -- the GUI's minimum is VS Code's 170 points, in cells of the current font
    let lo :=
      match s.pxGeom with
      | some g => Layout.minSidebarCellsFor g.cellW | none => Layout.minSidebarWidth
    let w := max lo (Int.toNat (Int.ofNat s.prefs.sidebarWidth + d))
    ({ s with prefs := { s.prefs with sidebarWidth := w } }, #[.redraw])

/-- Deletes from the cursor to the word boundary that `f` gives (Alt-Backspace, Alt-D), or deletes
the selection. -/
def deleteWord (s : State) (f : Buffer → Buffer) : State × Array Cmd :=
  s.editDelete fun b => b.deleteRange (f b).cur b.cur

/-- True if a quit asks first. This occurs in these cases:

* a command runs in the terminal panel;
* there are unsaved buffers, and no copies are kept (`backupsOn` off) or the setting
  `askToSaveOnQuit` is on;
* the quit will lose the input of the Scratchpad (`scratchUnkept`: copies are off, or IDEiL cannot
  write them now). -/
def quitAsks (s : State) : Bool :=
  (s.term.busy && s.term.alive) || s.scratchUnkept ||
    (s.anyDirty && (!s.backupsOn || s.configSaved.askToSaveOnQuit.getD false))

/-- The quit command (`Command.quit`, the menu, the key). It asks first when `quitAsks`, and records
what its dialog names (`quitNamedNow`, in `quitNamed`). Otherwise it quits, and keeps the copies of
the unsaved buffers when copies are kept (the empty record). -/
def quitCommand (s : State) : State × Array Cmd :=
  -- the unsaved buffers are kept for the next start: a dialog (for the terminal's command) only
  -- names that command, and its Quit keeps them
  let keeps := s.backupsOn && !s.configSaved.askToSaveOnQuit.getD false
  let s := { s with quitUncopiedAsked := false, quitRemoveTold := false }
  if s.quitAsks then
    ({ s with mode := .confirmQuit, message := s.quitPromptFor (unsaved := !keeps),
              quitKeeps := keeps, quitNamed := s.quitNamedNow (unsaved := !keeps) }.openDialog
      (s.quitDialog (unsaved := !keeps)), #[])
  else ({ s with quitKeeps := s.backupsOn, quitNamed := {} }, #[.quit])

/-- The quit found unsaved items that the open record (`quitNamed`) does not name and whose text is
in no current recovery copy (`missing`, from `QuitRule.mustName` in the shell). IDEiL does not
quit, and asks about those items, as VS Code does when a backup fails at quit. The dialog lists
every one of them on a line of its own, with why it has no copy (`QuitRule.listed`: the input of
the Scratchpad first), and the record then names them too (`QuitRule.Named.union`), so the answer
acts on exactly what the dialogs showed.

When the only such item is the Scratchpad's input, Save All cannot save it: the dialog is
`inputOnlyDialog` (`[Quit] [Cancel]`). Else it has the `[Save All] [Discard] [Cancel]` of the quit
dialog:

* Save All (or Ctrl-S) saves each unsaved tab, then quits when each save succeeded (else IDEiL
  stays open, and the message names the files not saved). The quit after it checks again, so an
  input that has no copy is asked about alone.
* Discard quits. It discards the changes of what the record names, and keeps the copies of
  everything else. No quit key answers the dialog.
* Cancel stays open. -/
def uncopiedQuit (s : State) (missing : Array QuitRule.Entry) : State :=
  let missing := QuitRule.listed missing
  let names := missing.map (·.name)
  let s := { s with mode := .confirmQuit, quitKeeps := s.quitNamed.isEmpty,
                    quitUncopiedAsked := true, quitNamed := s.quitNamed.union missing }
  if missing.all (·.item == .input) then
    let why := (missing[0]?.map (·.why)).getD s.scratchUnkeptWhy
    { s with message := s.inputOnlyPrompt }.openDialog (State.inputOnlyDialog why)
  else
  let lead := "No recovery copy could be written for"
  let body := match missing with
    | #[e] => State.listLines lead #[e.name] ++ #[s!"{e.name}: {e.why}."]
    | _ => State.listLines lead (missing.map fun e => s!"{e.name}: {e.why}")
  let prompt := s!"No recovery copy of {State.namesInLine names}. {s.quitKeysText}"
  { s with message := prompt }.openDialog
    (({ title := "Quit", body := body ++ #["Your changes will be lost if you don't save them."],
        buttons := #[("Save All", .saveAll), ("Discard", .discard), ("Cancel", .cancel)],
        keys := #[(.ctrl 's', 0)] } : Dialog).withListLead 0 missing.size)

/-- The quit could not remove the recovery copies of `names` (a folder that cannot be changed, a
disk error), so it tells the user before it ends, listing each one on a line of its own. With
`recorded`, IDEiL wrote a marker beside the recovery folder that makes the next start skip those
copies; else nothing could be written, and the next start restores them. `[Quit] [Cancel]`: Enter
on Quit ends IDEiL; no quit key answers the dialog. -/
def removeFailedQuit (s : State) (names : Array String) (recorded : Bool) : State :=
  let next := if recorded then "The next start does not restore them."
    else "The next start restores them, because IDEiL could not record this."
  let lead := "IDEiL could not remove the recovery copies of"
  { s with mode := .confirmQuit, quitRemoveTold := true,
           message := s!"Recovery copies not removed: {State.namesInLine names}. {next} \
             Enter quits, Esc cancels" }.openDialog
    (({ title := "Quit", body := State.listLines lead names ++ #[next],
        buttons := #[("Quit", .discard), ("Cancel", .cancel)] } : Dialog).withListLead 0
      names.size)

end State

namespace RunCore

/-- The state change and effects of the core commands, or `none` for a command that this handler
does not handle. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .save => some (if s.readOnly then s.say State.readOnlyMessage else (s, #[.save]))
  | .saveAll => some (s, #[.saveAll])
  | .quit => some s.quitCommand  -- asks first only when `quitAsks` (`Ideil/UI/RunBackup.lean`)
  | .undo => some s.doUndo
  | .redo => some s.doRedo
  | .redraw => some (s, #[.redraw])
  -- the root's and the file's trust asked again with the restart: a folder that is no longer
  -- trusted (replaced by a link to another) shows the banner and its prompt, as at a fresh open
  | .restartEngine =>
    let t := s.trust
    let again : Array Cmd := if !t.enabled then #[] else
      (if t.rootAsked.isEmpty then #[] else #[.io (.checkTrust t.rootAsked false)]) ++
      (if t.docAsked.isEmpty then #[] else #[.io (.checkTrust t.docAsked true t.docAt)])
    -- the marks beside the declarations are the run's that ends here: none stays for the next
    let s := s.modifyDoc fun d => { d with declStatus := none, declFresh := none }
    let s := { s with trust := { t with quiet := false } }
    some (s.withMessage "Restarting engine", #[.restartEngine] ++ again)
  | .showEngineWorkers => some (s.withMessage (EngineWorkers.message s), #[])
  | .showRecentMessages => some s.showRecentMessages
  | .build => some (s.withMessage "Building (lake build)", #[.build])
  | .cut => some (s.copySel true)
  | .copy => some (s.copySel false)
  | .paste =>
    some (if s.readOnly then s.say State.readOnlyMessage else (s, #[.requestPaste]))
  | .selectAll => some (s.selectAll, #[])
  | .gotoLine => some (s.openQuickPick .line, #[])
  | .palette => some (s.openQuickPick .commands, #[])
  | .quickOpen => some (s.openQuickPick .files true, #[])
  | .outline => some (s.openQuickPick .files true "@", #[])
  | .help => some ({ s with mode := .help, helpScroll := 0, helpSub := 0, overlay := none }, #[])
  | .wordLeft => some (s.move (·.wordLeft))
  | .wordRight => some (s.move (·.wordRight))
  | .deleteWordLeft => some (s.deleteWord (·.wordLeft))
  | .deleteWordRight => some (s.deleteWord (·.wordRight))
  | .toggleSidebar => some s.toggleSidebar
  | .focusNext | .focusPrev =>  -- a change of editor group tells the engine
    let s' := s.cycleFocus (c == .focusNext)
    some (s', if s'.activeGroup != s.activeGroup then #[.docSwitched] else #[])
  | .toggleInfoview => some s.toggleInfoview
  | .closeTab => some (s.closeTab s.active)
  | .nextTab => some s.nextTab
  | .prevTab => some s.prevTab
  | .sidebarNarrower => some (s.sidebarWidthBy (-2) (·.wordLeft))
  | .sidebarWider => some (s.sidebarWidthBy 2 (·.wordRight))
  -- the shell reads the file's recovery copy and answers `AppMsg.recoveryLoaded`
  | .restoreRecovery =>
    some (if s.readOnly || s.doc.path.toString.isEmpty then
        s.say "No recovery copy for this tab"
      else (s.withMessage "Reading the recovery copy…", #[.io (.readRecovery s.doc.path)]))
  | .toggleErrorLens =>
    let msg := if s.errorLens then "Error lens off" else "Error lens on"
    some ({ s with errorLens := !s.errorLens, message := msg }, #[.redraw])
  | .toggleMathPreview =>
    let on := !s.mathPreview
    let msg := if on then
      "Math preview on: TeX in comments, Markdown and Verso text is shown rendered \
        while the caret is outside it"
      else "Math preview off"
    -- the user's choice is saved, even when `IDEIL_MATH_PREVIEW` set this run's value
    some ({ s with mathPreview := on, mathOverride := false, message := msg }, #[.redraw])
  -- the eases in progress end at their targets when it goes off (`State.smoothStep`)
  | .toggleSmoothScrolling =>
    let on := !s.smoothScroll
    let msg := if on then
      "Smooth scrolling on: a mouse-wheel notch, Page Up / Page Down and jumps in the editor \
        ease to their target"
      else "Smooth scrolling off"
    some ({ s with smoothScroll := on, message := msg }, #[.redraw])
  | _ => none

end RunCore

end Ideil.UI
