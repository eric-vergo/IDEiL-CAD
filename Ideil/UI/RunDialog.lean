/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadPrint
import Ideil.UI.RunCadExport
import Ideil.UI.RunSearch
import Ideil.UI.PxDialog  -- `scrollMax`: how far a tall dialog's body scrolls
import Ideil.UI.PxDialog
import Ideil.UI.Search
import Ideil.UI.RunTerminal  -- `termPaste`: the answer to the terminal's paste question

/-!
# Dialogs, the key reference and the popups by mouse

The reducer side of `Ideil/UI/Dialog.lean`. `dialogKey` and `dialogMouse` run the buttons of the
open `Overlay.prompt` (`dialogRun`). They are hooked in `Update.keyEvent` and `updateCore` before
the `mode == .normal` checks. Thus a dialog takes each key and each mouse event when it is open.

Each dialog keeps the keys of its message-line prompt through `Dialog.keys` (Ctrl-Q, Ctrl-S,
Ctrl-W). The message line also shows the prompt text, because the pty tests and the TUI read it.

This module also has `helpMouse` (the `[×]` of the key reference, the wheel, and a press outside
that closes it). It also has the pointer helpers that `shapeAt` of the GUI uses (`overlayPointer?`).
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- Closes the dialog. The overlay, the mode and the prompt of the message line go away. -/
def dialogClose (s : State) : State :=
  { s with overlay := none, mode := .normal, message := "" }

/-- Runs `a` on the open dialog (`run` is `Command.run`, passed in as the menu does). -/
def dialogRun (run : Command → State → State × Array Cmd) (s : State) (a : DialogAction) :
    State × Array Cmd :=
  let mode := s.mode
  let s0 := s.dialogClose
  match a with
  | .cancel =>
    -- an overwrite dialog's Cancel disarms the second Ctrl-S; a replace one goes idle
    -- (the file of a save is the text beside the picture when that has the focus)
    let s0 := s0.fileDone (s0.fileView.setOverwriteArmed false).clearCloseAfterSave
    let s0 :=
      match s.search.phase with
      | .confirm => s0.setSearch fun st => { st with phase := .idle } | _ => s0
    -- a paste that waited for the terminal's question is dropped
    let s0 := if s0.term.pastePending?.isSome then
      s0.setTerm { s0.term with pastePending? := none } else s0
    -- Verify This Build's Cancel (or Esc) ends the running check (`RunVerify`)
    if s.verify.active && (s.dialog?.map (·.title)) == some VerifyBuild.title then
      ({ s0 with verify := { s0.verify with active := false } }.withMessage
        "Verify This Build: cancelled", #[.io (.verifyCancel s.verify.run)])
    else (s0, #[])
  -- the quit question's Save All saves, then quits when every save succeeded (as VS Code does)
  | .saveAll => (s0, if mode matches .confirmQuit then #[Cmd.saveAll, Cmd.quitIfSaved]
      else #[Cmd.saveAll])
  | .discard =>
    match mode with
    | .confirmClose i => s0.closeTabNow i
    -- the quit prompt's state stays (the app ends)
    | _ => ({ s with overlay := none }, #[Cmd.quit])
  | .save =>
    match mode with
    | .confirmClose i =>
      let (s1, c) := s0.switchTab i
      if s1.readOnly then (s1.withMessage State.readOnlyMessage, c) else
      -- the dialog is titled Close Tab: the tab closes once the save completed
      -- (`State.closeAfterSaved` on the shell's save answer)
      (s1.modifyDoc fun d => { d with closeAfterSave := true }, c.push .save)
    | _ => (s0, #[.save])
  | .overwrite => (s0.fileDone (s0.fileView.setOverwriteArmed true), #[.save])
  | .saveAsReplace p found => (s0, #[.saveAs p (.ofFound found)])
  -- the revert keeps the tab
  | .revert =>
    let t := (s0.fileView.setOverwriteArmed false).clearCloseAfterSave
    (s0.fileDone t, #[.checkDisk false true])
  | .replaceAll token => s.doReplace token
  | .run c => run c s0
  -- the shell deletes, `treeMsg` answers
  -- the shell removes the records, `trustRevokedMsg` answers
  | .revokeTrust rs => (s0.withMessage "Stopping trust…", #[.io (.revokeTrust rs)])
  -- the shell writes the remembered choice, `restrictedRememberedMsg` answers
  | .stayRestricted ps =>
    ({ s0 with trust := { s0.trust with prompting := #[] } }, #[.io (.rememberRestricted ps)])
  | .forgetRestricted ps =>
    ({ s0 with trust := { s0.trust with prompting := #[] } }, #[.io (.forgetRestricted ps)])
  | .deletePath p toTrash =>
    (s0.withMessage s!"Deleting {p.fileName.getD p.toString}…", #[.io (.deletePath p toTrash)])
  | .exportTheme p => (s0.withMessage "Exporting theme…", #[.io (.exportTheme s0.themeSpec p true)])
  | .exportStep src p found => s0.startStep src p (.ofFound found)
  | .printSave src serial found => s0.savePrint src serial (found.map .ofFound)
  | .createBlueprint r f =>
    (s0.withMessage "Creating a blueprint from the project's code…", #[.io (.scaffold r (some f))])
  | .migrateComparator r =>
    (s0.withMessage "Moving the Comparator challenge into Comparator/Main/…",
      #[.io (.comparatorMigrate r true)])
  -- the terminal's paste question: a paste with Do not ask me again ticked sets `never`, as VS
  -- Code does (`confirmed && checkboxChecked`)
  | .terminalPaste oneLine =>
    let s0 := if (s.dialog?.any (·.checked)) then { s0 with pasteWarning := .never } else s0
    s0.termPaste oneLine

/-- The line a dialog's list (`Dialog.listLead`) gets when the list does not fit (`Dialog.hint`):
how to see the rest with Page Down. The GUI also names the wheel. -/
def listHint (gui : Bool) : String :=
  if gui then "Scroll with Page Down or the wheel." else "The list scrolls: Page Down."

/-- The open dialog with `listHint` as its `Dialog.hint` when it lists items (`Dialog.listLead`)
and its body does not fit the box (`PxDialog.scrollMax` in the GUI, `Dialog.cellScrollMax` in the
terminal), else with no hint. The lead line already says how many items there are
(`State.listLines`), so a list that cannot show every item at once says that it scrolls, on a line
of its own above the buttons that no scroll moves and that the box makes room for. The work is that
of one layout of the dialog; nothing changes without a dialog that lists items. -/
def fitListHint (s : State) : State :=
  match s.dialog? with
  | some d =>
    if d.listLead.isNone then s else
    let gui := s.pxGeom.isSome
    let bare := { d with hint := "" }
    let over : Bool :=
      if gui then PxDialog.scrollMax (s.openDialog bare) > 0
      else bare.cellScrollMax s.cols s.rows > 0
    let h := if over then listHint gui else ""
    if d.hint == h then s else s.openDialog { d with hint := h }
  | none => s

/-- The keys when a dialog is open. The dialog is modal, so it takes all other keys.

* Left, Right and Tab (Shift-Tab) move the selection, over the buttons and then the check box.
* Enter runs the selected button, and Esc runs the cancel button. Enter and Space on the check box
  tick or clear it (`Dialog.toggleCheck`).
* The dialog's own keys run their buttons.
* Page Up and Page Down scroll by the visible body lines. The GUI counts wrapped lines.
* In a terminal too small to show a dialog's list or its buttons (`Dialog.tooSmall`), Enter and
  Esc cancel and every other key does nothing (`Dialog.offered`).
-/
def dialogKey (run : Command → State → State × Array Cmd) (s : State) (d : Dialog) (k : Key)
    (m : Mods) : State × Array Cmd :=
  -- a terminal too small to show the list offers Cancel alone (`Dialog.offered`)
  if !s.isGui && d.tooSmall s.cols s.rows then
    match k with
    | .enter | .esc | .char ' ' => s.dialogRun run .cancel
    | _ => (s, #[])
  else
  let put (d : Dialog) : State × Array Cmd := (s.openDialog d, #[])
  match d.keyButton? k with
  | some i => s.dialogRun run ((d.buttons[i]?.map (·.2)).getD .cancel)
  | none =>
  match k with
  | .left | .up => put (d.moveSel (-1))
  | .right | .down => put (d.moveSel 1)
  | .tab => put (d.moveSel (if m.shift then -1 else 1))
  | .pageDown | .pageUp =>
    if s.isGui then
      -- Use the same layout for the page and its limits. After a resize, start where we draw.
      match PxDialog.geo? s with
      | none => (s, #[])
      | some g =>
        let mx := g.lines.size - g.shown
        let top := if k == .pageDown then min mx (g.top + g.shown) else g.top - g.shown
        put { d with scroll := top }
    else
    let mx := d.cellScrollMax s.cols s.rows
    let page := max 1 (d.bodyRows (d.rect s.cols s.rows))
    let t := if k == .pageDown then min mx (d.scroll + page) else d.scroll - min d.scroll page
    put { d with scroll := t }
  | .enter | .char ' ' => if d.onCheck then put d.toggleCheck else s.dialogRun run d.selected
  | .esc => s.dialogRun run .cancel
  | _ => (s, #[])

/-- The mouse when a dialog is open:

* A left press on a button runs it, and one on the check box (`Dialog.checkAt`) ticks or clears it.
* The wheel scrolls a body taller than the box by its lines (`PxDialog.scrollMax` in the GUI,
  `Dialog.cellScrollMax` in the terminal).
* Motion inside moves the selection to the button under the pointer.

The dialog takes all other events. The exception is a press on the `×` of the tab that a close
dialog is about, which closes it. -/
def dialogMouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) :=
  match s.dialog? with
  | none => none
  | some d0 =>
    -- the buttons as offered: Cancel alone in a terminal too small to show the list
    let d := if s.isGui then d0 else d0.offered s.cols s.rows
    let small := !s.isGui && d0.tooSmall s.cols s.rows
    let rc := d.rect s.cols s.rows
    match m.kind with
    | .press =>
      if m.button != .left then some (s, #[]) else
      match d.buttonAt rc m.col m.row with
      | some i => some (s.dialogRun run ((d.buttons[i]?.map (·.2)).getD .cancel))
      | none =>
        if d.checkAt rc m.col m.row then some (s.openDialog d0.toggleCheck, #[]) else
        if let .confirmClose i := s.mode then
          let l := layout s
          if l.tabBar.contains m.col m.row && s.tabAt l.tabBar.x m.col == some (i, true) then
            some (s.dialogClose.closeTabNow i)
          else some (s, #[])
        else some (s, #[])
    | .drag =>
      match d.buttonAt rc m.col m.row with
      | some i => if small then some (s, #[]) else some (s.openDialog { d0 with sel := i }, #[])
      | none => some (s, #[])
    | .wheelUp | .wheelDown =>
      let mx := if s.pxGeom.isSome then PxDialog.scrollMax s else d.cellScrollMax s.cols s.rows
      if mx == 0 || small then some (s, #[]) else
      let (n, s) := s.wheelRows .dialog m (s.wheelUnit (some PxDialog.lineH))
      some (s.openDialog { d0 with scroll := wheelTo (min d0.scroll mx) n mx }, #[])
    | _ => some (s, #[])

/-- The GUI pointer over a dialog: a hand on its buttons, and the default in other places. The value
is `none` without a dialog. -/
def dialogPointer? (s : State) (col row : Nat) : Option Bool :=
  s.dialog?.map fun d =>
    let d := if s.isGui then d else d.offered s.cols s.rows
    (d.buttonAt (d.rect s.cols s.rows) col row).isSome

/-- The key reference by mouse (`Mode.help`). A left press on `[×]` or outside the box closes it.
The wheel scrolls it (by points with pixel chrome, `State.helpSub`). The reference takes all other
events. -/
def helpMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .help then none else
  match m.kind with
  | .press =>
    if m.button != .left then some (s, #[]) else
    -- `[×]` or outside the box closes; inside, the press is swallowed
    if (VM.CellHit.CellMap.of s).targetAt? m.col m.row == some (.help .box) then some (s, #[])
    else some ({ s with mode := .normal, helpScroll := 0, helpSub := 0 }, #[])
  | .wheelUp | .wheelDown =>
    match (layout s).px with
    | some p =>
      -- the pixel page by points over its 22 point rows (VS Code's Keyboard Shortcuts list
      -- scrolls by pixels), its last row ending at the view's bottom
      let (d, s) := s.wheelRows .help m Wheel.unitsPerPt
      let (mx, mxSub) := VM.Help.pxMax p VM.Help.guiRows.size
      let (t, sub) := RowScroll.move (fun _ => Wheel.helpRowPt) mx s.helpScroll s.helpSub d mxSub
      some ({ s with helpScroll := t, helpSub := sub }, #[])
    | none =>
    let (d, s) := s.wheelRows .help m (s.wheelUnit (some Wheel.helpRowPt))
    let mx := KeyMap.helpMaxScroll s.rows s.isGui
    some ({ s with helpScroll := wheelTo s.helpScroll d mx }, #[])
  | _ => some (s, #[])

/-- The GUI pointer over the key reference: `some true` (a hand) on `[×]`. It is `none` when the key
reference is not shown. -/
def helpPointer? (s : State) (col row : Nat) : Option Bool :=
  if s.mode != .help then none else
  some ((VM.CellHit.CellMap.of s).targetAt? col row == some (.help .close))

/-- The pointer rule for `IdeilGui.Loop.shapeAt` over the dialog, the key reference, the popups and
the buttons of the find bar. `some true` is a hand, and `none` means that none of them is under the
pointer. -/
def overlayPointer? (s : State) (col row : Nat) : Option Bool :=
  s.dialogPointer? col row <|> s.helpPointer? col row <|> s.popupPointer? col row <|>
    (if (s.findButtonAt col row).isSome then some true else none)

end State

end Ideil.UI
