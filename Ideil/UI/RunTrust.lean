/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunWebJump
import Ideil.UI.RunAutoBlueprint
import Ideil.UI.RunScaffold
import Ideil.UI.RunCodeSite

/-!
# Workspace trust: the checks, the answers of the prompt, the mouse of the banner

The reducer side of the trust prompt and banner (`Ideil/UI/TrustPrompt.lean`). This applies with
trust on (`TrustView.enabled`, which the shell sets at start from the trust mode,
`Ideil.Project.Trust.mode`).

**The checks** (`trustKick`, an update hook): each new workspace root and each new active Lean file
asks the shell for its subjects (`AppJob.checkTrust`). A new root is an opened folder, Open Recent,
or the folder in which IDEiL started. The answers (`trustCheckedMsg`) fill `TrustView.root?` and
`doc?`. There is no migration. A project of the recent list has no trust record until the user
answers. Thus IDEiL asks about it on its next open, as for any new folder.

**The prompt** opens from the hook as soon as these conditions are true (`State.openTrustPrompt?`):

* IDEiL did not yet ask the user about a restricted subject in this session;
* no other dialog or overlay is open;
* the user opened the folder or the file, or restarted the engine. When the engine refuses an open
  file, because a link in its path leads to another place now, the banner names that place and the
  prompt does not open by itself (`TrustView.quiet`). The same is true when the text of the open
  file comes from another place now (`TrustView.docAt`).

**Trust** (`Command.trustGrant`): the shell records the subjects (`AppJob.grantTrust`). The answer
(`trustGrantedMsg`) does these steps:

* it checks the root and the file again;
* it sends `Cmd.docSwitched`, so the start path of the engine bridge runs again for the active tab
  and opens the engine;
* it sends a git status (`gitKick` asks for one after a `docSwitched`);
* it runs a blueprint open or an extraction that the refusal kept (`SiteState.afterTrust?`,
  `SiteState.extractAfterTrust`).

**Stay restricted** (`AppJob.rememberRestricted`) remembers the choice for the named subjects. The
answer (`restrictedRememberedMsg`) marks them as remembered, so the prompt does not open for them by
itself again (`TrustView.toAsk`). The banner stays. Esc only closes the prompt.

**Forget Choice** (`AppJob.forgetRestricted`) is in the prompt that `Workspace: Manage Trust…` or
the banner opens for a remembered folder. The answer (`restrictedForgottenMsg`) clears the mark, and
the next session asks again.

`Workspace: Manage Trust…` (`trustManage`) opens the prompt for the restricted subjects. When all is
trusted here, it shows the state of the folder and the trusted folders that cover it
(`TrustPrompt.manageDialog`), with **Stop Trusting**. The Manage Workspace Trust of VS Code can also
take trust back.

**Stop Trusting** (`AppJob.revokeTrust`): the shell removes the records. The answer
(`trustRevokedMsg`) does these steps:

* it puts the subjects in restricted mode at once. The banner shows, and the prompt does not open
  again by itself.
* it stops the served site and a running build;
* it restarts the engine. The start path of the engine now refuses, so the engine of the tab and the
  kept engines of the folder stop.
* it checks the root and the file again.

**The mouse of the banner** (`trustBannerMouse`): **Trust…** opens the prompt, and `×` closes the
banner.

With trust off, nothing here runs: no check is sent, and no prompt or banner is shown.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The file of the active tab, when it is a Lean file that the engine will elaborate (an absolute
path, otherwise `""`). This is the file about which a trust check asks. -/
def trustDocKey (s : State) : String :=
  if s.cur.kind != .text || !s.cur.lang.hasEngine || s.cur.isUntitled ||
    s.doc.path.toString.isEmpty then "" else (s.absPath s.doc.path).toString

/-- The origin of the text of the active tab (`Document.readAt`), for the check of
`trustDocKey`. -/
def trustDocPlace (s : State) : Option TextOrigin :=
  if s.trustDocKey.isEmpty then none else s.doc.readAt

/-- Update hook: a check for a new root or active Lean file, or for the new place of its text, and
the prompt when nothing else is open. -/
def trustKick (s : State) : State × Array Cmd := Id.run do
  if !s.trust.enabled then return (s, #[])
  let mut v := s.trust
  let mut out : Array Cmd := #[]
  let root := s.tree.root.toString
  if root != v.rootAsked then
    v := { v with rootAsked := root, root? := none }
    unless root.isEmpty do out := out.push (.io (.checkTrust root false))
  let doc := s.trustDocKey
  let place := s.trustDocPlace
  if doc != v.docAsked then
    -- (an engine's refusal clears `docAsked`: its check stays quiet, that of another file is not)
    v := { v with docAsked := doc, docAt := place, doc? := none,
                  quiet := v.quiet && v.docAsked.isEmpty }
    unless doc.isEmpty do out := out.push (.io (.checkTrust doc true place))
  else if place != v.docAt then
    -- (the answer before stands until the new one comes)
    v := { v with docAt := place, quiet := true }
    out := out.push (.io (.checkTrust doc true place))
  let s := { s with trust := v }
  -- the prompt waits for a free screen (no dialog, menu, pick or other mode)
  if v.toAsk.isEmpty || s.overlay.isSome || s.mode != .normal then return (s, out)
  match s.openTrustPrompt? with
  | some s => return (s, out)
  | none => return (s, out)

/-- `AppMsg.trustChecked`: the answer for the root or the active file. IDEiL removes an answer for
a path that is not the path of the current check. -/
def trustCheckedMsg (s : State) (i : TrustInfo) : State × Array Cmd :=
  let v := s.trust
  let v := if i.path == v.rootAsked then { v with root? := some i } else v
  let v := if i.path == v.docAsked && i.readAt? == v.docAt then { v with doc? := some i } else v
  ({ s with trust := v }, #[])

/-- The **Trust** of the prompt: records the subjects that the prompt named (`TrustView.prompting`),
or otherwise the restricted subjects of the root and the active file. -/
def trustGrant (s : State) : State × Array Cmd :=
  let ts := if s.trust.prompting.isEmpty then s.trust.restricted else s.trust.prompting
  let s := { s with trust := { s.trust with prompting := #[] } }
  let ps := ts.map (·.path)
  if ps.isEmpty then s.say "Nothing here is in restricted mode" else
  (s.withMessage s!"Trusting {TrustPrompt.names ts}…", #[.io (.grantTrust ps)])

/-- `AppMsg.trustGranted`: checks again, starts the engine and git, and runs a kept blueprint open.
-/
def trustGrantedMsg (s : State) (ps : Array String) (ok : Bool) : State × Array Cmd :=
  if !ok then
    s.say "Could not record the trust: no trust file is set, it cannot be written, or the \
      folder's name holds a line break, a control character or a blank at its end"
  else
  let names := ", ".intercalate (ps.map fun p => (System.FilePath.mk p).fileName.getD p).toList
  -- the answers are asked for again (`trustKick`); until they come the subjects count as trusted
  let up (i : TrustInfo) : TrustInfo :=
    { i with subjects := i.subjects.map fun t =>
               if ps.contains t.path then { t with level := .trusted } else t }
  let v := s.trust
  let s := { s with trust := { v with root? := v.root?.map up, doc? := v.doc?.map up,
                                      rootAsked := "", docAsked := "", quiet := false } }
  let msg := s!"Trusted {names}: Lean, Lake, Git and the blueprint site are on"
  -- with no settings folder the trust is this run's (`Project.Trust.sessionGrants`), said once
  let s := match s.noSettingsNote "Trust is" with
    | some (note, s) => s.withMessage s!"{msg}. {note}"
    | none => s.withMessage msg
  let cs : Array Cmd := #[.docSwitched, .redraw]
  -- Blueprint: Extract from Code, kept by its refusal
  let (s, cs) := if s.site.extractAfterTrust && !s.tree.root.toString.isEmpty then
      ({ s with site := { s.site with extractAfterTrust := false } },
        cs.push (.io (.autoBlueprint s.tree.root)))
    else (s, cs)
  -- an open of the generated site, kept by its refusal
  let (s, c) := s.codeSiteAfterTrust
  let cs := cs ++ c
  match s.site.afterTrust? with
  | some o =>
    let (s, c) := { s with site := { s.site with afterTrust? := none } }.openSite o
    (s, cs ++ c)
  | none => (s, cs)

/-- `Workspace: Manage Trust…`: the prompt for the restricted subjects. -/
def trustManage (s : State) : State × Array Cmd :=
  if !s.trust.enabled then s.say "Workspace trust is off (a test run): everything runs" else
  match s.openTrustPrompt? with
  | some s => (s, #[])
  | none =>
    let ts := s.trust.subjects
    if ts.isEmpty then s.say "Nothing here runs code of its own: there is nothing to trust" else
    if (TrustPrompt.records ts).isEmpty then s.say s!"Trusted: {TrustPrompt.names ts}" else
    ({ s.openDialog (TrustPrompt.manageDialog ts) with
       message := s!"Trusted: {TrustPrompt.names ts}" }, #[])

/-- `AppMsg.trustRevoked`: **Stop Trusting** was recorded.

* The subjects that the records covered are in restricted mode at once, and count as asked. The
  banner shows, and the prompt does not open by itself, as the window of VS Code after Don't Trust.
* The served site stops, and a running build is canceled.
* The engine restarts. Its start path now refuses, so the engine of the tab and the kept engines of
  the folder stop.
* The root and the file are checked again.

When something could not be removed (`ok` is false), the message says so. The engine restarts and
the checks come again all the same, because a part of the trust can be gone. The prompt does not
open by itself here either, so that the message stays. -/
def trustRevokedMsg (s : State) (rs : Array String) (ok : Bool) : State × Array Cmd :=
  let v := s.trust
  let again : Array Cmd :=
    (if v.rootAsked.isEmpty then #[] else #[.io (.checkTrust v.rootAsked false)]) ++
    (if v.docAsked.isEmpty then #[] else #[.io (.checkTrust v.docAsked true v.docAt)])
  let covered (t : TrustSubject) : Bool := t.records.any rs.contains
  let gone := v.subjects.filter covered |>.map (·.path)
  let v := { v with asked := v.asked ++ gone.filter (!v.asked.contains ·),
                    hidden := v.hidden.filter (!gone.contains ·) }
  if !ok then
    ({ s with trust := v }.withMessage "Could not remove the trust completely: no trust file is \
      set, or a trust file cannot be read or written", #[.restartEngine] ++ again ++ #[.redraw])
  else
  let down (i : TrustInfo) : TrustInfo :=
    { i with subjects := i.subjects.map fun t =>
               if covered t then { t with level := .restricted, records := #[] } else t }
  let s := { s with trust := { v with root? := v.root?.map down, doc? := v.doc?.map down } }
  let names := ", ".intercalate (gone.map fun p => (System.FilePath.mk p).fileName.getD p).toList
  let (s, site) := s.stopSite
  let build : Array Cmd := if s.build.data.running then #[.blueprint .cancelBuild] else #[]
  (s.withMessage s!"Stopped trusting {names}: restricted mode",
    site ++ build ++ #[.restartEngine] ++ again ++ #[.redraw])

/-- Marks the subjects at `ps` of the answers of the root and the file as remembered (`b`) or not.
-/
def markRemembered (s : State) (ps : Array String) (b : Bool) : State :=
  let up (i : TrustInfo) : TrustInfo :=
    { i with subjects := i.subjects.map fun t =>
               if ps.contains t.path && t.level == .restricted then { t with remembered := b }
               else t }
  { s with trust := { s.trust with root? := s.trust.root?.map up, doc? := s.trust.doc?.map up } }

/-- `AppMsg.restrictedRemembered`: **Stay restricted** was remembered for `ps`. On a failure, the
choice holds for this session only, and the message tells why. -/
def restrictedRememberedMsg (s : State) (ps : Array String) (ok : Bool) : State × Array Cmd :=
  let names := ", ".intercalate (ps.map fun p => (System.FilePath.mk p).fileName.getD p).toList
  if !ok then
    s.say s!"Restricted mode stays on for {names} in this session; the choice could not be \
      remembered (no settings folder, the file cannot be written, or the folder's name holds a \
      line break, a control character or a blank at its end)"
  else
  ((s.markRemembered ps true).withMessage
    s!"Restricted mode stays on for {names}; IDEiL will not ask again \
      (Workspace: Manage Trust… changes it)", #[.redraw])

/-- `AppMsg.restrictedForgotten`: the remembered choice of `ps` was forgotten. -/
def restrictedForgottenMsg (s : State) (ps : Array String) (ok : Bool) : State × Array Cmd :=
  let names := ", ".intercalate (ps.map fun p => (System.FilePath.mk p).fileName.getD p).toList
  if !ok then s.say s!"Could not forget the choice for {names}: the file cannot be written" else
  ((s.markRemembered ps false).withMessage
    s!"Forgot Stay restricted for {names}: IDEiL asks again when the folder is opened", #[.redraw])

/-- The mouse on the banner. A left press on **Trust…** opens the prompt. A left press on `×` closes
the banner for its subjects (for this session). In other places on the row, a press does nothing.
`none` means that the event is not on the banner. -/
def trustBannerMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  let l := layout s
  if l.banner.isEmpty || !l.banner.contains m.col m.row then none else
  if m.kind != .press || m.button != .left then some (s, #[]) else
  match Banner.hitAt l m.col m.row with
  | some .trust => some s.trustManage
  | some .close =>
    let ps := s.trust.bannerSubjects.map (·.path)
    some ({ s with trust := { s.trust with hidden := s.trust.hidden ++ ps } }.withMessage
      "Restricted mode stays on; Workspace: Manage Trust… asks again", #[.redraw])
  | none => some (s, #[])

end State

namespace RunTrust

/-- The trust commands, or `none` if the command is not of this family. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .trustManage => some s.trustManage
  | .trustGrant => some s.trustGrant
  | _ => none

end RunTrust

end Ideil.UI
