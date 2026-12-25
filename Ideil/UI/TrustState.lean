/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.TextOrigin

/-!
# Workspace trust: the levels, the subjects of a check and the view of the reducer

The types that the trust prompt and banner share with the answers of the shell
(`AppMsg.trustChecked`). They are at the bottom of the UI core, so that `AppMsg`, `State` and the
pure policy (`Ideil.UI.TrustPolicy`) can all name them.

**The level** (`Trust`) is one of these:

* `trusted`: a record in the trust store covers the subject;
* `restricted`: trust is on and no record covers it;
* `unchecked`: trust is off.

**The subjects** (`TrustSubject`). A check names the directories whose code will run. These are not
always the folder that was opened:

* the root of the Lake workspace (its lakefile runs at `lake setup-file` and `lake build`);
* the project or the folder in which the file or folder really lies, when a symbolic link leads
  there from the workspace (its text runs);
* the place at which the text of an open file was read, when its path leads elsewhere now;
* the top of the repository (git reads its configuration);
* for a Lean file outside any Lake workspace, the file itself.

The prompt names these, and **Trust** records exactly these (`Ideil.Project.Trust.subjectsOf`,
`grant`).

**The view** (`TrustView`) has these values:

* trust is on in this process, or not;
* the subjects of the workspace root and of the active Lean file, as last checked;
* the subjects that IDEiL already put to the user in this session. IDEiL does not ask about them
  again in it. Esc closes the prompt for this session only. **Stay restricted** is remembered on
  disk for each folder (`TrustSubject.remembered`), and the prompt does not show for that folder
  again.
* the subjects whose banner the user closed.

The banner shows when a subject of the root or the active file is restricted, and its banner is not
closed (`TrustView.bannerShown`).

## References

* `docs/SECURITY.md` S-1;
* `docs/design/workspace-trust.md`.
-/

namespace Ideil.UI

/-- The trust of the folder (or loose file) a command acts on. -/
inductive Trust where
  /-- The user trusted it: a record in the trust store covers it. -/
  | trusted
  /-- Trust is on and no record covers it: nothing of the folder's runs. -/
  | restricted
  /-- Trust is switched off: everything runs, as before trust existed. -/
  | unchecked
deriving Repr, BEq, DecidableEq, Inhabited

/-- Why a directory (or file) is a subject of a trust check. -/
inductive TrustSubjectKind where
  /-- A Lake workspace's root: Lake elaborates its lakefile, the engine runs its code. -/
  | lakeRoot
  /-- The root of the Lake workspace that a symbolic link leads to from another workspace: the
  engine runs the text that lies there. -/
  | linkedProject
  /-- A folder that a symbolic link leads to from a workspace, and that is in no Lake workspace or
  holds the packages of the workspace: the engine runs the text that lies there. -/
  | linkedFolder
  /-- A git repository's top: git reads its configuration. -/
  | gitTop
  /-- A Lean file outside any Lake workspace: the engine runs its code. -/
  | file
deriving Repr, BEq, DecidableEq, Inhabited

namespace TrustSubjectKind

/-- How the prompt describes a subject of this kind. -/
def noun : TrustSubjectKind → String
  | .lakeRoot => "Lake project"
  | .linkedProject => "Lake project behind a link"
  | .linkedFolder => "Folder behind a link"
  | .gitTop => "Git repository"
  | .file => "Lean file"

end TrustSubjectKind

/-- One subject of a trust check: its canonical path, why it is one, and its level. -/
structure TrustSubject where
  /-- The canonical real path (no `/` at the end). -/
  path : String
  /-- Why it is a subject. -/
  kind : TrustSubjectKind
  /-- Its trust level when it was checked. -/
  level : Trust
  /-- The trust records that cover it when it is trusted (its own path, or a folder above it).
  `Workspace: Manage Trust…` lists them, and **Stop Trusting** removes them. -/
  records : Array String := #[]
  /-- True if the user chose **Stay restricted** for exactly this path and IDEiL remembered it
  (`Ideil.Project.Trust.remembered`). This is only for a restricted subject.

  * The prompt does not show for it by itself, but the banner still shows.
  * `Workspace: Manage Trust…` can forget the choice. -/
  remembered : Bool := false
deriving Repr, BEq, Inhabited

namespace TrustSubject

/-- The last component of the subject's path, for the banner (`/` itself for the root). -/
def name (t : TrustSubject) : String :=
  match (t.path.splitOn "/").getLast? with
  | some n => if n.isEmpty then t.path else n
  | none => t.path

end TrustSubject

/-- The answer of a trust check (`AppJob.checkTrust`): the path asked about and its subjects. -/
structure TrustInfo where
  /-- The path that was checked: a workspace root or a file, as asked. -/
  path : String
  /-- The place at which the text of the file was read, as asked (`Ideil.Core.Document.readAt`). -/
  readAt? : Option Ideil.Core.TextOrigin := none
  /-- The subjects whose code will run for it, at most one for each path. None means that no code of
  the folder runs, as in a folder that is not a Lake workspace and not in a repository. -/
  subjects : Array TrustSubject := #[]
deriving Repr, BEq, Inhabited

namespace TrustInfo

/-- The subjects in restricted mode. -/
def restricted (i : TrustInfo) : Array TrustSubject := i.subjects.filter (·.level == .restricted)

/-- The level of the Lake project (`none`: no subject of the kind `lakeRoot`). It is restricted when
the place behind a link of the project is. -/
def lakeLevel? (i : TrustInfo) : Option Trust := do
  let root ← i.subjects.find? (·.kind == .lakeRoot)
  let behind := i.subjects.filter fun t => t.kind == .linkedProject || t.kind == .linkedFolder
  return if behind.any (·.level == .restricted) then .restricted else root.level

end TrustInfo

/-- The view of the reducer on workspace trust (see the module docstring). -/
structure TrustView where
  /-- True if trust is on in this process (`Ideil.Project.Trust.mode` is not `off`, which only
  `IDEIL_TRUST=off` of the test build makes it). When it is off, nothing is checked. -/
  enabled : Bool := false
  /-- The workspace root the last root check was sent for (`""`: none). -/
  rootAsked : String := ""
  /-- The active Lean file the last file check was sent for (`""`: none). -/
  docAsked : String := ""
  /-- The place of the text that the last file check was sent with (`Ideil.Core.Document.readAt`).
  -/
  docAt : Option Ideil.Core.TextOrigin := none
  /-- The workspace root's answer (`none`: not answered yet, or no root). -/
  root? : Option TrustInfo := none
  /-- The active Lean file's answer (`none`: not answered yet, or no Lean file is active). -/
  doc? : Option TrustInfo := none
  /-- True if the last file check was sent because the engine refused the open file
  (`State.applyEngineUpdate`), or because its text comes from another place now (`docAt`). The user
  did not open a file or restart the engine then. The
  banner names the subjects of the file then, and the prompt does not open for them by itself: it
  would take the keys of a user who types. -/
  quiet : Bool := false
  /-- Subjects already put to the user in this session: not asked again until the next one. -/
  asked : Array String := #[]
  /-- The subjects whose banner the user closed (for this session). -/
  hidden : Array String := #[]
  /-- The subjects the open prompt names: what its **Trust** records. -/
  prompting : Array TrustSubject := #[]
deriving Repr, BEq, Inhabited

namespace TrustView

/-- `ts` with one subject per path, the first of each kept (the root and the active file often
name the same Lake project or repository). -/
def onePerPath (ts : Array TrustSubject) : Array TrustSubject :=
  ts.foldl (init := #[]) fun acc t => if acc.any (·.path == t.path) then acc else acc.push t

/-- The subjects of the root and the active file in restricted mode, one per path. -/
def restricted (v : TrustView) : Array TrustSubject :=
  onePerPath ((v.root?.map (·.restricted)).getD #[] ++ (v.doc?.map (·.restricted)).getD #[])

/-- Every subject of the root and the active file, trusted or not, one per path (the root's
first): what `Workspace: Manage Trust…` lists. -/
def subjects (v : TrustView) : Array TrustSubject :=
  onePerPath ((v.root?.map (·.subjects)).getD #[] ++ (v.doc?.map (·.subjects)).getD #[])

/-- The restricted subjects for which the prompt opens by itself: those not yet put to the user, in
this session or by a remembered **Stay restricted**. The subjects of the file are not among them
after a check that the user did not cause (`TrustView.quiet`). -/
def toAsk (v : TrustView) : Array TrustSubject :=
  if !v.enabled then #[] else
  ({ v with doc? := if v.quiet then none else v.doc? }).restricted.filter fun t =>
    !v.asked.contains t.path && !t.remembered

/-- The restricted subjects whose banner is not closed. -/
def bannerSubjects (v : TrustView) : Array TrustSubject :=
  if !v.enabled then #[] else v.restricted.filter (!v.hidden.contains ·.path)

/-- True if the banner is shown. -/
def bannerShown (v : TrustView) : Bool := !v.bannerSubjects.isEmpty

/-- The level of the Lake project of the workspace (`none`: no root answer yet, or the root is in no
Lake workspace). This is the trust of the blueprint site. -/
def lakeLevel? (v : TrustView) : Option Trust := v.root?.bind (·.lakeLevel?)

end TrustView

end Ideil.UI
