/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Std.Data.HashMap

/-!
# What the engine reports about the active document

The engine item and the check item of the status bar say in words what the engine side knows.
This file holds the same facts as data:

* `EngineRun`: the worker of the document checks, is idle, is stopped, or there is none;
* `CheckRun`: the verified re-check after a save, by con-leche.

The engine bridge sends each with its label (`EngineUpdate.engineRun`, `checkRun`). The check state
of the tabs (`TabCheck`) and the item colors of the status bar read the data, and never the text
of the label. Thus both have one source.

`DocVerdict` is the two items of one document, each with the generation of the text that it is
about. IDEiL never keeps it with a tab. `Board` is what the engines of the open documents say now,
as the engine bridge last published it. It has one row for each tab, under the path by which the tab
names its file. Each row is for the tab that gave its engine the text (`Board.Row.uid`). IDEiL
derives the marks of a tab from its row when it draws them (`Board.find?`, `State.verdictOf`). A tab
has no verdict if it has a different path, is a different tab, or holds a different text than the
row names.
-/

namespace Ideil.UI

/-- The tag after the mark of the engine item when the file is checked and leancad still computes in
the process of the engine (`Engine.EngineStatus.computing`). That process uses a core, and in the
embedded engine it is the editor. -/
def computingTag : String := " [leancad computing]"

/-- What the engine of the active document does. -/
inductive EngineRun where
  /-- No engine checks the file. The engine is off, the file is not a Lean file or is untitled, or
  there is no toolchain. -/
  | none
  /-- The folder is in restricted mode. Nothing is checked until the folder is trusted. -/
  | restricted
  /-- The file is in elaboration. Or its engine starts, or what it shows is from before a restart,
  until the worker is idle again. -/
  | busy
  /-- The running engine stated that it finished the check of the text version that the report
  names (`EngineUpdate.gen`). The check was against build products that it confirmed are the ones
  on disk (or that it does not track: the external engine). IDEiL never infers this state from an
  engine that is only not busy. -/
  | ready
  /-- The worker stopped or failed. The file is not checked until the engine restarts. -/
  | stopped
  /-- No statement of a running engine is behind the document now. `why` is one of these:

  * a build product that it imported changed;
  * the toolchain or the lakefile of its project changed;
  * its engine does not state a finished check, or started a different run;
  * its second check had not ended when its tab was hidden;
  * IDEiL keeps no engine for it;
  * the engine holds the text of a different tab of the same file.

  The file is checked again when its tab is shown. -/
  | unconfirmed (why : String)
  /-- IDEiL keeps an engine for the file, and the engine holds a text of the file about which it
  made no statement. The text went to the engine while its tab was not the shown tab (a reload from
  the disk, Replace in Files). This version is not checked until its tab is shown. It is never the
  state of the shown document. -/
  | unread
  /-- The engine finished this text, against inputs that it confirmed, while its tab was the
  followed tab. Its tab is not the followed tab now, so nothing confirms it now. It is said of
  each tab except the followed one whose engine still holds that statement
  (`EngineBridge.publish`). It is also what `State.verdictOf` makes of a `ready` read for each tab
  except the followed one. It is never a positive state: the rule of the tick starts from `ready`,
  which only the followed tab can have. -/
  | seen
  /-- The engine finished the text version that the report names, but Lake gave no answer for the
  file. `why` tells the reason: its lookup took too long, was stopped, failed, or reported imports
  that are not built. Thus the file was elaborated without the options that the project sets for
  it. It is possible that it was elaborated against build products other than those that Lake
  names. IDEiL shows what the engine found, and none of it is the verdict of the project. It is
  never a positive state. -/
  | noProject (why : String)
  /-- The engine finished the text version that the report names, with the settings of an earlier
  answer of Lake, and the answer for the file as it is now is still to come. The file reads as in
  the check: the answer can make the engine start again. It is never a positive state, and it takes
  back the confirmation of an earlier visit (`DocVerdict.record`). -/
  | awaitingLake
  /-- The engine finished the text version that the report names, but IDEiL cannot watch every
  input that the check rests on (`why`). The engine could not list or find every build product
  that the check imported, or the scan of the settings of the project was not complete
  (`Project.SettingsScan.gap?`). A change there can go unseen, so the check is not confirmed as
  current. The tab shows the neutral dot of `seen` with the reason. It is never a positive state:
  the rule of the tick starts from `ready`. -/
  | uncovered (why : String)
deriving Repr, BEq, Inhabited

/-- True if the item says that a build or a change of the settings came after the check. The reasons
are those of the engine bridge: an import was built again, the project was built, or its settings
changed. -/
def EngineRun.outdated : EngineRun → Bool
  | .unconfirmed why =>
    why.endsWith "built since this file was checked" ||
      why.endsWith "settings changed since this file was checked"
  | _ => false

/-- Why the re-check does not judge an item of a file (the `UnjudgedKind` of the engine). -/
inductive UnjudgedKind where
  /-- An `unsafe` declaration: never in the export. -/
  | unsafeDecl
  /-- A `partial` definition: its body (the helper of the compiler) is not in the export. -/
  | partialImpl
  /-- An `example`: it adds no constant, so no part of it is in the export. -/
  | exampleCmd
  /-- A declaration whose constant did not stay in the environment: not in the export. -/
  | discardedDecl
  /-- A command for which Lean kept no record of what it elaborated. -/
  | unseenCmd
  /-- A declaration outside the separate export following a whole-file decline. -/
  | outsidePart
deriving Repr, BEq, Inhabited

/-- An item of a file that the re-check does not judge (the `Unjudged` of the engine). -/
structure UnjudgedItem where
  /-- Why the re-check does not judge it. -/
  kind : UnjudgedKind
  /-- The name of the declaration as written (`example` for an example). -/
  name : String
  /-- 0-based line. -/
  line : Nat
deriving Repr, BEq, Inhabited

namespace UnjudgedKind

/-- What a press on the gutter says about a declaration with such an item. It uses none of the
words "accepted", "verified" or "proved", and says only what is exactly true. With
`set_option debug.skipKernelTC`, not even the kernel of Lean sees a declaration. -/
def words : UnjudgedKind → String
  | .unsafeDecl => "an `unsafe` declaration is not in the export"
  | .partialImpl => "a `partial` definition's body is not in the export"
  | .exampleCmd => "an `example` is not in the export"
  | .discardedDecl => "a declaration whose constant was not kept is not in the export"
  | .outsidePart => "outside the separate check after the file was declined"
  | .unseenCmd => "Lean kept no record of what this command elaborated"

end UnjudgedKind

/-- How the words of the tab name an item: `` `unsafe` ug (line 2) ``, `` an `example` (line
4) `` (lines 1-based). -/
def UnjudgedItem.text (u : UnjudgedItem) : String :=
  match u.kind with
  | .unsafeDecl => s!"`unsafe` {u.name} (line {u.line + 1})"
  | .partialImpl => s!"`partial` {u.name} (line {u.line + 1})"
  | .exampleCmd => s!"an `example` (line {u.line + 1})"
  | .discardedDecl =>
    if u.name.isEmpty then s!"a declaration whose constant was not kept (line {u.line + 1})"
    else s!"{u.name}, whose constant was not kept (line {u.line + 1})"
  | .outsidePart => s!"{u.name}, outside the separate check (line {u.line + 1})"
  | .unseenCmd => s!"a command with no record of what it elaborated (line {u.line + 1})"

/-- The verified re-check of the saved file. It is an export of the constants of the file with all
that they use, checked by con-leche in a separate process. -/
inductive CheckRun where
  /-- No re-check was asked for yet (`check: -`). -/
  | none
  /-- Set to off. -/
  | off
  /-- Asked for, and waits for the engine to be idle. -/
  | pending
  /-- Runs. -/
  | running
  /-- The checker accepted each declaration, and the file holds nothing that it does not judge. -/
  | accepted
  /-- The checker accepted each declaration that it got (`decls` of the declarations of the file in
  full). The file holds `items` that it does not judge (`unsafe` declarations, `partial` bodies,
  `example`s). This is an acceptance of the judged part only, and never the tick of the file. -/
  | acceptedExcept (decls : Nat) (items : Array UnjudgedItem)
  /-- The checker declined to check (`why`: a `sorry`, an unsupported axiom). -/
  | declined (why : String)
  /-- The checker rejected the file (`why`). -/
  | rejected (why : String)
  /-- The check ended without a verdict (`why`: an error, a timeout). -/
  | failed (why : String)
  /-- con-leche gave no answer (exit 3). `why` tells the reason: a usage or parse error, or its fuel
  ran out on a proof that the kernel of Lean accepted. It is never a rejection, and never an
  acceptance. -/
  | noAnswer (why : String)
  /-- There is no checker for this engine or toolchain (`why`). -/
  | unavailable (why : String)
deriving Repr, BEq, Inhabited

namespace CheckRun

/-- True if the verdict of the re-check is still to come. -/
def isPending : CheckRun → Bool
  | .pending | .running => true
  | _ => false

/-- True if the item is the verdict of the re-check on one version of the text (accepted, declined,
rejected, failed, no answer). False if it is a state of the item (none asked for, set to off, waits,
runs, no checker). -/
def isVerdict : CheckRun → Bool
  | .accepted | .acceptedExcept .. | .declined _ | .rejected _ | .failed _ | .noAnswer _ => true
  | _ => false

/-- When the verified re-check runs, for the reasons that a mark gives. It runs after each save,
and once after the file opens or its engine starts again, even for a file with errors. Each
time, its tab is shown and its engine is at rest. -/
def recheckWhen : String :=
  "the re-check runs after a save, open or engine restart, with the saved tab shown"

/-- When the verified re-check runs again for a text for which it has a verdict of a different
version. -/
def recheckAgain : String := "it runs again after a save or an engine restart"

/-- Why the re-check gave no acceptance although nothing went wrong, if this is the case. The
reasons are these: none asked for yet, set to off, no checker on this route. The file is then
elaborated but not re-checked. -/
def notRun? : CheckRun → Option String
  | .none => some s!"not re-checked yet ({recheckWhen})"
  | .off => some "the re-check is switched off"
  | .unavailable why => some s!"no second checker on this route ({why})"
  | _ => Option.none

/-- The reason why the re-check qualifies a clean file (declined, failed, no answer), if it does.
-/
def qualifier? : CheckRun → Option String
  | .declined why => some s!"the verified re-check declined: {why}"
  | .failed why => some s!"the verified re-check ended without a verdict: {why}"
  | .noAnswer why => some s!"con-leche gave no answer: {why}"
  | _ => Option.none

end CheckRun

/-- What an engine says about the check of one document: its engine item and its re-check item.
Each item carries the `EditorDoc.editGen` of the text that it is about. An item whose generation
is not the current generation of the tab describes a different version of its text. The engine
bridge keeps one next to each engine for each document that the engine holds, and publishes them
as the `Board`. A tab has the verdict of its row, and keeps none of its own. -/
structure DocVerdict where
  /-- The engine item (`EngineRun`) and the text generation at which it was reported. -/
  engine : Option (EngineRun × Nat) := none
  /-- The re-check item (`CheckRun`) and the text generation at which it was reported. -/
  check : Option (CheckRun × Nat) := none
  /-- The engine run in which the engine item was reported (`EngineUpdate.run`). The bridge changes
  this number with each operation on the engine of the document and each replaced worker.
  Declaration statuses count as current only when they name this same run
  (`UIDeclStatuses.run?`). -/
  run : Option Nat := none
  /-- The run in which the engine first stated a finished check of the text of the tab that the
  bridge confirmed (`EngineRun.ready`). It is the first such run after the last of these events:

  * the tab was last shown;
  * its engine started a different run;
  * what the engine said was taken back (`record`).

  It is `none` until then.

  The statuses of a declaration can be asked for in this run or a later one. Then the mark next to
  the declaration is the word of an engine that confirmed this visit (`confirmsStatuses`). This is
  also true while the engine checks the text again after an edit. It is never set for a tab that is
  not the followed one (`notFollowed`). -/
  confirmed : Option Nat := none
  /-- True if the engine item is `unconfirmed` only because the re-check of a tab that is not
  followed had not ended, and the engine stands behind its finished check of that text now
  (`EngineBridge.liveVerdict`). No mark of the tab reads it. The Comparator audit does, because its
  answer does not rest on the re-check (`State.auditUnheld?`). -/
  onlyRecheck : Bool := false
deriving Repr, BEq, Inhabited

namespace DocVerdict

/-- `v` with the items of an engine report recorded. Each item that the report carries replaces the
kept item. It is recorded at the text generation that the report names (`gen?`, the generation of
the text that the engine holds).

Some items assert something about one version of the text (`EngineRun.ready`, a verdict of a
re-check). Such an item is recorded only with the generation that the report names. Without one,
IDEiL discards it. IDEiL never marks it with the current text of the document (`fallback`).
`fallback` is for the items that assert nothing about a version: busy, stopped, pending, set to off.

With an engine item, IDEiL also records the run in which it was reported (`run?`). The first `ready`
of a known generation sets the run of the confirmation (`confirmed`). `busy` keeps it (the engine
checks an edit, or nothing was reported). Each other engine item clears it. These items say that the
engine stopped, is not confirmed, is refused by trust, is missing, waits for Lake, or finished
without the settings of the project. -/
def record (v : DocVerdict) (gen? : Option Nat) (fallback : Nat) (e? : Option EngineRun)
    (c? : Option CheckRun) (run? : Option Nat := none) : DocVerdict :=
  let at_ {α : Type} (versioned : α → Bool) (x? : Option α) (old : Option (α × Nat)) :
      Option (α × Nat) :=
    match x?, gen? with
    | some x, some g => some (x, g)
    | some x, none => if versioned x then old else some (x, fallback)
    | none, _ => old
  { engine := at_ (· == .ready) e? v.engine
    check := at_ CheckRun.isVerdict c? v.check
    -- the run of the engine item: an item reported without one is of no known run
    run := if e?.isSome then run? else v.run
    confirmed := match e?, gen? with
      | some .ready, some _ => v.confirmed <|> run?
      | some .ready, none | some .busy, _ | none, _ => v.confirmed
      | some _, _ => none }

/-- True if the engine item says that a running engine finished the text at generation `gen`
(`EngineRun.ready`, reported for that generation). The engine finished it against inputs that it
confirmed and with the settings of its project. Each positive statement about a document starts from
this. IDEiL reads `ready` only of the followed tab (`State.verdictOf`), so no other tab has a
positive mark. -/
def finishedAt (v : DocVerdict) (gen : Nat) : Bool := v.engine == some (.ready, gen)

/-- True if the re-check item `c?` is an acceptance of the text at generation `gen`, of a saved
buffer (`dirty`: it has unsaved changes). The item is one value. While a re-check is asked for or
runs, it reads `pending` or `running`. Thus an acceptance here is one with no pending or running
re-check of this text behind it. -/
def checkAccepts (c? : Option (CheckRun × Nat)) (gen : Nat) (dirty : Bool) : Bool :=
  !dirty && c? == some (.accepted, gen)

/-- True if the re-check item `c?` is an acceptance of what the re-check judged of the text at
generation `gen`, of a saved buffer. It is true when `checkAccepts` is true, and for an acceptance
of a file that holds items that the re-check does not judge (`CheckRun.acceptedExcept`). -/
def judgedAccepts (c? : Option (CheckRun × Nat)) (gen : Nat) (dirty : Bool) : Bool :=
  !dirty && match c? with
    | some (.accepted, g) | some (.acceptedExcept .., g) => g == gen
    | _ => false

/-- **The rule of the tick.** True if IDEiL can show the acceptance of a second checker for a
document whose text is at generation `gen`. `dirty` means that the buffer has unsaved changes. The
function is true exactly when all of these are true:

* the engine item says that a running engine finished that generation against confirmed inputs
  and with the settings of the project (`finishedAt`);
* the buffer is saved;
* the re-check item is `accepted` for that same generation (`checkAccepts`), an acceptance of a
  file that holds nothing that the re-check does not judge.

The double tick of the tab, the `✓` of the status bar and the words of the hovers that quote them
read this one function. The tick next to a declaration reads its weaker form for the judged part
(`judgedAccepted`), which is true each time that this is true. -/
def recheckAccepted (v : DocVerdict) (gen : Nat) (dirty : Bool) : Bool :=
  v.finishedAt gen && checkAccepts v.check gen dirty

/-- **The rule of the judged part.** True if the rule of the tick (`recheckAccepted`) holds with one
change. The re-check item must be an acceptance of what the re-check judged (`judgedAccepts`), not
the acceptance of the full file. These read it:

* the tick next to a declaration of which each constant was judged;
* the words and the counts of the bar for a file whose other items were not judged.

`recheckAccepted` implies it. -/
def judgedAccepted (v : DocVerdict) (gen : Nat) (dirty : Bool) : Bool :=
  v.finishedAt gen && judgedAccepts v.check gen dirty

/-- True if declaration statuses asked for in engine run `run?` are the word of an engine that
confirmed the current visit of the tab. The run of that confirmation is known, and the statuses are
of it or of a later run of the same visit. The run is `confirmed`. Some verdicts have the engine
item `ready` and name no run (one made by hand, as the sample of the Color Theme tab). Such a
verdict is confirmed in the run of that item. These statuses are not confirmed:

* statuses of an earlier visit;
* statuses of a run before a restart;
* statuses of an engine that confirmed nothing after the tab was shown. -/
def confirmsStatuses (v : DocVerdict) (run? : Option Nat) : Bool :=
  let at? := v.confirmed <|> match v.engine with
    | some (.ready, _) => v.run
    | _ => none
  match at?, run? with
  | some r, some q => r ≤ q
  | _, _ => false

/-- `v` as it reads for a tab that is not the followed one. An engine item `ready` is `seen`
(checked when its tab was last the followed one, but not confirmed now). No confirmation of a visit
stays (`confirmed`). All other values stay as they are. -/
def notFollowed (v : DocVerdict) : DocVerdict :=
  let v := { v with confirmed := none }
  match v.engine with
  | some (.ready, n) => { v with engine := some (.seen, n) }
  | _ => v

end DocVerdict

/-- What the engines say about the open documents, as the engine bridge last published it. The
bridge builds it from the records that it keeps next to each engine, never from what a tab showed
before. The reducer replaces the board that it holds as a whole (`EngineUpdate.board`). The only
values of this type are the empty board and what `Board.ofRows` makes of the rows of the bridge.
-/
structure Board where
  private mk ::
  /-- The rows, by the path by which a tab names its file (`Document.path` as a string). -/
  private rows : Std.HashMap String (Nat × DocVerdict) := {}
deriving Inhabited

namespace Board

/-- One row of a board: what an engine says about the file that a tab names by `path`. -/
structure Row where
  /-- The path by which the tab names its file. -/
  path : String
  /-- The tab that the statement is about (`EditorDoc.uid`): the tab whose text went to the engine.
  A different tab of the same path (closed and opened again), or of the same file under a
  different name, is not this tab. -/
  uid : Nat
  /-- What the engine says: its items, each with the generation of the text of that tab that it is
  about. -/
  verdict : DocVerdict
deriving Repr, BEq, Inhabited

/-- The board with no row: nothing is said about any document. -/
def empty : Board := ⟨{}⟩

/-- The board of `rows` (a later row of a path replaces an earlier one). The publish step of the
engine bridge is its one caller in the product (`LeanTests/Reach` holds the list). -/
def ofRows (rows : Array Row) : Board :=
  ⟨rows.foldl (init := {}) fun m r => m.insert r.path (r.uid, r.verdict)⟩

/-- What the board says about the tab `uid` whose file is named `path`. It is the verdict of its
row when the row is of that same tab. It is `none` when the path has no row, the row is of a
different tab, or the tab has no identity yet (`uid = 0`). It uses one hash of the path. -/
def find? (b : Board) (path : String) (uid : Nat) : Option DocVerdict :=
  match b.rows[path]? with
  | some (u, v) => if u == uid && uid != 0 then some v else none
  | none => none

/-- The rows of the board, in no order. -/
def toRows (b : Board) : Array Row :=
  b.rows.fold (init := #[]) fun acc path (uid, verdict) => acc.push { path, uid, verdict }

end Board

end Ideil.UI
