/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.State.Groups

/-!
# A Lean tab's check state

What a Lean tab says about the check of its file when the status bar is hidden
(`LayoutPrefs.statusBar` off). Then the engine and check items of the status bar and the problem
counts are not on screen. Thus each tab of a Lean file carries them. A read-only file carries a
lock, where the bar said `[read-only]`. This follows the problem decorations of VS Code on tabs
(`workbench.editor.decorations.colors` and `.badges`). The label is in the error or warning color,
and the count follows it. The states for which VS Code has no item show as one codicon in the same
place. These states are: checking, the verdict of the re-check pending, rejected or not given,
checked, stopped, and restricted.

A tab never shows a positive mark for something that the status bar qualifies. It also never shows
one for a version of its text or a set of imports that the engine did not report on. There is one
positive state, and one state that only reports the absence of bad news. They have different shapes.
**Only the followed tab** (`State.follows`: the active tab of the focused editor group, or the Lean
file beside it when that tab uses no engine) can have either. Its engine is the engine that the
bridge reads on each poll.

* `passed route` (the double tick). The kernel of Lean also checked the declarations when the file
  was elaborated, but IDEiL takes no mark from that. For this state, all of these are true:
  - the running engine stated that it finished the current text of this document (its
    `EditorDoc.editGen`) without errors or warnings;
  - the engine did this against build products that it confirmed are the ones on disk;
  - the buffer is saved;
  - con-leche, run on an export of that same text, accepted each declaration with all that it uses
    (`route`: the words for it).
* `elaborated why` (a dash, never a tick): the same statement of the engine, and no acceptance by
  con-leche of this text. `why` is unsaved changes, the re-check switched off, no checker on this
  route, not run yet, or the text changed after the re-check. This state claims that the elaborator
  of Lean reported no errors or warnings, and nothing else. It gives no kernel verdict. A
  `set_option debug.skipKernelTC` in the file keeps a declaration from the kernel of Lean. IDEiL
  does not know, for each declaration, if the kernel saw it. Its words never say kernel, accepted,
  verified or proved.

* `seen` (a dim dot, never a tick): a tab that is not followed now. Its engine finished its text
  without errors or warnings when the tab was last followed. It claims nothing of the present: IDEiL
  checks such a tab again when it is shown.
* `uncovered why` (the same dim dot): the engine finished the text without errors or warnings, but
  IDEiL cannot watch every input of that check (`why`), so nothing confirms that it is current.

`State.tabCheck?` derives the state of each tab, each time it is drawn, from what the engines say
now. It uses the row of the board for the path and identity of the tab (`State.verdictOf`). The row
gives the engine and re-check items as data, never the text of the labels. Each item has the text
generation that it was said of. `State.tabCheck?` compares this with the text generation and saved
state of the tab itself. It also uses the diagnostics, the progress line and the re-check verdicts
of the declarations of the tab (`UIDeclStatus.kernel`).

No tab keeps a verdict. A tab given a different path, a tab opened again, and a second tab of one
file have no row of their own. Thus they have no positive state. These rules apply:

* A tab whose text changed after the statement of the engine is `checking` when it is the active
  tab. Its engine has the new text. Else it is `outdated`.
* A tab behind which no statement of a running engine stands is `unconfirmed`. For example, a build
  product that it imported changed, or the toolchain or lakefile of its project changed. Its engine
  can also be gone or in a different run, or its second check had not ended when it was hidden.
* A tab that no engine ever reported on shows only the errors or warnings that its diagnostics name,
  else nothing.

The items for all of the engine (`State.engineRun`, `checkRun`) are those of the status bar, never
those of a tab. `TabCheck.mark` is the text of the terminal for the state. `State.tabChecksShown`
tells if tabs show it.

## What is and is not detected

IDEiL notices a changed import by its build product. The engine lists the `.olean` files that its
header imported (outside the library of the toolchain itself). The bridge asks the engine of the
followed tab every few seconds if they are still the same files (`Engine.InputsState`). It asks each
engine immediately when a build that IDEiL started ends.

An imported source file that was edited but not built again changes nothing. Lean itself still
imports the old `.olean`, so the mark continues to say what Lean says. The mark changes when the
import is built. The external engine (a project on a different toolchain) does not list its imports.
Its documents are checked again when a build that IDEiL started ends, and it does not notice a build
made outside IDEiL.
-/

namespace Ideil.UI

open Ideil.Term

/-- A Lean tab's check state, most urgent first in `State.tabCheck?`'s order. -/
inductive TabCheck where
  /-- The file is read-only (a toolchain or package source, or the source of IDEiL itself:
  `ownSource`). No engine checks it (the read-only indicator of VS Code, a lock). -/
  | readOnly (ownSource : Bool)
  /-- The folder is in restricted mode: the file is not checked until it is trusted. -/
  | restricted
  /-- The file's worker stopped (or failed): it is not checked until the engine restarts. -/
  | stopped
  /-- The check runs now (`line?`: the 1-based line that the check reached, when known). -/
  | checking (line? : Option Nat)
  /-- Changed after its last check (a different tab, edited by Replace in Files or loaded again from
  disk). It is not checked in this version until its tab is shown. -/
  | outdated
  /-- Elaborated with errors: `errors` of them (`errors > 0`), and `warnings` warnings. -/
  | errors (errors warnings : Nat)
  /-- Elaborated without errors, but the re-check rejected it (`why`). -/
  | kernelRejected (why : String)
  /-- Elaborated with warnings and no errors: `warnings` of them (`warnings > 0`). -/
  | warnings (warnings : Nat)
  /-- The re-check still runs: elaborated without errors or warnings, and the verdict of con-leche
  on this text is still to come. -/
  | kernelPending
  /-- No errors or warnings, and the re-check gave no verdict (`why`: con-leche declined, gave no
  answer, or the run ended without a verdict). Not a positive state. -/
  | noVerdict (why : String)
  /-- No errors or warnings reported by Lean's elaborator, and no second checker has checked this
  version (`why`). It reports the absence of bad news: not a positive state, and not a tick. -/
  | elaborated (why : String)
  /-- Accepted by con-leche. There are no errors or warnings, and the file is saved. This version
  was re-checked and accepted with all that it uses (`route`: the words for the re-check). The file
  holds nothing that the re-check does not judge. -/
  | passed (route : String)
  /-- No errors or warnings, and the file is saved. Con-leche accepted what the re-check gave it of
  this version (`decls` of the declarations of the file, in full). The file holds `items` that the
  re-check does not judge (`unsafe` declarations, `partial` bodies, `example`s). This is not a
  positive state, because the file as a whole was not judged (`State.partlyJudgedTab`). -/
  | partlyJudged (decls : Nat) (items : Array UnjudgedItem)
  /-- Not confirmed (`why`): no statement of a running engine stands behind what the tab showed.
  IDEiL checks the file again when its tab is shown. -/
  | unconfirmed (why : String)
  /-- Elaborated without the settings of the project (`why`: Lake gave no answer for the file), with
  no error found that way. This is not the verdict of the project, and never a positive state. -/
  | noProject (why : String)
  /-- A tab that is not followed now (`EngineRun.seen`). Its engine finished this text without
  errors or warnings when the tab was last the followed tab. Nothing confirms it now. It is not a
  positive state, never a tick and never the success color, whatever a second checker said then. -/
  | seen
  /-- Its engine finished this text without errors or warnings, but IDEiL cannot watch every input
  of that check (`EngineRun.uncovered`, `why`): nothing confirms that it is current. It has the
  neutral mark of `seen`. It is not a positive state, never a tick and never the success color,
  whatever a second checker said. -/
  | uncovered (why : String)
deriving Repr, BEq, Inhabited

namespace TabCheck

/-- A count as a tab shows it: up to 99, then `99+`. -/
def countText (n : Nat) : String := if n > 99 then "99+" else toString n

/-- The mark of the terminal after the name of the tab:

* `⊘`: restricted;
* `✗`: stopped;
* `⟳`: checking;
* `Δ`: changed after its last check;
* `?`: its check is not confirmed now;
* `L?`: checked without the settings of the project (Lake gave no answer for the file);
* `⊗N`: errors;
* `K✗`: rejected by the re-check;
* `⚠N`: warnings;
* `K⟳`: the verdict of the re-check is pending;
* `K-`: the re-check gave no verdict (declined, no answer, ended without one);
* `–`: no errors or warnings reported, and no acceptance by con-leche (a dash: not a tick);
* `✓✓`: re-checked and accepted by con-leche (the only tick, and only on the followed tab);
* `K∅`: con-leche accepted what it judged, and the file holds items that it does not judge;
* `·`: a tab that is not in front, and had no errors or warnings when it last was; also a tab
  whose check had no errors or warnings, of which IDEiL cannot watch every input;
* `RO`: read-only. -/
def mark : TabCheck → String
  | .readOnly _ => "RO"
  | .restricted => "⊘"
  | .stopped => "✗"
  | .checking _ => "⟳"
  | .outdated => "Δ"
  | .errors e _ => "⊗" ++ countText e
  | .kernelRejected _ => "K✗"
  | .warnings w => "⚠" ++ countText w
  | .kernelPending => "K⟳"
  | .noVerdict _ => "K-"
  | .elaborated _ => "–"
  | .passed _ => "✓✓"
  | .partlyJudged .. => "K∅"
  | .unconfirmed _ => "?"
  | .noProject _ => "L?"
  | .seen => "·"
  | .uncovered _ => "·"

/-- True if the state reports problems (errors, warnings or the rejection of the re-check). The
label takes its color. -/
def isProblem : TabCheck → Bool
  | .errors .. | .warnings _ | .kernelRejected _ => true
  | _ => false

/-- True if the state is an error (errors, the rejection of the re-check, a stopped worker): the
error color. -/
def isError : TabCheck → Bool
  | .errors .. | .kernelRejected _ | .stopped => true
  | _ => false

/-- What a tab that is not in front says where it had no errors or warnings when it was last in
front (`TabCheck.seen`). -/
def seenText : String :=
  "No errors or warnings when this tab was last in front. A tab that is not in front is not \
    confirmed: it is checked again when it is shown"

/-- What a tab says whose check had no errors or warnings, of which IDEiL cannot watch every input
(`TabCheck.uncovered`, `why`). -/
def uncoveredText (why : String) : String :=
  s!"No errors or warnings; not confirmed as current: {why}. IDEiL cannot watch every input of \
    this check"

/-- The items `items` as the words of a mark list them: the first three, then how many more. -/
def itemsText (items : Array UnjudgedItem) : String :=
  let shown := (items.toList.take 3).map (·.text)
  let more := if items.size > 3 then [s!"{items.size - 3} more"] else []
  ", ".intercalate (shown ++ more)

/-- What a file con-leche accepted in part says (`TabCheck.partlyJudged`): the counts, the items,
and that no second checker saw them. -/
def partlyJudgedText (decls : Nat) (items : Array UnjudgedItem) : String :=
  let m := items.size
  s!"No errors or warnings; con-leche accepted {decls} declaration{if decls == 1 then "" else "s"} \
    of this saved version; {m} item{if m == 1 then " was" else "s were"} not judged \
    ({itemsText items}): not in the export, so only Lean's own kernel can have checked \
    {if m == 1 then "it" else "them"}"

/-- What the tab's hover and the toast of a press say about it. -/
def describe : TabCheck → String
  | .readOnly true => "Read-only: IDEiL source"
  | .readOnly false => "Read-only"
  | .restricted => "Restricted mode: not checked until the folder is trusted"
  | .stopped => "Not checked: its engine stopped (Lean: Restart Engine)"
  | .checking (some l) => s!"Checking… (line {l})"
  | .checking none => "Checking…"
  | .outdated =>
    "Changed since its last check: not checked yet (it is checked when its tab is shown)"
  | .errors e w =>
    s!"{e} error{if e == 1 then "" else "s"}, {w} warning{if w == 1 then "" else "s"}"
  | .kernelRejected why => s!"Rejected by the re-check: {why}"
  | .warnings w => s!"No errors, {w} warning{if w == 1 then "" else "s"}"
  | .kernelPending => "No errors or warnings; the re-check by con-leche is still running"
  | .noVerdict why =>
    s!"Lean's elaborator reported no errors or warnings for this text; the second checker gave \
      no verdict: {why}"
  | .elaborated why =>
    s!"Lean's elaborator reported no errors or warnings for this text; not checked by a second \
      checker: {why}"
  | .passed route =>
    s!"No errors or warnings; this saved version was re-checked by {route}"
  | .partlyJudged n items => partlyJudgedText n items
  | .unconfirmed why =>
    s!"Not confirmed: {why} (it is checked again when its tab is shown)"
  | .noProject why =>
    s!"Not checked with the project's settings: {why} (Lean: Restart Engine asks Lake again)"
  | .seen => seenText
  | .uncovered why => uncoveredText why

/-- The style of the terminal for the check mark of a tab (`TabCheck.mark`):

* errors, the rejection of the re-check and a stopped worker: the error color;
* warnings, restricted mode and no verdict of the re-check: the warning color;
* re-checked and accepted: the success color;
* all other states stay dim (`none`). This includes the dash of a text that no second checker
  checked, which is never drawn in the success color. -/
def style? (th : Theme) : TabCheck → Option Style
  | .errors .. | .stopped | .kernelRejected _ => some { fg := (th.diag .error).fg }
  | .warnings _ | .restricted | .noVerdict _ => some { fg := (th.diag .warning).fg }
  | .passed _ => some th.success
  | .checking _ | .readOnly _ | .kernelPending | .outdated | .elaborated _ | .unconfirmed _
  | .noProject _ | .seen | .uncovered _ | .partlyJudged .. => none

end TabCheck

namespace State

/-- True if tabs show the check state of their file (`TabCheck`). This is so when the status bar
is hidden. -/
def tabChecksShown (s : State) : Bool := !s.prefs.statusBar

/-- Error and warning counts of diagnostics `ds`. -/
def diagCounts (ds : Array Diag) : Nat × Nat :=
  ds.foldl (init := (0, 0)) fun (e, w) d =>
    match d.severity with
    | .error => (e + 1, w)
    | .warning => (e, w + 1)
    | .info => (e, w)

/-- What the declarations of a document say of the re-check: how many it rejected, and if a verdict
is still to come (`UIDeclStatus.kernel`). -/
def declKernel (d? : Option UIDeclStatuses) : Nat × Bool :=
  match d? with
  | none => (0, false)
  | some d => d.decls.foldl (init := (0, false)) fun (n, p) x =>
    match x.kernel with
    | .failed => (n + 1, p)
    | .pending => (n, true)
    | _ => (n, p)

/-- What the re-check said of the current version, as the tab knows it. This is rejected (with the
reason), still to come, the reason that it gave no verdict, an acceptance, or why there is none. -/
structure KernelSays where
  /-- Why the re-check rejected the file, when it did. -/
  rejected? : Option String := none
  /-- True if a verdict is still to come. -/
  pending : Bool := false
  /-- Why the re-check gave no verdict on a clean file (declined, no answer, ended without one). -/
  none? : Option String := none
  /-- The words for con-leche's acceptance of this version of the text, when it accepted it and
  the buffer is saved. -/
  accepted? : Option String := none
  /-- The acceptance by con-leche of what it judged of this version of a saved buffer. The file
  holds items that it does not judge. The value has the declarations of the file judged in full, and
  those items.
  -/
  acceptedExcept? : Option (Nat × Array UnjudgedItem) := none
  /-- Why this version has no acceptance. -/
  weak : String := ""

/-- **What a tab shows for a file with items that the re-check does not judge**, whose judged part
con-leche accepted. `decls` is the declarations in full, and `items` is what it left out. The one
function that decides it is `TabCheck.partlyJudged`: a neutral mark (`K∅`, the codicon `eye-closed`,
dim) and the counts, never the double tick. -/
def partlyJudgedTab (decls : Nat) (items : Array UnjudgedItem) : TabCheck :=
  .partlyJudged decls items

/-- The check state from the diagnostics `ds` and what the re-check says (`k`), after the engine
stated that the version finished. The first that applies is the state:

1. errors;
2. the rejection of the re-check;
3. warnings;
4. its verdict pending;
5. no verdict (`KernelSays.none?`: declined, no answer, ended without one);
6. `passed`, on the acceptance of this version by con-leche;
7. `partlyJudgedTab`, on its acceptance of the judged part of a file with items that it does not
   judge;
8. `elaborated` (no errors or warnings reported, nothing more). -/
def checkOf (ds : Array Diag) (k : KernelSays) : Option TabCheck :=
  let (e, w) := diagCounts ds
  if e > 0 then some (.errors e w)
  else if let some why := k.rejected? then some (.kernelRejected why)
  else if w > 0 then some (.warnings w)
  else if k.pending then some .kernelPending
  else if let some why := k.none? then some (.noVerdict why)
  else if let some route := k.accepted? then some (.passed route)
  else if let some (n, items) := k.acceptedExcept? then some (partlyJudgedTab n items)
  else some (.elaborated k.weak)

/-- What the re-check says of a document whose text is at generation `gen` (`dirty`: it has unsaved
changes). It uses the re-check item `c?` as kept with the document (with the generation that its
report named) and the verdicts of its declarations (`decl?`). A verdict of the re-check for a
different generation is never an acceptance. Its rejection, refusal or failure says that it was of
an earlier version. An unsaved buffer has no acceptance, because the re-check is of the saved file.
-/
def kernelOf (gen : Nat) (dirty : Bool) (c? : Option (CheckRun × Nat))
    (decl? : Option UIDeclStatuses) : KernelSays :=
  let (failed, declPending) := declKernel decl?
  let (c, cur) : CheckRun × Bool := match c? with
    | some (c, g) => (c, g == gen || !c.isVerdict)
    | none => (.none, true)
  let earlier := if cur then "" else s!" (of an earlier version; {CheckRun.recheckAgain})"
  let rejected? :=
    match c with
    | .rejected why => some s!"the verified re-check: {why}{earlier}"
    | _ =>
      if failed > 0 then some s!"{failed} declaration{if failed == 1 then "" else "s"} failed"
      else none
  let weak :=
    if dirty then "the saved file is not confirmed as the checker input"
    else if c == .accepted || c matches .acceptedExcept .. then
      s!"the text changed since the re-check ({CheckRun.recheckAgain})"
    else c.notRun?.getD "not re-checked yet"
  -- (the rule of the tick, `DocVerdict.checkAccepts`: the caller has the engine's half of it)
  let recheckAccepted := DocVerdict.checkAccepts c? gen dirty
  let none? := c.qualifier?.map (· ++ earlier)
  let accepted? :=
    if recheckAccepted then
      some "con-leche (the verified re-check of the saved file), which accepted it"
    else none
  let acceptedExcept? :=
    match c with
    | .acceptedExcept n items =>
      if DocVerdict.judgedAccepts c? gen dirty then some (n, items) else none
    | _ => none
  { rejected?, none?, accepted?, acceptedExcept?, weak, pending := c.isPending || declPending }

/-- Why a tab that an engine reported on says that nothing is confirmed when the board has no
statement for it. No engine is kept for its file under the name that the tab has now. The engine
followed a different tab, was stopped or closed, or the file was renamed or its path leads to a
different place. -/
def notKeptWhy : String := "no engine is kept for it under its present name"

/-- The check state of the tab of document `i`. The value is `none` when the file is not a Lean file
that the engine checks. It is also `none` when nothing is known yet and its diagnostics name no
problem. A read-only text file of any language is `readOnly`.

The state is derived now from what the engines say of that tab (`State.verdictOf`: the row of the
board for its path and identity). It uses these items:

* its engine item (none, restricted, stopped, busy, ready, not confirmed, finished without the
  settings of the project);
* its progress line;
* its diagnostics;
* what the re-check says (`kernelOf`).

These rules apply:

* The `ready` of the engine counts only for the text generation that it names. A changed text is
  `checking` on the active tab, whose engine has it, and `outdated` on a different tab.
* A tab of which the board says nothing shows the problems that its diagnostics name. After an
  engine reported on the tab (`EditorDoc.heard`), it shows `unconfirmed` (`notKeptWhy`) instead of
  nothing.
* A tab that is not the active tab says `checking` without a line, because the line is that of the
  active document.
* A tab that is not the followed tab reads `seen` where its engine says `ready` (`verdictOf`). It
  shows the problems that its diagnostics and the re-check name, else `TabCheck.seen`, never a
  positive state. -/
def tabCheck? (s : State) (i : Nat) : Option TabCheck := do
  let d ← s.docs[i]?
  if d.kind != .text then none
  if d.readOnly then
    return .readOnly (!s.ownSourceRoot.isEmpty && d.doc.path.toString.startsWith s.ownSourceRoot)
  if !d.lang.hasEngine then none
  -- the other group's tab drawn as its own (`inactiveLook`) is the engine's document only when it
  -- is the followed one
  let active := (i == s.active && !s.drawingOther) || s.follows d
  let gen := d.editGen
  let v := s.verdictOf d
  let line? := if active then d.progressLine.map (· + 1) else none
  -- nothing said of it: only the problems its diagnostics name (never a positive state), and
  -- that no engine stands behind what it showed
  let some (eng, eg) := v.engine |
    let (e, w) := diagCounts d.diagnostics
    if e > 0 then some (.errors e w) else if w > 0 then some (.warnings w)
    else if d.heard then some (.unconfirmed notKeptWhy) else none
  match eng with
  | .restricted => return .restricted
  | .none => none
  | .stopped => return .stopped
  | .unconfirmed why => return .unconfirmed why
  | .unread => return .outdated
  | .noProject why =>
    -- what was found without the project's settings: its errors are shown as errors; anything
    -- else (warnings only, nothing at all, a second checker's acceptance) is no verdict
    if d.progressLine.isSome then return .checking line?
    if eg != gen then return (if active then .checking none else .outdated)
    let (e, w) := diagCounts d.diagnostics
    return (if e > 0 then .errors e w else .noProject why)
  -- (the answer of Lake that is to come can replace all that the engine found)
  | .busy | .awaitingLake => return .checking line?
  | .seen =>
    -- not the followed tab: the problems its diagnostics name are shown (they err on the safe
    -- side); anything else its engine found when it was last in front is one neutral state
    if d.progressLine.isSome then return .checking none
    if eg != gen then return .outdated
    match checkOf d.diagnostics (kernelOf gen d.checkSource?.isNone v.check d.declStatus) with
    | some c => return (if c.isProblem then c else .seen)
    | none => return .seen
  | .uncovered why =>
    -- a finished check of which not every input is watched: the problems it found are shown;
    -- anything else is the neutral state, with the reason
    if d.progressLine.isSome then return .checking line?
    if eg != gen then return (if active then .checking none else .outdated)
    match checkOf d.diagnostics (kernelOf gen d.checkSource?.isNone v.check d.declStatus) with
    | some c => return (if c.isProblem then c else .uncovered why)
    | none => return .uncovered why
  | .ready =>
    -- the engine's half of the rule of the tick (`EditorDoc.checked`); `kernelOf` has the
    -- re-check's half (`DocVerdict.checkAccepts`)
    if !d.checked v then
      if d.progressLine.isSome then return .checking line?
      return (if active then .checking none else .outdated)
    checkOf d.diagnostics (kernelOf gen d.checkSource?.isNone v.check d.declStatus)

/-- How many open Lean files (in the two editor groups) have no statement of a finished check of
their current text. For such a file, the engine item of its verdict (`verdictOf`) is not `ready` at
its `EditorDoc.editGen`. It is restricted, stopped, checking, the engine off, changed after, or
never reported. Or the check of the file still runs. The time is linear in the number of tabs. -/
def uncheckedOpen (s : State) : Nat :=
  s.allDocs.foldl (init := 0) fun n d =>
    if d.kind != .text || d.readOnly || !d.lang.hasEngine then n
    else match (s.verdictOf d).engine with
      | some (.ready, g) => if g == d.editGen && d.progressLine.isNone then n else n + 1
      -- (finished when its tab was last in front: not counted as never checked)
      | some (.seen, g) | some (.uncovered _, g) => if g == d.editGen then n else n + 1
      | _ => n + 1

/-- What the Problems tab says when it has no row. It says that none were found. When some open Lean
files have no finished check of their current text (`uncheckedOpen`), it also says how many. Thus an
empty list is never read as "checked and clean". -/
def problemsEmptyText (s : State) : String :=
  let n := s.uncheckedOpen
  if n == 0 then "No problems in the open files or the last build"
  else s!"No problems found in the open files or the last build; {n} open Lean \
    file{if n == 1 then " is" else "s are"} not checked"

/-- What the hover of a tab in its check (`TabCheck.checking`, `line?`) says when the engine checks
the file again because of a change found outside the editor (`why`). -/
def checkingAgainText (why : String) (line? : Option Nat) : String :=
  match line? with
  | some l => s!"Checking again (line {l}): {why}"
  | none => s!"Checking again: {why}"

/-- What the hover of tab `i` says of its check state `c`: `TabCheck.describe`, except for the
followed tab in its check while the engine checks it again because of a change found outside the
editor (`State.recheckWhy`): then the reason, for as long as that check runs, whatever the message
line shows. -/
def describeCheck (s : State) (i : Nat) (c : TabCheck) : String :=
  match c with
  | .checking line? =>
    let followed := (i == s.active && !s.drawingOther) || s.docs[i]?.any s.follows
    if followed && !s.recheckWhy.isEmpty then
      checkingAgainText s.recheckWhy line?
    else c.describe
  | _ => c.describe

/-- The check state that the tab of document `i` shows: `tabCheck?` when `tabChecksShown` is true.
-/
def tabCheckShown? (s : State) (i : Nat) : Option TabCheck :=
  if s.tabChecksShown then s.tabCheck? i else none

end State

end Ideil.UI
