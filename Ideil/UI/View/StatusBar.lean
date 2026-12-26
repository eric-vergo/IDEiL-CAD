/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Chrome
import Ideil.UI.CodeActions

/-!
# Status bar and message line

The two bottom rows of the cell view:

* the text of the status bar (`statusText`) and how it is drawn (`drawStatus`). The text is the
  plain bar (`statusPlain`) or the chrome bar (`statusChrome`). The path is made shorter so that the
  engine and check labels fit;
* the message line (`drawMessage`). It shows a transient message, else the diagnostic at the cursor,
  wrapped onto up to `maxMessageRows` rows.

This module also has the two diagnostic helpers that the message line shares with the editor rows,
`Diag.covers` and `severityMarker`.

The pixel status bar (`Ideil.UI.PxChrome`) also reads `statusText`.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

open Ideil.Core.Text (padLeft oneLine prefixOf)

/-- The one-letter marker of a severity in the gutter's marker column. -/
def severityMarker : Severity → Char
  | .error => 'E' | .warning => 'W' | .info => 'I'

/-- True if diagnostic `d` covers the cell at (line, col). Empty ranges cover one cell. -/
def Diag.covers (d : Diag) (line col : Nat) : Bool :=
  let stop := if d.stop == d.start then { d.start with col := d.start.col + 1 } else d.stop
  let p : Pos := ⟨line, col⟩
  decide (d.start ≤ p) && decide (p < stop)

/-- Keeps the last `w` codepoints of a path. It marks the cut with `…`, and it cuts at a `/` if
possible (`…/Analysis/Normed.lean`). -/
def shortenPath (p : String) (w : Nat) : String :=
  if p.length ≤ w then p else
  let keep := (p.toList.drop (p.length - (w - 1)))
  -- cut at the first `/` of the kept tail, unless that leaves too little
  let atSlash := keep.dropWhile (· != '/')
  let tail := if atSlash.length ≥ 8 || atSlash.length * 2 ≥ keep.length then atSlash else keep
  "…" ++ String.ofList tail

/-- The check label without its details: `check: declined: use of sorryAx` becomes
`check: declined`, `check: con-leche ✓ 1279 (452 ms)` becomes `check: con-leche ✓`. -/
def compactCheck (l : String) : String :=
  if l.startsWith "check: partial · " then
    match l.splitOn " · file declined (" with
    | [_, cause] => s!"check: partial ({cause}"
    | _ => "check: partial"
  else match l.splitOn ": " with
  | k :: v :: _ :: _ => s!"{k}: {v}"
  | _ => match l.splitOn " (" with
    | a :: _ :: _ => (a.splitOn " ").take 3 |> " ".intercalate
    | _ => l

/-- The characters that read as a tick: `✓` (U+2713), the one of IDEiL's own labels (con-leche's
acceptance, `Kernel.Verify.Result.label`) and of the tab's and the gutter's `✓✓`; and the other
check marks of Unicode, `✔` (U+2714), `✅` (U+2705), `☑` (U+2611), `🗸` (U+1F5F8) and `🗹`
(U+1F5F9). -/
def tickGlyphs : List Char := ['✓', '✔', '✅', '☑', '🗸', '🗹']

/-- True if the label `l` holds a tick: a character of `tickGlyphs`. The check labels are built by
IDEiL's code, but some carry text that IDEiL did not write (the reason a checker gave, a name from
the file). Thus every check mark counts, not only the `✓` of IDEiL's own labels: a label with any
of them shows as it is only under the rule of the tick (`checkForm`). -/
def hasTick (l : String) : Bool := l.any (tickGlyphs.contains ·)

/-- What the check item reads instead of a `✓` label when the text of the tab is not the accepted
text. An edit and its Undo, or a reload, cause this. The acceptance was of a different version.
-/
def checkTextChanged : String := "check: - (text changed)"

/-- What the check item reads instead of a `✓` label when no running engine has a finished check of
the tab text on record. The engine checks again, it stopped, or its imports are not confirmed now.
-/
def checkNotConfirmed : String := "check: - (not confirmed)"

/-- What the check item reads instead of a label that states an acceptance, for a file checked
without the settings of the project (`EngineRun.noProject`). -/
def checkNoProject : String := "check: - (no project settings)"

/-- The form in which the check item of the bar shows the label `State.checkLabel` (`checkForm`,
`checkShown`). Only `asIs` shows the label's own `✓`. -/
inductive CheckForm where
  /-- The label as it is. -/
  | asIs
  /-- `checkNoProject`: the file was checked without the settings of the project. -/
  | noProject
  /-- `check: - (unsaved)`: the buffer has unsaved changes. -/
  | unsaved
  /-- `checkTextChanged`: the acceptance is of another version of the text. -/
  | textChanged
  /-- `checkNotConfirmed`: no finished check of this text is on record. -/
  | notConfirmed
  /-- The label with `partial` in the place of its `✓`: the file has an error, and the re-check
  covers only the declarations that elaborated. -/
  | partialTick
  deriving BEq, DecidableEq, Repr, Inhabited

/-- How the check item shows its label. Two kinds of label state an acceptance:

* A label with a `✓` (`hasTick`) shows as it is only under the rule of the tick
  (`EditorDoc.recheckAccepted`). The double tick of the tab follows this rule.
* The counts of a file that the re-check judged in part (`CheckRun.acceptedExcept`) show as they
  are only under the rule of the judged part (`EditorDoc.judgedAccepted`). This label has no tick:
  `check: partly judged: con-leche accepted N, M not judged`. The tick of the gutter follows this
  rule.

Such a label takes another form in these cases, in this order:

* for a file checked without the settings of the project (`EngineRun.noProject`): `noProject`;
* with unsaved edits: `unsaved`;
* when its rule does not hold and the accepted text is a different version: `textChanged`;
* when its rule does not hold for another reason, such as no finished check of this text on record:
  `notConfirmed`;
* with an error in the file, a tick label: `partialTick`.

Every other label shows as it is. IDEiL reads from the data of the item (`State.checkRun`) which
label is an acceptance, and it reads the tick from the label. -/
def checkForm (s : State) : CheckForm :=
  let tick := hasTick s.checkLabel
  let part := s.checkRun matches .acceptedExcept ..
  if !tick && !part then .asIs
  else if s.engineRun matches .noProject _ then .noProject
  else if s.dirty then .unsaved
  else if !(if tick then s.cur.recheckAccepted (s.verdictOf s.cur)
            else s.cur.judgedAccepted (s.verdictOf s.cur)) then
    match (s.verdictOf s.cur).check with
    | some (.accepted, g) | some (.acceptedExcept .., g) =>
      if g != s.cur.editGen then .textChanged else .notConfirmed
    | _ => .notConfirmed
  else if tick && s.diagnostics.any (·.severity == .error) then .partialTick
  else .asIs

/-- The engine item of the bar: `State.engineLabel`, or while the CAD layout speaks plain words
(`State.plainWords`) what the engine does for the part. The kind of the engine, its process and its
memory are then in the item's tooltip alone. -/
def engineShown (s : State) : String :=
  if !s.plainWords then s.engineLabel else
  match s.engineRun with
  | .none => "not computing"
  | .restricted => "folder not trusted"
  | .busy | .awaitingLake => "reading the part"
  | .ready => if s.engineLabel.contains computingTag then "computing" else "ready"
  | .stopped => "stopped"
  | .noProject _ => "ready, without the project's settings"
  | .unconfirmed _ | .unread | .seen | .uncovered _ => "not confirmed"

/-- The check label as shown, in the form that `checkForm` decides. Only the form `asIs` shows the
label's `✓`. The other forms are fixed texts without one, and `partialTick` puts `partial` in the
place of each tick (`tickGlyphs`). While the CAD layout speaks plain words (`State.plainWords`) the
item is there only for a file that the check refused or did not judge, and it is empty else: the
ticks of the theorems are at their rows. -/
def checkShown (s : State) : String :=
  let told := s.checkRun matches .rejected _ | .declined _ | .failed _ | .noAnswer _
  if s.plainWords && !told then "" else
  match checkForm s with
  | .asIs => s.checkLabel
  | .noProject => checkNoProject
  | .unsaved => "check: - (unsaved)"
  | .textChanged => checkTextChanged
  | .notConfirmed => checkNotConfirmed
  | .partialTick => tickGlyphs.foldl (fun l c => l.replace c.toString "partial") s.checkLabel

/-- The language part of the plain status bar (` | Markdown`), only for tabs that are not Lean. The
bar of a Lean tab stays as it was, and the chrome bar always shows `{} <language>`. -/
def statusLangPart (s : State) : String :=
  if s.cur.lang == .lean || s.cur.kind != .text then "" else " | " ++ s.cur.lang.name

/-- The hint of the status bar for F1, which opens the command palette (as F1 does in VS Code). A
press on the hint also opens the palette (`RunChrome.StatusHit.help`). -/
def f1Hint : String := "F1 commands"

/-- The status bar. The path is made shorter (from the left) so that the cursor position and the
engine and check labels always fit. `f1Hint` is added at the end when there is space. -/
def statusPlain (s : State) (slot? : Option (Nat × Bool) := none) : String :=
  -- several tabs: `[2/3]` after the name; one document: no counter. The counter is dropped
  -- first when the bar is too narrow (the tab bar shows the tabs anyway)
  let tabs := if s.docs.size > 1 then s!"  [{s.active + 1}/{s.docs.size}]" else ""
  -- the focused group (` G1` / ` G2`) after the counter while split
  let tabs := if s.isSplit then (if tabs.isEmpty then "  " else tabs ++ " ") ++
    s!"G{s.activeGroup + 1}" else tabs
  let nameW? := slot?.map (·.1)
  -- the chrome bar's slot also says whether the counter is kept
  match slot? with
  | some (_, keep) => statusTextWith s (if keep then tabs else "") nameW?
  | none =>
  let full := statusTextWith s tabs nameW?
  if tabs.isEmpty || full.length ≤ s.cols then full else statusTextWith s "" nameW?
where
  statusTextWith (s : State) (tabs : String) (nameW? : Option Nat) : String :=
    let p := s.buf.cur
    let dirty := if s.dirty then "*" else ""
    -- a file of IDEiL's own source opened from the manual says so
    let ownSrc := !s.ownSourceRoot.isEmpty && s.doc.path.toString.startsWith s.ownSourceRoot
    let ro := if !s.readOnly then "" else if ownSrc then " [read-only: IDEiL source]"
      else " [read-only]"
    -- a diff tab counts its changes (F8 / Shift-F8 go through them)
    let ro := match s.cur.kind.diff? with
      | some d => let n := d.changeStarts.size; s!"{ro}  {n} change{if n == 1 then "" else "s"}"
      | none => ro
    let mid := s!"{tabs}{ro}  Ln {p.line + 1}, Col {p.col + 1}  "
    -- the supervised engine's ` (pid N) rss=NM` is shown only when the whole bar fits
    -- with it (full file name included); otherwise the label is cut before it and the rules
    -- below apply as for any other label
    let engFull := engineShown s
    let engShort := match engFull.splitOn " (pid " with
      | a :: _ :: _ => a
      | _ => engFull
    let shown := checkShown s
    let items (eng check : String) : String :=
      if check.isEmpty then s!"| {eng}" else s!"| {eng} | {check}"
    let fullRight := items engFull shown
    let fixedWidth := "IDEiL  ".length + dirty.length + mid.length
    let base := (System.FilePath.mk s.doc.displayName).fileName.getD s.doc.displayName
    let minName := min (base.length + 1) 16
    let fixes := s.fixesStatus
    let fixPart := if fixes.isEmpty then "" else s!" | {fixes}"
    -- Reserve the shortcut when the file name and the qualified verdict can still fit.
    -- In a narrower bar the check takes precedence, even over the shortcut.
    let compact := items engShort (compactCheck shown)
    let reserve := if fixedWidth + nameW?.getD minName + compact.length + fixPart.length ≤ s.cols
      then fixPart.length else 0
    let eng := if fixedWidth + s.doc.displayName.length + fullRight.length + reserve ≤ s.cols
      then engFull else engShort
    let right := items eng shown
    -- Keep details such as elapsed time when there is room beside the path's tail.
    let right := if fixedWidth + right.length + 16 + reserve ≤ s.cols then right else compact
    let fixed := fixedWidth + right.length + reserve
    -- the chrome bar passes the file label's slot (`nameW?`), so the name does not
    -- change with the engine text
    let name :=
      shortenPath s.doc.displayName (nameW?.getD (max (s.cols - fixed) minName))
    let base := s!"IDEiL  {name}{dirty}{mid}{right}"
    -- ` | 1 fix (Alt-Enter)` when it fits (before the git part and the help hint)
    let base := if !fixPart.isEmpty && base.length + fixPart.length ≤ s.cols then base ++
      fixPart else base
    -- ` | ⑂ main` only when the whole status fits with it (it is dropped first)
    let gitPart := if s.git.branch.isEmpty then "" else s!" | ⑂ {s.git.branch}"
    let base := if !gitPart.isEmpty && name == s.doc.displayName && eng == engFull &&
        right == items eng shown &&
          base.length + gitPart.length ≤ s.cols
      then base ++ gitPart else base
    -- ` | ? N sorries` after the git part when it fits (dropped before git)
    let soPart := let t := Chrome.sorryItem s.sorries; if t.isEmpty ||
      s.prefs.chrome.statusItems then "" else " | " ++ t
    let base := if !soPart.isEmpty && base.length + soPart.length ≤ s.cols then base ++ soPart else
      base
    -- ` | Markdown` for a non-Lean tab when it fits (dropped first)
    let langPart := statusLangPart s
    let base := if !langPart.isEmpty && base.length + langPart.length ≤ s.cols then base ++
      langPart else base
    -- ` | blueprint [:port]` when the workspace has one and it fits (dropped before git)
    let bpPart := let b := Chrome.blueprintPlain (Chrome.bpOf s); if b.isEmpty ||
      s.prefs.chrome.statusItems then "" else " | " ++ b
    let base := if !bpPart.isEmpty && base.length + bpPart.length ≤ s.cols then base ++ bpPart else
      base
    let help := " | " ++ f1Hint
    if base.length + help.length ≤ s.cols then base ++ help else base

/-- The engine label's room when the chrome bar's file label slot is decided: the
longest label seen in practice (`external ◦ L1 [v4.34.1] (updating…)` is 35). -/
def chromeEngineReserve : Nat := 36

/-- The width of the slot for the file label of the chrome bar (`left`: `Chrome.statusLeft`). It is
the width of the name (and if the tab counter is kept) as `statusPlain` shows them in this case:

* each right item is dropped;
* the engine label (without its ` (pid N) rss=NM` tail) gets `chromeEngineReserve` cells.

The width depends on the window width, the left items, the tab counter, the cursor item and the
check label. It does not depend on the engine text. Thus the label (`…/Defs.lean` or
`RokickiConstant/Defs.lean`) does not move when the engine updates. -/
def chromeNameSlot (s : State) (left : String) : Nat × Bool :=
  let dn := s.doc.displayName
  let eng := match s.engineLabel.splitOn " (pid " with | a :: _ :: _ => a | _ => s.engineLabel
  let eng := eng ++
    String.ofList (List.replicate (chromeEngineReserve - min chromeEngineReserve eng.length) ' ')
  let r := { s with git := { s.git with branch := "" }, engineLabel := eng,
                    cols := s.cols - min s.cols (left.length + 2) }
  let t := statusPlain r
  -- the widest `shortenPath dn w` that the reference bar shows right after `IDEiL  `, and
  -- whether it kept the tab counter (`  [i/n]`, dropped first when the bar is narrow)
  let w := ((List.range (dn.length + 1)).reverse.find? fun w =>
    (t.splitOn ("IDEiL  " ++ shortenPath dn w)).length > 1).getD dn.length
  (w, s.docs.size ≤ 1 || (t.splitOn s!"  [{s.active + 1}/{s.docs.size}]").length > 1)

/-- `IDEiL  ⑂ main  ⊗ 2 ⚠ 0  name  Ln …  | engine | …  Spaces: 2  UTF-8  LF  {} lean4`. The branch
moves to the left. The right items (Spaces, UTF-8, LF, `{} lean4`) are dropped before the file name
is made shorter. -/
def statusChrome (s : State) : String := Id.run do
  let left := Chrome.statusLeft s
  let s0 := { s with git := { s.git with branch := "" } }
  let ps := Chrome.statusRightParts s
  let mut best := ""
  -- the `N fixes` part is dropped last: first look for a bar that keeps it
  -- (dropping Spaces / UTF-8 / LF / `{} lean4` as needed), then for one without it
  let fixes := s.fixesStatus
  -- the file label's slot is fixed per layout (`chromeNameSlot`): the bars below keep it, so
  -- the label and the items after it up to the engine label do not move as the engine text
  -- changes length; only a bar that does not fit with it at all shortens the name further
  -- (`slot?` none: the name as short as the bar needs)
  let slot := chromeNameSlot s left
  let mut found := false
  for slot? in [some slot, none] do
    let shown := match slot? with
      | some (w, _) => shortenPath s.doc.displayName w
      | none => s.doc.displayName
    for needFix in (if fixes.isEmpty then [false] else [true, false]) do
      found := false
      for k in [0:ps.size + 1] do
        let right := if k == ps.size then "" else "  " ++
          "  ".intercalate (ps.extract k ps.size).toList
        -- when the bar is too wide with the supervised engine's ` (pid N) rss=NM`
        -- tail (which `fitStatus` drops first anyway), try it without the tail
        let short := match s0.engineLabel.splitOn " (pid " with
          | a :: _ :: _ => some { s0 with engineLabel := a }
          | _ => none
        for s1 in [s0] ++ short.toList do
          let core :=
            statusPlain { s1 with cols := s.cols - min s.cols (left.length + 2 + right.length) }
              slot?
          let core := if core.endsWith (" | " ++ f1Hint) then
            (core.dropEnd (" | " ++ f1Hint).length).toString else core
          -- the right items carry `{} <language>`
          let lp := statusLangPart s
          let core := if !lp.isEmpty && core.endsWith lp then (core.dropEnd lp.length).toString else
            core
          let t := if core.startsWith "IDEiL  " then
              "IDEiL  " ++ left ++ "  " ++ (core.drop "IDEiL  ".length).toString ++ right
            else core ++ right
          if s1.engineLabel == s0.engineLabel then best := t
          if Ideil.Term.listWidth t.toList ≤ s.cols && (t.splitOn shown).length > 1 &&
              (!needFix || (t.splitOn fixes).length > 1) then
            best := t
            found := true
            break
        if found then break
      if found then break
    if found then break
  let help := " | " ++ f1Hint
  if Ideil.Term.listWidth best.toList + help.length ≤ s.cols then return best ++ help
  return best

/-- Status bar: `statusPlain`, or with `prefs.chrome.statusItems` `statusChrome`. -/
def statusText (s : State) : String :=
  -- in the GUI one cell of padding, so the first item clears the window's rounded
  -- bottom-left corner
  let pad := if s.isGui then " " else ""
  let raw := pad ++ if s.prefs.chrome.statusItems then statusChrome s else statusPlain s
  let bar := fitStatus raw s.cols
  -- A separate acceptance needs its qualification even when the last full item dropped.
  -- Keep only preceding items that fit beside the verdict and its cause.
  if !s.checkLabel.startsWith "check: partial · " || checkForm s != .asIs || s.plainWords ||
      bar.contains "| check: partial " then bar
  else
    let verdict := compactCheck s.checkLabel
    let tail := " | " ++ verdict
    let room := s.cols - Ideil.Term.listWidth tail.toList
    let head := fitStatus bar room
    if head.isEmpty || Ideil.Term.listWidth head.toList > room then fitStatus verdict s.cols
    else head ++ tail
where
  /-- A bar that is still wider than `cols` first loses the supervised ` (pid N) rss=NM` tail. Then
  it loses full items from the right, cut at the last ` | ` or two-space separator that fits. It
  never loses a label in the middle. -/
  fitStatus (t : String) (cols : Nat) : String := Id.run do
    if Ideil.Term.listWidth t.toList ≤ cols then return t  -- cells (`▤` is wide)
    let t := match t.splitOn " (pid " with
      | a :: b :: rest =>
        let tail := " (pid ".intercalate (b :: rest)
        let afterPid := (tail.dropWhile (· != ')')).drop 1 |>.toString
        let afterRss := if afterPid.startsWith " rss=" then
            ((afterPid.drop 5).dropWhile (fun c => c != ' ')).toString else afterPid
        a ++ afterRss
      | _ => t
    if Ideil.Term.listWidth t.toList ≤ cols then return t
    let cs := t.toList.toArray
    let mut cut := 0
    for i in [0:min cols cs.size] do
      if cs[i]! == ' ' && (cs[i + 1]? == some '|' || cs[i + 1]? == some ' ') then cut := i
    if cut == 0 then return String.ofList (cs.extract 0 cols).toList
    return String.ofList (cs.extract 0 cut).toList

/-- The rows that the message can take (the bottom row is the message line). -/
def maxMessageRows : Nat := 3

/-- The text color of the message line (that of `Theme.dark`, kept for callers). -/
def messageFg : Severity → Color := Theme.messageFgDefault

/-- The rows of the message line for a message whose text on one line is `full`, and the column
where they start. `more` means that `full` is only the start of a longer message. There are at most
`cap` rows of `cols` cells. The start column is right of column `x0` (a side bar on the left) when
the rows take more than one row and `cols - x0 ≥ 20`. Else it is 0.

A message that fits is shown fully. If it does not fit, it is shown in its short form `short?`
(`State.shortOf?`, which gives its qualification first) when it has one. A text that still does not
fit ends its last row with `…`. Notifications: Show Recent Messages shows the full message. -/
def messageRows (full : String) (more : Bool) (short? : Option String) (cols cap x0 : Nat) :
    Nat × Array String :=
  let cap := max 1 cap
  let lay (t : String) : Nat × Array String :=
    let ps := wrapLine cols t
    if cap > 1 && ps.size > 1 && x0 > 0 && cols - min cols x0 ≥ 20 then
      (x0, wrapLine (cols - x0) t)
    else (0, ps)
  let (x, ps) := lay full
  if !more && ps.size ≤ cap then (x, ps) else
  let (more, (x, ps)) := match short? with
    | some sh => (false, lay (oneLine sh))
    | none => (more, (x, ps))
  if !more && ps.size ≤ cap then (x, ps) else
  let n := min ps.size cap
  let w := cols - min cols x
  let tail := (ps.getD (n - 1) "").trimAsciiEnd.copy
  let last := if Ideil.Term.listWidth tail.toList + 1 ≤ w then tail ++ "…"
    else ellipsize tail (w - min w 1)
  (x, (ps.extract 0 (n - 1)).push last)

/-- The message line: a transient message, else the diagnostic at the cursor. A long message wraps
onto up to 3 rows. These rows grow upwards over the editor. They never go over the row of the
cursor, or over a side bar on the left. The message then wraps right of the side bar. A message that
does not fit is shown as `messageRows` says: its short form, else cut with `…`. -/
def drawMessage (scr : Screen) (s : State) (l : Layout) : Screen := Id.run do
  let th := s.theme
  let cols := l.message.w
  let msgRow := l.message.y
  let mut scr := scr
  -- the rows shown never take more than this much of a long message
  let take := cols * (maxMessageRows + 2)
  let msg? : Option (String × Bool × Option String × Style) :=
    if !s.message.isEmpty then
      let confirming := match s.mode with | .confirmQuit | .confirmClose _ => true | _ => false
      let t := prefixOf s.message take
      some (oneLine t, t.utf8ByteSize < s.message.utf8ByteSize, s.shortOf? s.message,
        if confirming then th.confirm else {})
    else
      let cur := s.buf.cur
      let ds := s.diagsOnLine cur.line
      -- prefer the diagnostic under (or just before) the cursor, else the most
      -- severe one on the line
      let under (d : Diag) := d.covers cur.line cur.col ||
        (cur.col > 0 && d.covers cur.line (cur.col - 1))
      (ds.find? under <|> ds[0]?).map fun (d : Diag) =>
        let t := prefixOf d.message take
        (s!"{d.severity.word}: {oneLine t}", t.utf8ByteSize < d.message.utf8ByteSize, none,
          ({ fg := th.messageFg d.severity } : Style))
  -- nothing to say and no room for `| F1 commands` in the status bar (or no status bar): a dim
  -- hint on the right of the message line, so the palette is discoverable at 80 columns; with
  -- the status bar hidden and no tab bar, the file's check state (`TabCheck.mark`) before it
  let hidden := l.status.isEmpty
  if msg?.isNone && s.mode == .normal && (hidden || !(statusText s).endsWith f1Hint) &&
      cols ≥ 20 then
    let mark := if hidden && l.tabBar.isEmpty then
      ((s.tabCheckShown? s.active).map (·.mark ++ "  ")).getD "" else ""
    let hint := mark ++ f1Hint
    let w := Ideil.Term.listWidth hint.toList
    scr := scr.putStr msgRow (cols - min cols (w + 1)) hint th.dim
    if !mark.isEmpty then
      if let some c := s.tabCheckShown? s.active then
        if let some st := c.style? th then
          scr := scr.putStr msgRow (cols - min cols (w + 1)) c.mark st
  if let some (text, more, short?, st) := msg? then
    let curRow := if s.folded then ((s.viewRows l.text.h).rowOf? s.buf.cur.line).getD 0
      else s.buf.cur.line - s.scrollLine
    -- with the find bar open the message keeps to its own row (the bar sits above it)
    -- and the editor keeps at least as many rows as the message covers
    let cap := if l.find.h > 0 then 1 else
      max 1 (min (min maxMessageRows (l.text.h - curRow)) ((l.text.h + 1) / 2))
    -- a message on more than one row grows over the editor only: right of the side bar, whose
    -- last rows (the OUTLINE section's last symbols) it would hide
    let x0 := if l.sidebar.w > 0 && l.sidebar.x == 0 then min (l.sidebar.x + l.sidebar.w) cols
      else 0
    let (x0, pieces) := messageRows text more short? cols cap x0
    let n := max 1 (min pieces.size cap)
    for i in [0:n] do
      let row := msgRow + 1 + i - n
      if row == msgRow then scr := scr.fill row 0 cols Cell.blank
      else scr := scr.fill row x0 (cols - x0) Cell.blank
      scr := scr.putStr row x0 (pieces.getD i "") st
  return scr

/-- The pieces of the status text: `(first cell column, cell width, text)`. The text is cut at `|`
(a piece of its own) and at runs of two or more spaces. Single spaces stay in a piece. -/
def statusPieces (t : String) : Array (Nat × Nat × String) := Id.run do
  let cs := t.toList.toArray
  let mut out : Array (Nat × Nat × String) := #[]
  let mut cur := ""
  let mut start := 0
  let mut col := 0
  for i in [0:cs.size] do
    let c := cs[i]!
    let w := charWidth c
    let sep := c == '|' || (c == ' ' && (cs[i + 1]? == some ' ' || (i > 0 && cs[i - 1]! == ' ')))
    if sep || (c == ' ' && cur.isEmpty) then
      let t := cur.trimAsciiEnd.toString
      if !t.isEmpty then out := out.push (start, listWidth t.toList, t)
      cur := ""
      if c == '|' then out := out.push (col, 1, "|")
    else
      if cur.isEmpty then start := col
      cur := cur.push c
    col := col + w
  let t := cur.trimAsciiEnd.toString
  if !t.isEmpty then out := out.push (start, listWidth t.toList, t)
  return out

/-- The slot that a status bar item `t` is drawn in when it is not an ordinary item. These are the
`statusBarItem.error*`, `warning*` and `prominent*` items of VS Code. The first word of the item
tells which item it is. The slot comes from what the engine reports as data (`State.engineRun`,
`checkRun`). The check state of the tabs reads the same facts. The slots are these:

* the engine item of a restricted folder: prominent (the Restricted Mode item of VS Code);
* the engine item of a stopped engine: error;
* the engine item of an engine that finished without the settings of the project, or with inputs
  that IDEiL cannot all watch: warning;
* a re-check that rejected: error;
* a re-check that declined, gave no answer or ended without a verdict: warning. -/
def statusItemSlot? (s : State) (t : String) : Option ThemeSlot :=
  let word := (s.engineLabel.takeWhile (· != ' ')).toString
  if t.startsWith "engine:" || (s.plainWords && t == engineShown s) ||
      (!word.isEmpty && (t == word || t.startsWith s!"{word} ")) then
    match s.engineRun with
    | .restricted => some .statusItemProminent
    | .stopped => some .statusItemError
    | .noProject _ | .uncovered _ => some .statusItemWarning
    | _ => none
  else if t.startsWith "check:" then
    match s.checkRun with
    | .rejected _ => some .statusItemError
    | .declined _ | .failed _ | .noAnswer _ => some .statusItemWarning
    | _ => none
  else none

/-- The status bar: `statusText` on the status row in the `status` style. The error, warning and
prominent items (`statusItemSlot?`) are in the colors of their slots. -/
def drawStatus (scr : Screen) (s : State) (l : Layout) : Screen := Id.run do
  let bar := s.theme.status
  let t := statusText s
  let mut scr := (scr.fill l.status.y 0 l.status.w { ch := ' ', style := bar }).putStr l.status.y 0
    t bar
  for (col, w, piece) in statusPieces t do
    if let some k := statusItemSlot? s piece then
      -- the slot's colours, unreversed; a theme without them keeps the bar's look
      let ks := s.theme.get k
      let st : Style := if ks.fg == .default && ks.bg == .default then bar else
        { fg := ks.fg, bg := ks.bg, bold := bar.bold }
      for x in [col:min (col + w) l.status.w] do
        scr := scr.modifyStyle l.status.y x fun _ => st
  return scr

end Ideil.UI
