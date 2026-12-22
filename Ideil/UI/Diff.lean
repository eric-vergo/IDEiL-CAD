/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Edit.Diff
import Ideil.UI.DeclStatus
import Ideil.UI.Image
import Ideil.Core.Text
import Ideil.Core.Url  -- a web page's fragment
import Ideil.UI.WebPolicy  -- what a page may make IDEiL do
import Ideil.Core.Url
import Ideil.UI.WebPolicy

/-!
# Tab kinds, diff documents and the Comparator audit: pure data

* `DocKind` is what a tab shows: text, a diff, the theme editor, the Welcome page, an image, a
  Markdown preview or a web page. A web page is a `WebTab`, with the last state of the native views
  (`WebSync`).
* `DiffData` is what a side-by-side diff tab shows (`DocKind.diff` on `EditorDoc.kind`). Its
  buffer holds the right-hand line of each row (`DiffData.bufferLines`). Thus the scroll, the
  cursor, `Ln N` and the movement keys work as in a text tab.
* `Comparator.compare` checks the `UIAuditDecl`s of a Solution against those of the Challenge.
  These conditions apply:
  * each Challenge declaration must be in the Solution under the same name with the same type;
  * no Solution declaration can use `sorry`;
  * no Solution declaration can use an axiom other than `propext`, `Classical.choice` and
    `Quot.sound`.

  The report is a verdict row and one row for each declaration (`PanelTab.audit`).
  `ComparatorRun` and `AuditCacheEntry` hold an audit in progress and the answers that it
  collected.

## References

* `docs/design/second-checker.md`: diff tabs and the audit.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Edit

/-- A side-by-side diff: the left and right texts (lines) and their alignment. -/
structure DiffData where
  /-- The title of the left side. -/
  leftTitle : String
  /-- The title of the right side. -/
  rightTitle : String
  /-- The lines of the left text. -/
  left : Array String
  /-- The lines of the right text. -/
  right : Array String
  /-- The aligned rows (each names a left line, a right line, or both). -/
  rows : Array DiffRow
  /-- True if the middle was too large for the LCS and is aligned line by line. -/
  truncated : Bool := false
deriving BEq, Inhabited

/-- A web tab (`DocKind.web`, see `Ideil/UI/RunWebTab.lean`). `State.webTabs` holds the live copy,
and IDEiL refreshes the copy of the doc on each change. -/
structure WebTab where
  /-- The id of its native view. -/
  id : Nat
  /-- The page shown (followed on the `done` event of the view). -/
  url : String
  /-- The title of the page. -/
  title : String := ""
  /-- True if the page is in its own window. -/
  detached : Bool := false
  /-- Each load that the reducer asks for increments it, and sets the new `url`. The shell then
  calls `webViewLoad`. -/
  loadSeq : Nat := 0
  /-- True if the last load of `url` failed. Then the view shows an error page, and ⟳ loads `url`
  again instead of a reload of that page. -/
  failed : Bool := false
  /-- True if the page has back history (the `hist` event of the native view). If false, the toolbar
  dims ◀. -/
  canBack : Bool := false
  /-- True if the page has forward history. If false, the toolbar dims ▶. -/
  canForward : Bool := false
  /-- The Lean declarations of page `declsPage`: the `id` of each blueprint node with its
  `data-lean-decls` names, in page order. The `Lean` of the toolbar jumps to them. It is dimmed on
  a page without any. -/
  decls : Array (String × Array String) := #[]
  /-- The page that `decls` describes (a URL without its fragment). It is empty when the page is not
  known yet. -/
  declsPage : String := ""
  /-- True if the user pressed `Lean` before `decls` were known, so that the answer acts. -/
  declsWanted : Bool := false
  /-- The base of the IDEiL site (manual, blueprint) that the tab was opened on (`""`: none). Its
  pages show their path in the site (`WebLocation.shown`). -/
  site : String := ""
  /-- The presses of the page, and the jumps and external opens that they permitted (`WebGate`). -/
  gate : WebGate := {}
  /-- The page that a navigation of the tab itself goes to (the `nav` event of the view for a page
  other than `url`). It is kept until the load ends (`done`, `fail`). `""` means none. A link of the
  page acts only when both pages can send it (`WebSource.allows`). -/
  navTo : String := ""
  /-- True if a load that the reducer asked for (the open of the tab, `loadSeq`) is not finished
  yet. While this is true, the tab follows a redirect of that load to a different origin (the `open`
  of `State.webTabMsg`). -/
  loading : Bool := true
deriving Repr, BEq, Inhabited

namespace WebTab

/-- A URL without its fragment. -/
def pageOf (url : String) : String := (url.splitOn "#").headD url

/-- The fragment of a URL, percent-decoded (`""`: none). -/
def fragOf (url : String) : String :=
  match url.splitOn "#" with
  | _ :: f :: _ => (Ideil.Core.Url.percentDecode f).getD f
  | _ => ""

/-- The declarations that the `Lean` of the toolbar jumps to (`decls` known for this page). They
are those of the node that the fragment of the URL names, else those of each node, in page order,
each one time. The node views of a dependency graph (ids `node=<label>`) count only when the
fragment names one. Without an open view, the graph page documents none. -/
def leanTargets (w : WebTab) : Array String :=
  if w.declsPage != pageOf w.url then #[] else
  let frag := fragOf w.url
  match w.decls.find? fun (i, _) => !frag.isEmpty && i == frag with
  | some (_, ns) => ns
  | none =>
    (w.decls.filter fun (i, _) => !i.startsWith "node=").foldl (fun acc (_, ns) =>
      ns.foldl (fun a n => if a.contains n then a else a.push n) acc) #[]

/-- True if `Lean` is off: the page is known to document no declaration. -/
def leanOff (w : WebTab) : Bool := w.declsPage == pageOf w.url && w.leanTargets.isEmpty

end WebTab

/-- What the GUI shell last told the native web views (`IdeilGui.WebSync`). -/
structure WebSync where
  /-- Live tabs: (id, detached, loadSeq). -/
  live : Array (Nat × Bool × Nat) := #[]
  /-- Shown in this frame: id and rect in window points. -/
  shown : Array (Nat × Nat × Nat × Nat × Nat) := #[]
  /-- The holes that the mask of each docked view has (overlay boxes in window points, flattened).
  These are the holes of the shown views, and the last holes given to a hidden view. -/
  holes : Array (Nat × Array Nat) := #[]
  /-- True if a modal overlay (menu, quick pick, dialog) was open. -/
  modal : Bool := false
  /-- The window size (points) for which `shown` was laid out. After a change, each view is shown
  again (in the meantime, AppKit resizes the docked views with the window). -/
  win : Nat × Nat := (0, 0)
deriving Repr, BEq, Inhabited

/-- What a tab shows. -/
inductive DocKind where
  /-- A text file (each file that is not one of the kinds below). -/
  | text
  /-- A side-by-side diff (read-only). -/
  | diff (d : DiffData)
  /-- The Color Theme editor. -/
  | themeEditor
  /-- The Welcome tab (`Ideil/UI/Welcome.lean`). -/
  | welcome
  /-- An image (read-only, see `Ideil.UI.RunImage`). -/
  | image (info : ImageInfo)
  /-- The Markdown preview of `src` (read-only, see `Ideil.UI.RunMarkdown`). -/
  | markdown (src : System.FilePath)
  /-- The CAD view of the solids of the Lean document `src` (read-only, see `Ideil.UI.RunCad`). -/
  | cad (src : System.FilePath)
  /-- A web page (read-only, see `Ideil.UI.RunWebTab`, the native view in the GUI). -/
  | web (w : WebTab)
  /-- The Library page (`Ideil/UI/Library.lean`). -/
  | library
deriving BEq, Inhabited

namespace DiffData

/-- The diff of `left` against `right`. -/
def make (leftTitle rightTitle : String) (left right : Array String) (cap : Nat := 4_000_000) :
    DiffData :=
  let r := Diff.diffWith left right cap
  { leftTitle, rightTitle, left, right, rows := r.rows, truncated := r.truncated }

/-- The buffer of the diff tab: the right-hand line of each row (`""` where the right has none). -/
def bufferLines (d : DiffData) : Array String :=
  let ls := d.rows.map fun r => match r.right with | some j => d.right.getD j "" | none => ""
  if ls.isEmpty then #[""] else ls

/-- The rows that are different. -/
def changedRows (d : DiffData) : Nat := (d.rows.filter (·.kind != .equal)).size

/-- The first row of each run of different rows (a "change"). -/
def changeStarts (d : DiffData) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:d.rows.size] do
    if d.rows[i]!.kind != .equal && (i == 0 || d.rows[i - 1]!.kind == .equal) then out := out.push i
  return out

/-- The change that F8 (`fwd`) or Shift-F8 goes to from row `cur`, with wraparound:
`(index, row)`. It is `none` when there are no changes. -/
def changeFrom? (d : DiffData) (cur : Nat) (fwd : Bool) : Option (Nat × Nat) :=
  let cs := d.changeStarts
  if cs.isEmpty then none else
  let i := if fwd then (cs.findIdx? (· > cur)).getD 0
    else ((cs.zipIdx.filter (·.1 < cur)).back?.map (·.2)).getD (cs.size - 1)
  some (i, cs[i]!)

end DiffData

/-- True if the tab is a diff. -/
def DocKind.isDiff : DocKind → Bool
  | .diff _ => true
  | _ => false

/-- The header information of the image tab. -/
def DocKind.image? : DocKind → Option ImageInfo
  | .image i => some i
  | _ => none

/-- True if the tab is an image. -/
def DocKind.isImage (k : DocKind) : Bool := k.image?.isSome

/-- The document of a CAD view tab. -/
def DocKind.cadSrc? : DocKind → Option System.FilePath
  | .cad p => some p
  | _ => none

/-- True if the tab is a CAD view. -/
def DocKind.isCad (k : DocKind) : Bool := k.cadSrc?.isSome

/-- The data of the web tab. -/
def DocKind.web? : DocKind → Option WebTab
  | .web w => some w
  | _ => none

/-- True if the tab is a web page. -/
def DocKind.isWeb (k : DocKind) : Bool := k.web?.isSome

/-- The data of the diff tab. -/
def DocKind.diff? : DocKind → Option DiffData
  | .diff d => some d
  | _ => none

/-! ### Comparator audit -/

/-- A row of the Audit tab. Enter jumps to `pos` in `path` (the Solution). -/
structure AuditRow where
  /-- The text of the row. -/
  text : String
  /-- True if the row passes (`✓`). -/
  ok : Bool
  /-- False if the row passed when the audit ran and the pass does not stand now (`·`). -/
  held : Bool := true
  /-- The file Enter jumps to (`""`: none). -/
  path : System.FilePath := ""
  /-- Where Enter jumps to in `path` (`none`: no jump). -/
  pos : Option Pos := none
deriving Repr, BEq, Inhabited

namespace Comparator

/-- The axioms that a Solution can use. -/
def stdAxioms : Array String := #["propext", "Classical.choice", "Quot.sound"]

/-- The name by which IDEiL matches a declaration. An auto-generated instance name carries the URI
of the file after `_external:`. This URI is different between the two files, so IDEiL cuts the
name there. -/
def key (n : String) : String :=
  let n := if n.startsWith "«" then (n.drop 1).toString else n
  ((n.splitOn "_external:").headD n)

/-- The axioms of `d` other than the standard three (and other than `sorryAx`, which is reported
as a sorry). -/
def extraAxioms (d : UIAuditDecl) : Array String :=
  d.axioms.filter fun a => !stdAxioms.contains a && a != "sorryAx"

/-- The main theorem of the Challenge: its last `theorem`, else its last declaration. -/
def mainOf (chal : Array UIAuditDecl) : Option UIAuditDecl :=
  (chal.filter (·.kind == "theorem")).back?.orElse fun _ => chal.back?

/-- The result of an audit. -/
structure Report where
  /-- True if each declaration of the Challenge is in the Solution under the same name with the same
  printed type. The declaration in the Solution must also be without `sorry` and without an axiom
  other than the standard three. Printed types can be equal for different terms. Thus the audit is a
  drafting aid, not `lake comparator`. -/
  ok : Bool
  /-- The verdict line (`✓ Printed statements match: …` or `✗ Solution differs: …`). It tells what
  was compared. A pass that does not stand now says so in place of the `✓`. -/
  verdict : String
  /-- The verdict row first, then one row for each declaration. -/
  rows : Array AuditRow
deriving Repr, Inhabited

/-- The words that a verdict starts with when the audit passed and the pass stands. -/
def passWords : String := "✓ Printed statements match"

/-- Compares the declarations `sol` of the Solution (in `solPath`) with the declarations `chal` of
the Challenge. `unheld?` is the reason why a pass does not stand now (`State.auditUnheld?`). Then no
row and no verdict has a `✓`. -/
def compare (chal sol : Array UIAuditDecl) (solPath : System.FilePath := "")
    (unheld? : Option String := none) : Report := Id.run do
  let chalKeys := chal.map (key ·.name)
  let nameW := min 40 ((chal ++ sol).foldl (fun m d => max m d.name.length) 4)
  let kindW := (chal ++ sol).foldl (fun m d => max m d.kind.length) 4
  let row (d : UIAuditDecl) (at? : Option UIAuditDecl) (ok : Bool) (why : String) : AuditRow :=
    let line := (at?.map fun a => toString (a.line + 1)).getD "-"
    let mark := if !ok then "✗" else if unheld?.isNone then "✓" else "·"
    { text := s!"{Ideil.Core.Text.padRight d.name nameW}  \
        {Ideil.Core.Text.padRight d.kind kindW}  {Ideil.Core.Text.padRight line 4}  \
        {mark}{if why.isEmpty then "" else " " ++ why}"
      ok, held := unheld?.isNone, path := solPath, pos := at?.map fun a => (⟨a.line, 0⟩ : Pos) }
  let mut rows : Array AuditRow := #[]
  let mut missing : Array String := #[]
  let mut mismatched : Array String := #[]
  let mut sorries : Array String := #[]
  let mut extra : Array String := #[]
  let mut used : Array String := #[]
  for c in chal do
    match sol.find? (key ·.name == key c.name) with
    | none =>
      -- a Solution declaration with the same type that the Challenge does not name: renamed?
      let ren := sol.find? fun d => d.typeText == c.typeText && d.kind == c.kind &&
        !chalKeys.contains (key d.name) && !used.contains d.name
      match ren with
      | some d =>
        used := used.push d.name
        missing := missing.push s!"{c.name} (renamed to {d.name}?)"
        rows := rows.push (row c (some d) false s!"missing (renamed to {d.name}?)")
      | none =>
        missing := missing.push c.name
        rows := rows.push (row c none false "missing in Solution")
    | some d =>
      used := used.push d.name
      let ax := extraAxioms d
      if d.typeText != c.typeText then
        mismatched := mismatched.push c.name
        rows := rows.push (row c (some d) false s!"type differs: {d.typeText}")
      else if d.hasSorry then
        sorries := sorries.push c.name
        rows := rows.push (row c (some d) false "uses sorry")
      else if !ax.isEmpty then
        extra := extra.push s!"{", ".intercalate ax.toList} (in {c.name})"
        rows := rows.push (row c (some d) false s!"extra axioms: {", ".intercalate ax.toList}")
      else rows := rows.push (row c (some d) true "")
  -- the Solution's own helpers: no sorry, no extra axioms
  let mut newAxioms : Array String := #[]
  for d in sol do
    if used.contains d.name then continue
    let ax := extraAxioms d
    -- an axiom the Solution declares is not a helper, and is reported once, where
    -- it is used (below: only an unused one gets its own entry)
    if d.kind == "axiom" then
      newAxioms := newAxioms.push d.name
      rows := rows.push (row d (some d) false "axiom (not in Challenge)")
      continue
    if d.hasSorry then
      sorries := sorries.push d.name
      rows := rows.push (row d (some d) false "helper uses sorry")
    else if !ax.isEmpty then
      extra := extra.push s!"{", ".intercalate ax.toList} (in {d.name})"
      rows := rows.push
        (row d (some d) false s!"helper, extra axioms: {", ".intercalate ax.toList}")
    else rows := rows.push (row d (some d) true "helper")
  let usedAx :=
    (chal ++ sol).foldl (fun acc d => if d.kind == "axiom" then acc else acc ++ d.axioms) #[]
  for a in newAxioms do
    unless usedAx.contains a do extra := extra.push s!"{a} (declared, unused)"
  let main? := mainOf chal
  let mainSol? := main?.bind fun m => sol.find? (key ·.name == key m.name)
  let ok := missing.isEmpty && mismatched.isEmpty && sorries.isEmpty && extra.isEmpty
  let verdict := if ok then
      let axs := match mainSol? with
        | some m => if m.axioms.isEmpty then "none" else ", ".intercalate m.axioms.toList
        | none => "none"
      let mainName := (main?.map (·.name)).getD "-"
      let what := match unheld? with
        | none => passWords
        | some why => s!"· Matched when the audit ran, not confirmed now ({why})"
      s!"{what}: {chal.size} declarations, 0 sorry, axioms of {mainName}: {axs}"
    else
      let parts :=
        (if missing.isEmpty then #[] else #[s!"missing: {", ".intercalate missing.toList}"]) ++
        (if mismatched.isEmpty then #[] else
          #[s!"type mismatch: {", ".intercalate mismatched.toList}"]) ++
        (if sorries.isEmpty then #[] else
          #[s!"{sorries.size} sorry ({", ".intercalate sorries.toList})"]) ++
        (if extra.isEmpty then #[] else #[s!"extra axioms: {"; ".intercalate extra.toList}"])
      s!"✗ Solution differs: {"; ".intercalate parts.toList}"
  let vrow : AuditRow := { text := verdict, ok, held := unheld?.isNone, path := solPath,
                           pos := mainSol?.map fun m => (⟨m.line, 0⟩ : Pos) }
  return { ok, verdict, rows := #[vrow] ++ rows }

end Comparator

end Ideil.UI

namespace Ideil.UI

/-- The identity and text generation of a tab, with its two line ending settings. -/
abbrev AuditVersion := Nat × Nat × Bool × Bool

/-- A Comparator audit that collects the declarations of the two files (`State.comparator?`). -/
structure ComparatorRun where
  /-- The Challenge file. -/
  challenge : System.FilePath
  /-- The Solution file. -/
  solution : System.FilePath
  /-- The tab that was active when the audit started (absolute path). -/
  returnTo : System.FilePath
  /-- The number of the audit: two audits that ask something have different numbers. -/
  number : Nat := 0
  /-- The `NavKind.audit` request in progress: the file, request id and input version. -/
  req? : Option (System.FilePath × Nat × AuditVersion) := none
  /-- True if IDEiL asked for the files that were not open (`Cmd.openFile`). -/
  openAsked : Bool := false
  /-- No engine can list declarations. Open only the diff, with this message. -/
  diffOnly? : Option String := none
  /-- The file that the audit waits for, and the `nowMs` when the wait started (tab switch or first
  request). The wait for an idle engine and an answer has the limit `waitCapMs`. -/
  waitFrom? : Option (System.FilePath × Nat) := none
  /-- The pair files that this audit opened (`Cmd.openFile`), each asked for one time. -/
  openedFor : Array System.FilePath := #[]
deriving Repr, BEq, Inhabited

/-- An answer for one input of the current audit. -/
structure AuditCacheEntry where
  /-- The file. -/
  path : System.FilePath
  /-- The tab and version at the request. -/
  version : AuditVersion
  /-- The declarations of the file. -/
  decls : Array UIAuditDecl
  /-- True if the engine answered with the file fully elaborated. `false` means that nothing came in
  the wait cap. Such an entry only finishes the audit that made it. -/
  ready : Bool := true
  /-- The error count from this audit elaboration. -/
  errors : Nat := 0
  /-- Why no verdict can rest on the imports of the file (`EngineUpdate.auditGap`). -/
  gap? : Option String := none
  /-- The files that the import read and the settings, as one number (`EditorDoc.importStamp?`). -/
  importStamp? : Option UInt64 := none
deriving Repr, BEq, Inhabited

namespace Comparator

/-- How long the audit waits for each file for an idle engine and an answer. The time in which only
Lake's answer is missing does not count: that question has a limit of its own. -/
def waitCapMs : Nat := 60000

/-- Why the two answers cannot give a verdict (`none`: compare them). A ✓ needs a Challenge that is
not empty and a Solution, both elaborated without errors, each over the imports that Lake names for
it now. -/
def incomplete? (chal sol : AuditCacheEntry) : Option String :=
  if let some why := chal.gap? then some s!"Challenge.lean: {why}"
  else if let some why := sol.gap? then some s!"Solution.lean: {why}"
  else if !chal.ready then some "engine answered nothing for Challenge.lean (still elaborating?)"
  else if chal.decls.isEmpty then some "Challenge.lean has no declarations"
  else if chal.errors > 0 then some s!"Challenge.lean has errors: {chal.errors}"
  else if !sol.ready then some "engine answered nothing for Solution.lean (still elaborating?)"
  else if sol.errors > 0 then some s!"Solution.lean has errors: {sol.errors}"
  else none

/-- The verdict of an audit that could not compare. -/
def incompleteVerdict (why : String) : String := s!"✗ Audit incomplete: {why}"

end Comparator

end Ideil.UI
