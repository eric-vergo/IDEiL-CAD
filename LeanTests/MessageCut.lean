/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.PixelChrome
import LeanTests.CodeSiteUi
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.Project.CodeSite

/-!
# A message cut to its rows never leaves its positive half alone

A message whose meaning rests on a qualification (the build message whose kernel replay accepted
the compiled build beside sources that changed since) is shown whole where it fits; where it does
not, the message line and the toast show its short form, which says the qualification first, and
a text still too long ends with `…`. The checks:

1. **The terminal** (`messageRows` through the whole frame, `render`): the build message as the
   reducer gets it after Blueprint: Open (`CodeSite.generatedMessage`, `AppMsg.codeSiteDone`), in
   both of its wordings (IDEiL's `qualifyReplay` and the generator's own line), at widths from 20
   to 200 columns and heights from 1 row (the find bar open) to 3: wherever the visible text holds
   "accep", it also holds the qualification; a cut text ends with `…`; at the widest size the
   message is whole and has no `…`. A long message without a short form ends with `…` too.
2. **The window** (`PxDialog.toasts`): the same message's toast at the widths `toastWrap` uses and
   in very small windows: the same property, and the toast's hover (`toastFull?`) gives the whole
   message exactly when the toast does not show it whole.
3. **The hover's rule** (`toastFull?`): a message holding a word longer than a line, cut by one
   character, has a hover; a message shown whole has none.
4. **The recent messages** (Notifications: Show Recent Messages): after the build message was
   replaced and the line cleared, the command opens a dialog holding the newest first and the whole
   build message; in the terminal its body is wrapped to the dialog and scrolls with Page Down when
   taller than the terminal; a press on the terminal's message line opens it too.
5. **The other qualified messages**: Verify This Build's short verdict and a declaration mark's
   press say their qualification first.
-/

namespace LeanTests.MessageCut

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check)
open LeanTests.CodeSiteUi (plain checked siteDir)

/-- The counts part of the build message in these checks. -/
def counts : String :=
  "12 declarations in 3 modules; 10 Lean complete, 2 with sorry"

/-- The replay clause in IDEiL's own wording (`qualifyReplay` of a bare acceptance). -/
def ownClause : String :=
  Ideil.Project.SiteGenerator.qualifyReplay
    "; kernel replay: accepted by both checkers, 1,509 constants" true

/-- The replay clause as the generator writes it beside a changed source. -/
def generatorClause : String :=
  "; kernel replay: both checkers accepted the compiled build (1,509 constants), not the \
    sources: they changed since that build (Demo.Basic in Demo/Basic.lean); build it again after \
    an edit"

/-- The visible text of rows: joined by a space, runs of blanks as one. -/
def flat (rows : Array String) : String :=
  " ".intercalate ((" ".intercalate rows.toList).splitOn " " |>.filter (!·.isEmpty))

/-- Whether `t` contains `p`. -/
def has (t p : String) : Bool := (t.splitOn p).length > 1

/-- The property: wherever "accep" is visible, the qualification is visible too. -/
def qualified (t : String) : Bool :=
  !has t "accep" || has t "sources changed" || has t "not the sources" ||
    has t "they changed since that build"

/-- The reducer's state after Blueprint: Open generated the site with `message` and `short` and
the site was opened (as `LeanTests.SiteGenerator`'s message check drives it), on `base`. -/
def opened (base : State) (message short : String) : State :=
  let (s, _) := LeanTests.Support.cmd base .blueprintOpen
  let (s, _) := checked s none
  let (s, _) := LeanTests.Support.evs s
    [.app (.codeSiteDone "/w/proj" true false message (some siteDir) short)]
  let (s, _) := LeanTests.Support.evs s
    [.app (.siteServed siteDir (some "http://127.0.0.1:8200/") "")]
  s

/-- The message line's rows of a terminal frame: the message row and the rows above it that the
message took (those whose text is not the editor's). -/
def messageText (s : State) : String :=
  let l := layout s
  let scr := render s s.cols s.rows
  flat ((List.range (min 4 (l.message.y + 1))).reverse.toArray.map fun k =>
    scr.rowText (l.message.y - k))

private def terminal (check : Check) : IO Unit := do
  for clause in [ownClause, generatorClause] do
    let (msg, short) := Ideil.Project.CodeSite.generatedMessage counts clause ""
    check "terminal: the qualified build message comes with a short form that leads with it"
      (!short.isEmpty && qualified short &&
        (Ideil.Project.SiteGenerator.replayShort? clause).isSome) short
    let s0 := { opened plain msg short with isGui := false }
    check "terminal: the build message is on the message line with its short form"
      (s0.message == msg && s0.shortOf? msg == some short) s0.message
    let mut bad : Array String := #[]
    for cols in [20, 24, 30, 36, 40, 48, 60, 72, 80, 100, 120, 160, 200] do
      for rows in [8, 10, 12, 16, 24, 40] do
        for find in [false, true] do
          let s := { s0 with cols, rows }
          let s := if find then (update s (.app (.command .find))).1 else s
          let s := { s with message := msg }
          let t := messageText s
          let cut := !has t "build it again after"
          if !qualified t || (cut && !has t "…" && !has t "only the compiled build") then
            bad := bad.push s!"{cols}×{rows}{if find then " find" else ""}: {t}"
    check "terminal: at every size the visible text never says accepted without its \
        qualification, and a cut text ends with …"
      bad.isEmpty s!"{bad.extract 0 3}"
    let wide := { s0 with cols := 400, rows := 40 }
    check "terminal: in a wide terminal the message is shown whole, without …"
      (has (messageText wide) "build it again after" && !has (messageText wide) "…")
      (messageText wide)
  -- a long message without a short form ends its last row with …
  let long := "Saved " ++ String.join (List.replicate 60 "word ") ++ "END"
  let s := { plain with message := long, cols := 80, rows := 24, isGui := false }
  let t := messageText s
  check "terminal: a long message without a short form is cut with … on its last row"
    (has t "…" && !has t "END" && (messageRows long false none 80 3 0).2.size == 3) t

private def window (check : Check) : IO Unit := do
  for clause in [ownClause, generatorClause] do
    let (msg, short) := Ideil.Project.CodeSite.generatedMessage counts clause ""
    let mut bad : Array String := #[]
    for (ww, wh) in [(1440, 900), (1100, 800), (800, 700), (600, 700), (420, 700), (1100, 160),
        (800, 140), (600, 120), (420, 110), (320, 100), (240, 100), (1100, 104)] do
      let s := PixelChrome.guiDocs ww wh #["/w/a.lean"]
      let s := { s.withMessageShort msg short with message := msg }
      match (PxDialog.toasts s).find? (·.stack?.isNone) with
      | none => pure ()
      | some t =>
        let txt := flat t.lines
        let whole := has txt "build it again after"
        let hover := PxDialog.toastFull? s "toast"
        if !qualified txt || (whole != t.whole) || (hover == none) != t.whole ||
            (!whole && hover != some msg) then
          bad := bad.push s!"{ww}×{wh}: {t.lines} {t.whole} {hover.isSome}"
    check "window: at every size the toast never says accepted without its qualification; its \
        hover gives the whole message exactly when the toast does not show it whole"
      bad.isEmpty s!"{bad.extract 0 3}"

private def hoverRule (check : Check) : IO Unit := do
  let s := PixelChrome.guiDocs 1100 800 #["/w/a.lean"]
  let m := s.uiMetrics
  let tw := min 450 (1100 - 20) - 36 - 16 - 26
  -- a word one character wider than a toast line: it is broken, and the message needs 4 lines
  let mut word := ""
  for _ in [0:400] do
    if m.widthPt PxDialog.font 400 word > tw then break
    word := word ++ "x"
  let msg := s!"Saved {word}"
  let t3 := PxDialog.toastFit s msg tw 1
  check "hover: a message whose long word is cut by one character is not shown whole"
    (!t3.2 && (t3.1.back?.any (·.endsWith "…"))) s!"{t3}"
  -- copies of that word, in windows of every height: each toast that does not show its message
  -- whole has the whole message as its hover, also where the old rule (the shown text no longer
  -- than the message) hid it because the breaks added spaces
  let mut bad : Array String := #[]
  let mut oldHid := 0
  for n in [2, 4, 6, 8] do
    let msg := " ".intercalate (List.replicate n word)
    for wh in (List.range 31).map (100 + 10 * ·) do
      let sm := { PixelChrome.guiDocs 1100 wh #["/w/a.lean"] with message := msg }
      for t in PxDialog.toasts sm do
        if !t.whole then
          if PxDialog.toastFull? sm "toast" != some msg then bad := bad.push s!"{n} words, {wh}"
          if (" ".intercalate t.lines.toList).length > msg.length then oldHid := oldHid + 1
  check "hover: a toast whose over-long words were cut has the whole message as its hover, \
      including where the shown text is longer than the message"
    (bad.isEmpty && oldHid > 0) s!"{bad} (cases the length rule hid: {oldHid})"
  let sw := { s with message := "Saved a.lean" }
  check "hover: a message shown whole has no hover"
    (PxDialog.toastFull? sw "toast" == none) ""

private def recent (check : Check) : IO Unit := do
  let (msg, short) := Ideil.Project.CodeSite.generatedMessage counts generatorClause ""
  let s0 := { opened plain msg short with isGui := false, cols := 40, rows := 12 }
  -- the next message replaces it at once (the terminal's viewer turned off says so), and a key
  -- clears the line: the recent messages keep it
  let (sv, _) := update s0 (.app (.webEvent "viewerOff" 0 "http://127.0.0.1:8200/"))
  let (s1, _) := update sv (.key .esc {})
  check "recent messages: the build message is kept after it was replaced and cleared"
    (sv.message == RunWeb.viewerOffMsg && s1.message.isEmpty && s1.recentMessages.contains msg &&
      s1.recentMessages.back? == some RunWeb.viewerOffMsg) s!"{s1.recentMessages}"
  let (s2, _) := update s1 (.app (.command .showRecentMessages))
  match s2.dialog? with
  | none => check "recent messages: the command opens a dialog" false ""
  | some d =>
    check "recent messages: the dialog holds the newest first, then the whole build message, \
        wrapped to the terminal"
      (d.title == "Recent Messages" && has (flat (d.body.extract 0 3)) "Viewer disabled" &&
        has (flat d.body) msg && d.body.all (·.length ≤ 34)) s!"{d.body}"
    let scr := render s2 s2.cols s2.rows
    let rc := d.rect s2.cols s2.rows
    let last := scr.rowText (rc.y + rc.h - 3)
    check "recent messages: a body taller than the terminal ends its last row shown with …"
      (d.cellScrollMax s2.cols s2.rows > 0 && has last "…") last
    let (s3, _) := update s2 (.key .pageDown {})
    check "recent messages: Page Down scrolls the body"
      ((s3.dialog?.map (·.scroll)).any (· > 0)) ""
    let (s4, _) := update s3 (.key .esc {})
    check "recent messages: Esc closes it" s4.dialog?.isNone ""
  -- a press on the message line opens it as well, the message on the line first
  let s5 := { s0 with cols := 80, rows := 24 }
  let l := layout s5
  let (s6, _) := update s5
    (.mouse { kind := .press, button := .left, col := 3, row := l.message.y })
  check "recent messages: a press on the terminal's message line shows its message whole first"
    ((s6.dialog?.map (·.title)) == some "Recent Messages" &&
      (s6.dialog?.any fun d => has (flat (d.body.extract 0 12)) msg)) s!"{s6.dialog?.map (·.body)}"
  -- in the window each message is one body line, which the dialog wraps
  let g := { PixelChrome.guiDocs 1100 800 #["/w/a.lean"] with recentMessages := #[msg] }
  let (g, _) := update g (.app (.command .showRecentMessages))
  check "recent messages: in the window the dialog's body is the message on one line"
    ((g.dialog?.map (·.body)) == some #[msg]) ""

/-- A CAD result in the list says how old it is, and another message does not. -/
private def ages (check : Check) : IO Unit := do
  let result := "volume 24: exact, not proved (about 24.000000: approximate)"
  let at_ (ms : Nat) (s : State) := { s with nowMs := ms }
  let s := at_ 5000 { PixelChrome.guiDocs 1100 800 #["/w/a.lean"] with message := result }
  let s := s.noteRecentMessage
  let s := (at_ 6000 { s with message := "Saved a.lean" }).noteRecentMessage
  for (now, words) in [(30000, "less than a minute ago"), (5000 + 7 * 60000, "7 min ago"),
      (5000 + 3 * 3600000, "3 h ago")] do
    let (d, _) := update (at_ now s) (.app (.command .showRecentMessages))
    check s!"recent messages: a CAD result says that it was shown {words}"
      ((d.dialog?.map (·.body)) == some #["Saved a.lean", "", s!"Shown {words}: {result}"])
      s!"{d.dialog?.map (·.body)}"

private def others (check : Check) : IO Unit := do
  let sig : VerifyBuild.Group := { name := "Signature", verdict := .notChecked, detail := "" }
  let ok : VerifyBuild.Group := { name := "Programs", verdict := .matches, detail := "" }
  let r : VerifyBuild.Report := { groups := #[ok, sig] }
  check "others: Verify This Build's short verdict says what was not checked first"
    (r.short == "Verify This Build: 1 not checked, the rest matches") r.short
  let d : UIDeclStatus :=
    { name := "t", kind := "theorem", status := .accomplished, kernel := .notRun,
      start := ⟨0, 0⟩, sel := ⟨0, 0⟩, stop := ⟨0, 1⟩ }
  check "others: a declaration's press with no second check: the short form says so first"
    (State.declStatusShort? d ==
        some "theorem t: not checked by a second checker; no errors reported by Lean's \
          elaborator" &&
      State.declStatusShort? { d with kernel := .verified } == none)
    s!"{State.declStatusShort? d}"

/-- Every check of this module. -/
def run (check : Check) : IO Unit := do
  terminal check
  window check
  hoverRule check
  recent check
  others check
  ages check

end LeanTests.MessageCut
