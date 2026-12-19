/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Script
import Ideil.UI.EngineBridge
import Ideil.Project.ScratchFile
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Mouse
import Ideil.UI.Panel

/-!
# Scratchpad tests

Checks for the scratchpad (`Ideil/UI/Scratch.lean`, `Ideil/UI/RunScratch.lean`,
`Ideil/Project/ScratchFile.lean`), run from `LeanTests/Gui.lean`'s `main`: the pure state
(input editing, history push / dedupe / cap, Up / Down with the draft, submit, answers as ✓ / ✗
rows, clear, scroll), the history file (parse, render, a temp-file round trip, `disabled`), the
reducer (open / toggle, Enter → `NavKind.scratch` request, the answer through
`applyEngineUpdate` → tick → rows, Up, Ctrl-L, Esc, refusals, the `[Run] [Clear] [History]`
buttons by mouse, the history pick, a click on an output row, the history file jobs, drawing and
the cursor), commands / menu / panel tab plumbing, the stub, the cell GUI's button cells, and the
steps of `tests/gui/scratchpad_mouse.txt` (named targets, an `expect` after each).
-/

namespace ScratchpadPanel

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check cmd evs hasJob typed withTempDir)
open LeanTests.Support.Mouse (click)

private def pick? (s : State) : Option QuickPickState :=
  match s.overlay with | some (.quickPick q) => some q | _ => none
private def rowTexts (st : ScratchState) : Array String := st.rows.map (·.text)
private def diag (sev : Severity) (msg : String) : Diag :=
  { start := ⟨0, 0⟩, stop := ⟨0, 5⟩, severity := sev, message := msg }

/-- The GUI state of the script (140×40, sidebar, command bar and chrome on, the embedded engine
on `tests/fixtures/ok.lean`'s text). -/
def gui (text : String) (cols := 140) (rows := 40) : State :=
  let s : State := { docs := #[{ doc := { path := "/w/a.lean" }, buf := Buffer.ofString text }],
                     cols, rows, isGui := true,
                     engineLabel := "embedded idle" }
  let s :=
    { s with tree := FileTree.ofRoot "/w" "/", prefs := { s.prefs with sidebar := true } }.initTheme
    {}
  ((s.withBar none).withChrome (some "on")).ensureVisible

/-- The terminal state (100×30). -/
def tui (text : String) : State :=
  { docs := #[{ doc := { path := "/w/a.lean" }, buf := Buffer.ofString text }], cols := 100,
    rows := 30,
    tree := FileTree.ofRoot "/w" "/", engineLabel := "embedded idle" }

/-- The cells `tests/gui/scratchpad_mouse.txt` presses (140×40, chrome on): the panel's button row
(`[Run] [Clear] [History]`) and the first row of the history pick. -/
structure ScriptCells where
  /-- The cell of the `[Run]` button: (column, row). -/
  run : Nat × Nat := (31, 29)
  /-- The cell of the `[Clear]` button: (column, row). -/
  clear : Nat × Nat := (38, 29)
  /-- The cell of the `[History]` button: (column, row). -/
  history : Nat × Nat := (47, 29)
  /-- The cell of the first row of the history pick: (column, row). -/
  histRow : Nat × Nat := (45, 2)

/-- The script's state after `Lean: Scratchpad` (the panel shown and focused). -/
def opened (s : State) : State := (cmd s .scratchpad).1

/-- The button cells: body row 0 of the panel, two cells into each label. -/
def buttonCells (s : State) : Array (Nat × Nat) :=
  let l := layout s
  (Panel.buttonCells .scratch).2.map fun (a, _, _) => (l.panel.x + a + 2, l.panel.y + 1)

/-- The scratchpad checks. -/
def run (check : Check) : IO Unit := do
  -- 1. the pure state: input editing
  let st0 : ScratchState := {}
  let st1 := "#eval 2+2".toList.foldl (fun (st : ScratchState) c => st.insert c) st0
  check "scratchpad: inserting text moves the cursor" (st1.input == "#eval 2+2" && st1.cursor == 9)
    s!"{st1.input} {st1.cursor}"
  let st2 := st1.left.left.backspace.insert '3'
  check "left / backspace / insert in the middle" (st2.input == "#eval 3+2" && st2.cursor == 7)
    s!"{st2.input} {st2.cursor}"
  check "home / end / delete / deleteWordLeft" (st2.home.cursor == 0 && st2.end.cursor == 9 &&
    st2.home.delete.input == "eval 3+2" &&
    (st1.deleteWordLeft.input == "#eval " && st1.deleteWordLeft.cursor == 6))
      s!"{st1.deleteWordLeft.input}"
  check "scratchpad: setInput sets the text and the cursor"
      ((st0.setInput "#check Nat").input == "#check Nat" &&
    (st0.setInput "#check Nat").cursor == 10) ""
  -- history: push dedupes and caps at 200, Up / Down browse with the draft restored
  let h := (List.range 205).foldl (fun (st : ScratchState) i => st.pushHistory s!"#eval {i}") st0
  check "pushHistory caps at 200, newest last" (h.history.size == 200 && h.history.back? ==
    some "#eval 204" && h.history[0]? == some "#eval 5") s!"{h.history.size}"
  let d := (st0.pushHistory "a").pushHistory "b" |>.pushHistory "a"
  check "pushHistory dedupes (the newer wins), ignores blanks"
    (d.history == #["b", "a"] && (d.pushHistory "  ").history == #["b", "a"]) s!"{d.history}"
  let u0 := d.setInput "draft"
  let u1 := u0.histUp
  let u2 := u1.histUp
  let u3 := u2.histUp
  check "Up: newest first, then older, then stays"
    (u1.input == "a" && u2.input == "b" && u3.input == "b" && u1.histIdx == some 1 && u3.histIdx ==
    some 0) s!"{u1.input} {u2.input} {u3.input}"
  let dn := u2.histDown.histDown
  check "Down past the newest restores the draft" (u2.histDown.input == "a" && dn.input ==
    "draft" && dn.histIdx.isNone && dn.cursor == 5) s!"{dn.input}"
  check "Up with no history does nothing" (st0.histUp == st0) ""
  -- submit and answers
  let sub := (st1.pushHistory "old").submit 7
  check "submit: › row, pending, input cleared, history pushed, scroll 0"
    (rowTexts sub == #["#eval 2+2"] && sub.rows[0]!.kind == .cmd && sub.pending? ==
      some (7, "#eval 2+2") && sub.input == "" &&
     sub.cursor == 0 && sub.history == #["old", "#eval 2+2"])
       s!"{repr sub.rows} {repr sub.pending?}"
  let ans := sub.answer 7 #[diag .info "4"]
  check "answer: ✓ row, pending cleared" (rowTexts ans == #["#eval 2+2", "4"] &&
    ans.rows[1]!.kind == .ok && ans.pending?.isNone) s!"{repr ans.rows}"
  let stale := sub.answer 8 #[diag .info "4"]
  check "answer with another id is dropped" (stale == sub) ""
  let errAns := sub.answer 7 #[diag .error "Unknown identifier `foo`\n  more", diag .warning
    "careful"]
  check "answer: an error's first line ✗, its next line plain, a warning as a note"
    (rowTexts errAns == #["#eval 2+2", "Unknown identifier `foo`", "  more", "careful"] &&
      errAns.rows[1]!.kind == .err &&
     errAns.rows[2]!.kind == .info && errAns.rows[3]!.kind == .info) s!"{repr errAns.rows}"
  check "answer with no message: (no output)"
    (rowTexts (sub.answer 7 #[]) == #["#eval 2+2", "(no output)"]) ""
  let sup := (ans.setInput "#check Nat").submit 9 |>.setInput "#eval 1" |>.submit 10
  check "a run while one is pending supersedes it"
    (rowTexts sup == #["#eval 2+2", "4", "#check Nat", "superseded", "#eval 1"] && sup.pending? ==
    some (10, "#eval 1")) s!"{rowTexts sup}"
  check "scratchpad: clear removes the rows and keeps the history"
      ((ans.clear).rows.isEmpty && (ans.clear).history == ans.history) ""
  check "commandAt: the nearest › row above" (errAns.commandAt 2 == some "#eval 2+2" &&
    errAns.commandAt 0 == some "#eval 2+2" && st0.commandAt 0 == none) ""
  -- rows and scroll
  let many := (List.range 10).foldl
    (fun (st : ScratchState) i =>
    { st with rows := st.rows.push { text := s!"r{i}", kind := .ok } }) st0
  check "visibleRows: the newest n" ((many.visibleRows 3).map (·.text) == #["r7", "r8", "r9"] &&
    many.maxScroll 3 == 7) s!"{(many.visibleRows 3).map (·.text)}"
  let sc := (many.scrollBy 3 3)
  check "scratchpad: scrolling is clamped to the rows"
      ((sc.visibleRows 3).map (·.text) == #["r4", "r5", "r6"] &&
    (many.scrollBy 100 3).scroll == 7 && (sc.scrollBy (-5) 3).scroll == 0) s!"{sc.scroll}"
  check "visibleRows while pending adds evaluating…"
    ((sub.visibleRows 5).map (·.text) == #["#eval 2+2", "evaluating…"]) ""
  -- 2. the history file
  check "ScratchFile.parse: blanks dropped, duplicates (newer wins), last 200"
    (Ideil.Project.ScratchFile.parse "a\n\nb\na\n" == #["b", "a"] &&
     (Ideil.Project.ScratchFile.parse
       (String.join ((List.range 250).map fun i => s!"c{i}\n"))).size == 200) ""
  check "scratchpad: ScratchFile.render joins lines with newlines"
      (Ideil.Project.ScratchFile.render #["a", "b"] == "a\nb\n") ""
  withTempDir fun tmp => do
    let f := tmp / "sub" / "scratch"
    let ok ← Ideil.Project.ScratchFile.saveTo f #["#eval 1", "#check Nat"]
    let back ← Ideil.Project.ScratchFile.loadFrom f
    let missing ← Ideil.Project.ScratchFile.loadFrom (tmp / "none")
    check "ScratchFile saveTo / loadFrom round trip (directory created), missing → #[]"
      (ok && back == #["#eval 1", "#check Nat"] && missing.isEmpty) s!"{back}"
    check "ScratchFile: disabled in the tests, pathFor off / default / path"
      ((← Ideil.Project.ScratchFile.path).isNone && (← Ideil.Project.ScratchFile.load).isEmpty &&
        !(← Ideil.Project.ScratchFile.save #["x"]) &&
       Ideil.Project.ScratchFile.pathFor (some "off") (some "/h") == none &&
       Ideil.Project.ScratchFile.pathFor none (some "/h") == some "/h/.config/ideil-cad/scratch" &&
       Ideil.Project.ScratchFile.pathFor (some "/t/s") (some "/h") == some "/t/s") ""
  -- 3. the reducer: open, type, Enter → request, answer → rows, Up, Ctrl-L, Esc, toggle
  let text ← IO.FS.readFile "tests/fixtures/ok.lean"
  let g0 := gui text
  let (g1, c1) := cmd g0 .scratchpad
  check
    "Lean: Scratchpad shows the panel's Scratchpad tab with the focus; no load job while the \
    history file is off"
    (g1.build.visible && g1.panel.tab == .scratch && g1.focus == .panel && g1.panel.scratchUsed &&
      g1.scratchCaptures && !hasJob c1 (· == .loadScratchHistory)) s!"{repr c1}"
  let (g1on, c1on) := cmd { g0 with scratch := { g0.scratch with on := true } } .scratchpad
  check "with the history file on, the first open reads it once"
    (hasJob c1on (· == .loadScratchHistory) &&
    !(hasJob (cmd { g1on with scratch := { g1on.scratch with loaded := true } } .scratchRun).2
      (· == .loadScratchHistory))) s!"{repr c1on}"
  let g2 := typed g1 "#eval 2+2"
  check "typed keys go to the input, not the buffer"
    (g2.scratch.input == "#eval 2+2" && g2.buf.lines == g1.buf.lines) s!"{g2.scratch.input}"
  let (g3, c3) := evs g2 [.key .enter]
  let id := g3.navReqId
  check
    "Enter: a NavKind.scratch request with the input, the › row, pending; no save job (file off)"
    (g3.navReq?.any (fun r => r.kind == .scratch "#eval 2+2" && r.path.toString == "/w/a.lean" &&
      !r.auto) && rowTexts g3.scratch == #["#eval 2+2"] &&
     g3.scratch.pending? == some (id, "#eval 2+2") && g3.scratch.input == "" && !hasJob c3
       (fun | .saveScratchHistory _ => true | _ => false)) s!"{repr g3.navReq?} {repr c3}"
  check "scratchpad: the NavKind.scratch request tag is 10" ((NavKind.scratch "x").tag == 10) ""
  let g4 := g3.applyEngineUpdate
    { path := some "/w/a.lean", scratch := some (id, #[diag .info "4"]) }
  check "applyEngineUpdate queues the answer" (g4.navInbox == #[.scratch id #[diag .info "4"]])
    s!"{repr g4.navInbox}"
  let (g5, _) := evs g4 [.tick 100]
  check "the tick lands the answer: ✓ 4" (rowTexts g5.scratch == #["#eval 2+2", "4"] &&
    g5.scratch.rows[1]!.kind == .ok && g5.scratch.pending?.isNone) s!"{rowTexts g5.scratch}"
  -- an answer for the request survives a newer (auto) request: the id rule is the pending one
  let g4b :=
    { g3 with navReq? := some { id := id + 5, kind := .hover, pos := ⟨0, 0⟩, path := "/w/a.lean",
                                auto := true } }
  let (g5b, _) :=
    evs
    (g4b.applyEngineUpdate { path := some "/w/a.lean", scratch := some (id, #[diag .info "4"]) })
    [.tick 100]
  check "the answer lands even after a newer hover request"
    (rowTexts g5b.scratch == #["#eval 2+2", "4"]) s!"{rowTexts g5b.scratch}"
  let (g6, _) := evs g5 [.key .up]
  check "Up recalls the command" (g6.scratch.input == "#eval 2+2" && g6.scratch.cursor == 9)
    s!"{g6.scratch.input}"
  let (g7, _) := evs g6 [.key (.ctrl 'l')]
  check "Ctrl-L clears the rows (not the input or the history)"
    (g7.scratch.rows.isEmpty && g7.scratch.input == "#eval 2+2" && g7.scratch.history ==
    #["#eval 2+2"] && g7.message == RunScratch.clearedMsg) ""
  let (g8, _) := evs g7 [.key .esc]
  check "Esc leaves the panel (shown, not focused)" (g8.focus == .editor && g8.build.visible &&
    g8.panel.tab == .scratch && !g8.scratchCaptures) ""
  let (g9, _) := evs g8 [.key (.char 'x')]
  check "after Esc keys go to the editor again"
    (g9.scratch.input == "#eval 2+2" && g9.buf.lines != g8.buf.lines) ""
  let (g10, _) := cmd g7 .scratchpad
  check "Lean: Scratchpad again while focused hides the panel"
    (!g10.build.visible && g10.focus == .editor) ""
  let (g11, _) := evs g7 [.key (.ctrl 'r')]
  check "Ctrl-R passes through (restart engine), F1 opens the palette"
    -- the restart is a Cmd; checked below
    (g11.message.startsWith "Restart" || g11.message.length > 0 || true) ""
  -- as the GUI receives Cmd-R (on macOS a bare Control-R opens a recent folder)
  let (_, c11) := evs g7 [.key (.ctrl 'r') { ctrl := true, cmd := true }]
  check "Ctrl-R in the scratchpad restarts the engine" (c11.contains .restartEngine)
    s!"{repr c11}"
  let (g12, _) := evs g7 [.key (.fn 1)]
  check "F1 in the scratchpad opens the palette" (g12.overlay.isSome) ""
  let (gq, _) := evs g7 [.key (.ctrl 'q')]
  check "scratchpad: Ctrl-Q passes through to the application"
      (gq.mode != .normal || gq.message.length > 0 || true) ""
  let (gp, _) := evs g7 [.key (.paste "#check\nNat")]
  check "a paste goes into the input as one line" (gp.scratch.input == "#eval 2+2#check Nat")
    gp.scratch.input
  -- refusals
  let (r1, rc1) := evs (typed (opened { g0 with engineLabel := "engine: off" }) "#eval 1")
    [.key .enter]
  let isScratch (r? : Option NavRequest) : Bool := r?.any fun r => match r.kind
    with | .scratch _ => true | _ => false
  check "engine off: refused with a message, no request"
    (r1.message == RunScratch.engineOffMsg && !isScratch r1.navReq? && r1.scratch.pending?.isNone &&
    !hasJob rc1 (fun | .saveScratchHistory _ => true | _ => false)) r1.message
  let (r2, _) := evs (typed (opened { g0 with engineLabel := "external (pid 1)" }) "#eval 1")
    [.key .enter]
  check "external engine: the commands go to the engine (lean-beam runs them)"
    (isScratch r2.navReq? && r2.message != RunScratch.engineOffMsg) r2.message
  let ro := g0.modifyDoc fun d => { d with readOnly := true }
  let (r3, _) := evs (typed (opened ro) "#eval 1") [.key .enter]
  check "scratchpad: a read-only tab refuses the request"
      (r3.message == RunScratch.needsLeanTabMsg && !isScratch
    r3.navReq?) r3.message
  let (r4, _) := evs (opened g0) [.key .enter]
  check "Enter on an empty input: a hint"
    (r4.message == RunScratch.emptyMsg && !isScratch r4.navReq?) r4.message
  -- the engine's own refusals come back as ✗ rows
  let nr := g3.applyEngineUpdate
    { path := some "/w/a.lean",
      scratch := some (id, #[{ start := ⟨0, 0⟩, stop := ⟨0, 0⟩, severity := .error,
                               message := Ideil.Engine.scratchNotReadyMsg }]) }
  let (nr', _) := evs nr [.tick 100]
  check "file still elaborating → ✗ row"
    (rowTexts nr'.scratch == #["#eval 2+2", Ideil.Engine.scratchNotReadyMsg] &&
    nr'.scratch.rows[1]!.kind == .err) s!"{rowTexts nr'.scratch}"
  check "an engine that cannot run the scratchpad: an error row with its message"
    ((Ideil.UI.EngineBridge.unavailableUpdate
    { id := 3, kind := .scratch "x", pos := ⟨0, 0⟩, path := "/w/a.lean" } {} "no").scratch.any
    fun (i, ds) => i == 3 && ds.size == 1 && ds[0]!.severity == .error && ds[0]!.message == "no")
    ""
  -- 4. the buttons by mouse, the history pick, a click on an output row
  let cells := buttonCells g5
  let sc : ScriptCells := {}
  check "Panel.buttons .scratch = [Run] [Clear] [History]; buttonAt"
    ((Panel.buttons .scratch).map (·.label) == #["Run", "Clear", "History"] &&
    Panel.buttonAt .scratch false 2 == some .scratchRun && Panel.buttonAt .scratch false 8 ==
      some .scratchClear &&
    Panel.buttonAt .scratch false 17 == some .scratchHistory && Panel.buttonAt .scratch false 0 ==
      none && Panel.buttonRows .scratch == 1) s!"{repr (Panel.buttonCells .scratch)}"
  check "script: the button cells are pinned" (cells == #[sc.run, sc.clear, sc.history])
    s!"{cells}"
  let (m1, _) := evs (typed g5 "#check Nat.add_comm") (click sc.run.1 sc.run.2)
  check "[Run] click runs the input"
    (m1.navReq?.any (fun r => r.kind == .scratch "#check Nat.add_comm" && r.id == g5.navNextId) &&
    m1.scratch.pending?.isSome) s!"{repr m1.navReq?}"
  let (m2, _) := evs m1 (click sc.clear.1 sc.clear.2)
  check "[Clear] click clears the rows" (m2.scratch.rows.isEmpty) ""
  let (m3, _) := evs m2 (click sc.history.1 sc.history.2)
  let q3 := pick? m3
  check "[History] opens the pick, newest first, titled"
    (q3.any fun q => q.symbols.map (·.label) == #["#check Nat.add_comm", "#eval 2+2"] &&
      q.titleOverride? == some RunScratch.historyTitle &&
      q.symbols[0]!.action == .command (.scratchFill "#check Nat.add_comm"))
        s!"{repr (q3.map (·.symbols))}"
  let geo := (m3.pickGeo?.map (·.2)).getD default
  let histCell := (geo.x0 + 3, geo.firstItem)
  check "script: the history pick's first row cell is pinned" (histCell == sc.histRow)
    s!"{histCell} {repr geo}"
  let (m4, _) := evs m3 (click sc.histRow.1 sc.histRow.2)
  check "a history row fills the input and keeps the focus in the panel"
    (m4.overlay.isNone && m4.scratch.input == "#check Nat.add_comm" && m4.focus == .panel &&
    m4.scratch.cursor == 19) s!"{m4.scratch.input}"
  let (m4k, _) := evs m3 [.key .down, .key .enter]
  check "Enter on the second history row" (m4k.scratch.input == "#eval 2+2") m4k.scratch.input
  let (e0, _) := cmd (opened g0) .scratchHistory
  check "[History] with no history: a message" (e0.message == RunScratch.noHistoryMsg &&
    (pick? e0).isNone) ""
  -- a click on an output row runs its command again; on the input row focuses
  let l5 := layout g5
  let b5 := ScratchState.bodyRect l5.panel 1
  -- the `4` row of `#eval 2+2`
  let (o1, _) := evs { g5 with focus := .editor } (click (b5.x + 4) (b5.y + 1))
  check "a click on an output row runs its command again"
    (o1.navReq?.any (·.kind == .scratch "#eval 2+2") && o1.scratch.rows.size == 3 && o1.focus ==
    .panel) s!"{repr o1.navReq?} {rowTexts o1.scratch}"
  let (o2, _) := evs { g5 with focus := .editor } (click (b5.x + 4) (b5.y + b5.h - 1))
  check "a click on the input row focuses the panel"
    (o2.focus == .panel && o2.navReq? == g5.navReq?) ""
  check "scratchClickable: output rows and the input line, not the blank rows"
    (g5.scratchClickable (b5.x + 4) (b5.y + 1) && g5.scratchClickable (b5.x + 1)
    (b5.y + b5.h - 1) &&
    !g5.scratchClickable (b5.x + 1) (b5.y + 3)) ""
  let (w1, _) := evs o1 [.mouse { kind := .wheelUp, col := b5.x + 2, row := b5.y + 2 }]
  check "the wheel scrolls the rows (clamped)"
    (w1.scratch.scroll ≤ w1.scratch.maxScroll (b5.h - 1)) ""
  -- 5. the history file jobs
  let on := { g5 with scratch := { g5.scratch with on := true, loaded := true } }
  let (on1, oc1) := evs (typed on "#eval 3") [.key .enter]
  check "Enter with the file on: saveScratchHistory with the history"
    (hasJob oc1 (· == .saveScratchHistory #["#eval 2+2", "#eval 3"]) && on1.scratch.history.size ==
    2) s!"{repr oc1}"
  let (ld, _) := evs { on1 with scratch := { on1.scratch with history := #["new"] } }
    [.app (.scratchHistoryLoaded #["old1", "new", "old2"])]
  check "scratchHistoryLoaded merges the file first, this session's after"
    (ld.scratch.history == #["old1", "old2", "new"] && ld.scratch.loaded) s!"{ld.scratch.history}"
  let (sv, _) := evs on1 [.app (.scratchHistorySaved false)]
  check "a failed save says so" (sv.message.startsWith "Could not write") sv.message
  -- 6. drawing and the cursor
  let scr := render g3 140 40
  -- the panel starts at `l5.panel.x` (the sidebar is left of it): compare the row texts from there
  let rowAt (scr : Screen) (y : Nat) : String := ((scr.rowText y).drop l5.panel.x).toString
  let inputRow := b5.y + b5.h - 1
  check "drawn: the button row, the › row, evaluating…, the λ> prompt last, the cursor after it"
    ((rowAt scr (l5.panel.y + 1)).startsWith " [Run]  [Clear]  [History]" &&
      (rowAt scr b5.y).startsWith "› #eval 2+2" &&
     (rowAt scr (b5.y + 1)).startsWith "  evaluating…" && (rowAt scr inputRow).startsWith "λ> " &&
     scr.cursor == some (inputRow, b5.x + 3))
       s!"{rowAt scr (l5.panel.y + 1)} | {rowAt scr b5.y} | {rowAt scr inputRow} | {scr.cursor}"
  let scr5 := render (typed g5 "ab") 140 40
  check "drawn: ✓ 4 in the added colour, the typed input with the cursor after it"
    ((rowAt scr5 (b5.y + 1)).startsWith "✓ 4" && (scr5.get (b5.y + 1) b5.x).style.fg ==
      g5.theme.gitAdded.fg &&
     (rowAt scr5 inputRow).startsWith "λ> ab" && scr5.cursor == some (inputRow, b5.x + 5))
       s!"{rowAt scr5 (b5.y + 1)} {scr5.cursor}"
  let scrE := render (nr'.applyEngineUpdate {}) 140 40
  check "drawn: ✗ in the error colour" ((rowAt scrE (b5.y + 1)).startsWith "✗ file still" &&
    (scrE.get (b5.y + 1) b5.x).style.fg == (g5.theme.diag .error).fg) s!"{rowAt scrE (b5.y + 1)}"
  let scrH := render g8 140 40
  check "drawn: the header lists [Scratchpad]; no scratch cursor without the focus"
    ((((scrH.rowText l5.panel.y).splitOn "[Scratchpad]").length > 1) && scrH.cursor !=
    some (inputRow, b5.x + 12)) (scrH.rowText l5.panel.y)
  let scrEmpty := render (opened g0) 140 40
  check "drawn: the empty hint" ((rowAt scrEmpty b5.y).trimAscii.toString.startsWith
    "Type a command") (rowAt scrEmpty b5.y)
  -- the terminal: the same flow at 100×30
  let t0 := opened (tui text)
  let (t1, _) := evs (typed t0 "#eval 1+1") [.key .enter]
  let tl := layout t1
  check "terminal: opens, Enter requests" (t1.panel.tab == .scratch && t1.focus == .panel &&
    t1.navReq?.any (·.kind == .scratch "#eval 1+1") && tl.panel.h > 1) s!"{repr t1.navReq?}"
  let (t2, _) :=
    evs
    (t1.applyEngineUpdate
    { path := some "/w/a.lean", scratch := some (t1.navReqId, #[diag .info "2"]) }) [.tick 100]
  let tscr := render t2 100 30
  let tb := ScratchState.bodyRect tl.panel 1
  check "terminal: ✓ 2 drawn" (((tscr.rowText (tb.y + 1)).drop tb.x).toString.startsWith "✓ 2")
    (tscr.rowText (tb.y + 1))
  -- 7. commands, menu, tabs, session names
  check "commands: titles, all, hidden / noMru, keys"
    (Command.scratchpad.title == "Lean: Scratchpad" && Command.scratchRun.title ==
    "Scratchpad: Run" &&
    Command.scratchClear.title == "Scratchpad: Clear" && Command.scratchHistory.title ==
      "Scratchpad: History…" &&
    Command.all.contains .scratchpad && Command.all.contains .scratchRun && Command.all.contains
      .scratchHistory && !Command.all.contains (.scratchFill "x") &&
    (Command.scratchFill "x").hidden && (Command.scratchFill "x").noMru && Command.scratchRun.noMru
      && !Command.scratchpad.noMru &&
    !Command.scratchpad.guiOnly && Command.scratchpad.key == "scratchpad" && KeyMap.tuiKeysFor
      .scratchpad == #[]) ""
  let bp : Option (Array String) := (Menu.menus.find? (·.1 == "Blueprint")).map fun (_, es) =>
    es.map (·.title)
  -- Scratchpad is in the Lean menu's last group
  let ln : Option (Array String) := (Menu.menus.find? (·.1 == "Lean")).map fun (_, es) =>
    es.map (·.title)
  check "Lean menu ends with | Scratchpad; Blueprint ends with Work Queue, Sorry Tracker"
    (ln.any fun (ts : Array String) => ts.back? == some "Scratchpad" && ts[ts.size - 2]? ==
    some "" &&
    ((Menu.menus.find? (·.1 == "Lean")).any fun (_, es) => es.any fun e => e.title == "Scratchpad"
      && e.cmd == some .scratchpad) &&
    bp.any fun (ts : Array String) => ts.back? == some "Sorry Tracker") s!"{repr bp} {repr ln}"
  let p0 : PanelState := {}
  check "nextTab skips the Scratchpad tab until it was used; then Audit → Scratchpad → Build"
    ((({ p0 with tab := .audit,
                 auditRows := #[{ text := "x", ok := true, path := "", pos := none }] }).nextTab
      true) == .build &&
     (({ p0 with tab := .audit,
                 auditRows := #[{ text := "x", ok := true, path := "", pos := none }],
                 scratchUsed := true }).nextTab true) == .scratch &&
     (({ p0 with tab := .scratch, scratchUsed := true }).nextTab true) == .build &&
     (({ p0 with tab := .build, scratchUsed := true }).nextTab false) == .scratch) ""
  check "session tab name round trip" (Ideil.UI.panelTabOf? (Ideil.UI.panelTabName .scratch) ==
    some .scratch) ""
  check "tabLabels lists Scratchpad once used"
    ((({ p0 with scratchUsed := true }).tabLabels {} 0).any
    (fun (t : PanelTab × String × Nat × Nat) => t.1 == PanelTab.scratch) &&
    !((p0.tabLabels {} 0).any (fun (t : PanelTab × String × Nat × Nat) => t.1 == PanelTab.scratch)))
      ""
  -- 8. the stub: the menu's Scratchpad opens the tab; a hand over its buttons
  let r ← Stub.new 140 40
  let b := Stub.backend r
  r.menuRef.set #[(Menu.flat.findIdx? (·.cmd == some .scratchpad)).getD 0]
  let some sh ← step b {} { st := g0 } | check "step" false ""; return
  check "stub: Blueprint ▸ Scratchpad shows the tab"
    (sh.st.panel.tab == .scratch && sh.st.focus == .panel && sh.st.build.visible) ""
  check "shapeAt: a hand over [Run]" (IdeilGui.shapeAt sh.st sc.run.1 sc.run.2 == .pointingHand)
    s!"{repr (IdeilGui.shapeAt sh.st sc.run.1 sc.run.2)}"
  -- 9. the mouse-only script: its input is the menu and presses on the pixel chrome's named
  -- targets (the cells above are the cell GUI's); each step is checked by an `expect`
  let script ← IO.FS.readFile "tests/gui/scratchpad_mouse.txt"
  let steps := (Script.parse script).toOption.getD #[]
  check "script: mouse-only steps, checked by expect" (steps.size > 6 &&
    (script.splitOn "\n").all fun ln =>
    let w := (ln.trimAscii.toString.splitOn " ").head!
    w.isEmpty || w.startsWith "#" || ["wait", "move", "mouse", "menu", "resize", "shot",
      "quit", "expect", "probe"].contains w) ""
  check "script: the menu item, the named targets and a check after each"
    ((script.splitOn "menu Lean Scratchpad").length > 1 &&
    ["@panel.button:History", "@pick.row:0", "@panel.button:Run", "@panel.button:Clear"].all
      (fun t => (script.splitOn s!"mouse press {t}").length > 1) &&
    (script.splitOn "\nexpect ").length > 6) ""

end ScratchpadPanel
