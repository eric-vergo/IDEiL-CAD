/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Render
import IdeilGui.Stub
import IdeilGui.Keys
import IdeilGui.Loop
import IdeilGui.Mouse
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.LargeFileKeys
import LeanTests.StubUnits
import LeanTests.Support.Args

/-!
# GUI slice tests

GUI slice tests on the recording backend (no window). Run:
`lake exe ideil-gui-test --all`. The checks
of this file cover the stub backend, the loop and the shell's jobs; `main` then runs the units
listed in `LeanTests/StubUnits.lean`, among them every other `LeanTests` module that has a `run`.
-/

open Ideil.Core Ideil.Term Ideil.UI IdeilGui

open LeanTests.Support (Result count failIndented disableHomeFiles typeStr notComparableNote)

/-- One check; a failure prints `FAIL: <name>` and the detail on the next line. -/
def check (r : IO.Ref Result) (name : String) (ok : Bool) (detail : String := "") : IO Unit :=
  count r name ok fun _ => failIndented name detail

private def runs (log : Array String) : Array String := log.filter (·.startsWith "run ")

/-- Rows touched by `run` lines. -/
def runRows (log : Array String) : List Nat :=
  ((runs log).toList.filterMap fun l => ((l.splitOn " ").getD 2 "").toNat?).eraseDups

private def stateOf (text : String) (cols rows : Nat) : State :=
  (State.ofDoc { buf := Buffer.ofString text } cols rows).ensureVisible

/-- `IDEIL_THEME_CHECK_ONLY=1`: the Check page's checks alone, with the exit code; `none`
otherwise. -/
def th7Only (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_THEME_CHECK_ONLY").isNone then return none
  ThCheck.run ck
  ThCheck.runAll ck
  if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThCheck.runTiming ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_SCROLL_CHECKS_ONLY=1`: the scrolling checks alone (the wheel, the point layout, the
editor's and
the panes' pixel scrolling, the Library, the frame pace, smooth scrolling), with the exit code;
`none` otherwise. -/
def fe17Only (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_SCROLL_CHECKS_ONLY").isNone then return none
  WheelTests.run ck
  PointLayout.run ck
  PixelScroll.run ck
  PaneScroll.run ck
  LeanTests.Library.run ck
  FramePace.run ck
  FrameTraceTests.run ck
  SmoothScrollTests.run ck
  -- the code those touch: the hit path and frame digests, resizes, menus, sessions, pane sizes
  PixelHitPath.run ck
  ResizeScroll.run ck
  PxEmbed.run ck
  MenusMouse.run ck
  SessionRestore.run ck
  SessionPoints.run ck
  ChromePolish.run ck
  InteractionLeftovers.run ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_OUTLINE_KEYS_SCRATCH_ONLY=1`: the checks of the OUTLINE section, the key reference and
the scratchpad by
points, with the code they touch (the wheel, the panes' and the side bar's scrolling, smooth
scrolling, the hit path and frame digests, the mouse on those surfaces, the scratchpad's and the
outline's suites, the shell's loop step), alone, with the exit code; `none` otherwise. -/
def fe18Only (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_OUTLINE_KEYS_SCRATCH_ONLY").isNone then return none
  OutlineHelpScratch.run ck
  WheelTests.run ck
  PaneScroll.run ck
  SmoothScrollTests.run ck
  FrameTraceTests.run ck
  PixelHitPath.run ck
  FindHelpViewModels.run ck
  DialogsMouse.run ck
  ScrollbarsTabsMouse.run ck
  -- the scratchpad, the outline, the side bar's and the panel's frames, the shell's loop step
  ScratchpadPanel.run ck
  Books.run ck
  LeanOutline.run ck
  FeatureGaps.run ck
  PxEmbed.run ck
  ChromePolish.run ck
  InteractionLeftovers.run ck
  PathPromptRegressions.run ck
  SessionRestore.run ck
  MacMenuBar.run ck
  LeanTests.WebJumpTrust.run ck
  LeanTests.HotExit.run ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_VIEW_CONSISTENCY_ONLY=1`: the checks that a view changed under the user is drawn in its
normal form
and that a press lands on what is drawn, with the code they touch (the wheel, the panes' and the
editor's pixel scrolling, smooth scrolling, far jumps, the hit path and frame digests, sessions,
the outline), alone, with the exit code; `none` otherwise. -/
def fxFe2Only (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_VIEW_CONSISTENCY_ONLY").isNone then return none
  ViewConsistency.run ck
  LeanTests.SubPoint.run ck
  LeanTests.InvisibleChars.run ck
  WheelTests.run ck
  PixelScroll.run ck
  PaneScroll.run ck
  SmoothScrollTests.run ck
  FarJump.run ck
  OutlineHelpScratch.run ck
  PixelHitPath.run ck
  PxEmbed.run ck
  SessionPoints.run ck
  LeanOutline.run ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_GOALS_FIND_REPLACE_ONLY=1`: the checks of goals while a file is checked, the find bar
and Replace All
in very large files and the keystrokes in a large file of declarations, with the find and
large-file checks they touch, alone, with the exit code; `none` otherwise. -/
def fxFe2cOnly (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_GOALS_FIND_REPLACE_ONLY").isNone then return none
  LargeFileChrome.run ck
  FindLarge.run ck
  FindAndSearch.run ck
  LeanTests.GoalTiming.run ck
  LeanTests.GoalsWhileChecking.runAll ck
  if (← IO.getEnv "IDEIL_GOALS_FIND_REPLACE_NO_TIMING").isNone then
    LargeFileChrome.timing ck
    FindLarge.timing ck
    LargeFileKeys.timing ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)
/-- `IDEIL_SCROLLBAR_POINTS_ONLY=1`: the checks that every scroll bar is dragged and pressed in
points and
that a press acts on the row drawn, with the code they touch (the panes' and lists' scrolling, the
outline, the key reference, the hover and completion list, the tab strip's thumb, the terminal UI's
mouse, the hit path), alone, with the exit code; `none` otherwise. -/
def fxFe2bOnly (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_SCROLLBAR_POINTS_ONLY").isNone then return none
  ScrollbarPoints.run ck
  ViewConsistency.run ck
  PaneScroll.run ck
  OutlineHelpScratch.run ck
  LeanTests.PaneMath.run ck
  LeanTests.VisibleDefects.run ck
  ChromePolish.run ck
  CellPagesPixel.run ck
  ScrollbarsTabsMouse.run ck
  PixelHitPath.run ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_EDITOR_BEHAVIOUR_ONLY=1`: the editor-behaviour fixes (smart case, the scroll kept by
commands
that leave the caret, the workspace symbol search's timing, the wheel during a drag selection)
with the code they touch (find and project search, the wheel, menus, dialogs, the mouse), alone,
with the exit code; `none` otherwise. -/
def fxFe1bOnly (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_EDITOR_BEHAVIOUR_ONLY").isNone then return none
  LeanTests.SmartCase.run ck
  LeanTests.SymbolTiming.run ck
  WorkspaceSymbols.run ck
  LeanTests.GoalTiming.run ck
  ResizeScroll.run ck
  WheelTests.run ck
  RegexEngine.run ck
  FindAndSearch.run ck
  DialogsMouse.run ck
  ScrollbarsTabsMouse.run ck
  -- the modules that check the editor's scroll after keys, commands, drags and panes
  MenusMouse.run ck
  MacMenuBar.run ck
  SplitEditor.run ck
  MathlibDocs.run ck
  EditorFileRegressions.run ck
  WebToolbarKeyRegressions.run ck
  PathPromptRegressions.run ck
  PlaceholderMenuRegressions.run ck
  MathTypingRegressions.run ck
  FarJump.run ck
  PixelScroll.run ck
  PointLayout.run ck
  PaneScroll.run ck
  SmoothScrollTests.run ck
  ViewConsistency.run ck
  OutlineHelpScratch.run ck
  SessionRestore.run ck
  ThDraw.runAll ck
  MathPreviewModel.run ck
  LeanTests.MathCost.run ck
  LeanTests.MathCost.linearTiming ck
  LeanTests.MathEdges.run ck
  LeanTests.PaneMath.run ck
  LeanTests.MessageCaret.run ck
  LeanTests.VisibleDefects.run ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_LONG_LINES_ZOOM_ONLY=1`: the very long lines' checks and the zoom's part rows, with the
checks of
the code they touch (the display map, the editor's rows and scroll clamp, the wheel, the panes'
lists, the infoview and hovers, find, brackets, the hit map and frame digests, the scratch output,
the engine bridge, the dialogs' and rows' text), alone, with the exit code; `none` otherwise. The
timing units (`LongLine.timing`, `JobStart.timing`, `FarJump.timingWithKeys`) run through
`IDEIL_TEST_UNITS`. -/
def fxFe1cOnly (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_LONG_LINES_ZOOM_ONLY").isNone then return none
  LongLine.run ck
  ViewConsistency.run ck
  ResizeScroll.run ck
  LiveResize.run ck
  WindowResizeDrag.run ck
  PixelScroll.run ck
  PaneScroll.run ck
  WheelTests.run ck
  SmoothScrollTests.run ck
  FarJump.run ck
  OutlineHelpScratch.run ck
  MathPreviewModel.run ck
  MathRendered.run ck
  LeanTests.MathEdges.run ck
  LeanTests.PaneMath.run ck
  FindAndSearch.run ck
  RegexEngine.run ck
  LeanTests.SmartCase.run ck
  FindReferences.run ck
  WorkspaceSymbols.run ck
  LeanTests.GoalTiming.run ck
  PixelHitPath.run ck
  PxEmbed.run ck
  LeanTests.SubPoint.run ck
  LeanTests.InvisibleChars.run ck
  LeanTests.VisibleDefects.run ck
  LeanTests.MessageCaret.run ck
  DialogsMouse.run ck
  ScrollbarsTabsMouse.run ck
  MarkdownPreview.run ck
  SplitEditor.run ck
  ScratchpadPanel.run ck
  PointLayout.run ck
  SessionPoints.run ck
  LeanTests.DialogLayout.run ck
  ThDraw.runAll ck
  -- the recorded frame digests and the hit digests (`PixelHitPath` above)
  ThCompose.runAll ck
  ThProv.run ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_PANE_MATH_ONLY=1`: the checks of formulas in hovers and the infoview, the panes' layout
cache
and the pane scrolling they touch, alone, with the exit code; `none` otherwise. -/
def tx6Only (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_PANE_MATH_ONLY").isNone then return none
  LeanTests.PaneMath.run ck
  LeanTests.PaneMath.scrollTiming ck
  PaneScroll.run ck
  LeanTests.TexBackend.run ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_MATH_EDGES_ONLY=1`: the math preview at its edges (the op store, wide and cut formulas,
glyph advances, rejected formulas, the partly shown row) with the math back end's and the panes'
formula checks, alone, with the exit code; `none` otherwise. -/
def mathEdgesOnly (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_MATH_EDGES_ONLY").isNone then return none
  LeanTests.MathEdges.run ck
  LeanTests.TexBackend.run ck
  LeanTests.PaneMath.run ck
  LeanTests.MathEdges.noDrops ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)
/-- `IDEIL_MATH_COST_ONLY=1`: what looking at a formula may cost (the mask store, masks, rows and
ops bounded in every place a formula is drawn, the per-frame work), with the math edges and the
math back end's checks, alone, with the exit code; `none` otherwise. -/
def mathCostOnly (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_MATH_COST_ONLY").isNone then return none
  LeanTests.MathCost.run ck
  LeanTests.MathCost.linearTiming ck
  LeanTests.MathEdges.run ck
  LeanTests.TexBackend.run ck
  LeanTests.PaneMath.run ck
  LeanTests.MathEdges.noDrops ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- `IDEIL_THEME_FIXES_ONLY=1`: the theme designer's fixes (the Fix the
designer runs, undo of a pin, the filter and the selection, the reach with followers, controls on
themed fills, the keys that wait for the recipe job, Contrast High, the import's count) and the
designer's suites over the code they touch; with the timing unit unless `IDEIL_THEME_NO_TIMING=1`.
The exit code, `none` when not asked for. -/
private def thFixOnly (r : IO.Ref Result) (ck : LeanTests.Support.Check) :
    IO (Option UInt32) := do
  if (← IO.getEnv "IDEIL_THEME_FIXES_ONLY").isNone then return none
  -- `IDEIL_THEME_FIXES_BREAKDOWN=1`: what the slow keys cost, alone
  if (← IO.getEnv "IDEIL_THEME_FIXES_BREAKDOWN").isSome then
    ThFixes.breakdown ck
    return some 0
  ThFixes.run ck
  ThRecipe.run ck
  ThRecipeJobs.run ck
  ThRecipeJobs.runScenes ck
  Dark2026Theme.run ck
  ThDesigner.run ck
  ThCheck.run ck
  ThImport.run ck
  ThHeader.run ck
  ThPair.run ck
  if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then
    ThBudget.timing ck
    ThFixes.shellTiming ck
  let res ← r.get
  IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
  return some (if res.failed == 0 then 0 else 1)

/-- The theme designer's suites alone (`IDEIL_THEME_SUITES_ONLY=1`, `IDEIL_THEME_COMPOSE_ONLY=1`,
`IDEIL_THEME_PIXEL_ONLY=1`):
their exit code, `none` when none is asked for. -/
private def thSuites (r : IO.Ref Result) (ck : LeanTests.Support.Check) : IO (Option UInt32) := do
  -- `IDEIL_THEME_SUITES_ONLY=1`: the paint provenance and the designer's suites alone (the
  -- th-provenance row
  -- of scripts/accept.sh; the shards run the same lines as units)
  -- (`IDEIL_THEME_COMPOSE_ONLY=1`: the composed preview's checks alone)
  let th15 := (← IO.getEnv "IDEIL_THEME_COMPOSE_ONLY").isSome
  if (← IO.getEnv "IDEIL_THEME_SUITES_ONLY").isSome || th15 then
    if th15 then
      ThCompose.runAll ck
      if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThCompose.runTiming ck
      let res ← r.get
      IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
      return some (if res.failed == 0 then 0 else 1)
    ThProv.runAll ck
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThProv.runTiming ck
    ThTermColors.runAll ck  -- dark16 measured against the terminal's answered colours
    ThDesigner.runAll ck  -- the designer: pointing, reach, counts, Fix
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThDesigner.runTiming ck
    ThRecipeJobs.runScenes ck  -- f on terminal.black, a on every page
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThRecipeJobs.runTiming ck
    ThPixel.runAll ck  -- the designer's pixel chrome: pointing, hover, outlines, mouse
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThPixel.runTiming ck
    ThCheck.runAll ck  -- the Check page: the list, Fix, Fix all, depth, the presets, the mouse
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThCheck.runTiming ck
    ThCompose.runAll ck  -- the preview composed into the window: embed, guard, caps, palette
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThCompose.runTiming ck
    ThDraw.runAll ck  -- the slots the views started drawing
    ThPair.runAll ck  -- the Pair view and following the macOS appearance, on the scenes
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThPair.runTiming ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  -- `IDEIL_THEME_SLOTS_ONLY=1`: the newly drawn slots' checks alone
  if (← IO.getEnv "IDEIL_THEME_SLOTS_ONLY").isSome then
    ThDraw.runAll ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  -- `IDEIL_THEME_PAIR_ONLY=1`: the light and dark pair's checks alone
  if (← IO.getEnv "IDEIL_THEME_PAIR_ONLY").isSome then
    ThPair.run ck
    ThPair.runAll ck
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThPair.runTiming ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  -- `IDEIL_THEME_PIXEL_ONLY=1`: the designer's pixel chrome checks alone
  if (← IO.getEnv "IDEIL_THEME_PIXEL_ONLY").isSome then
    ThPixel.runAll ck
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThPixel.runTiming ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if let some code ← th7Only r ck then return some code
  if let some code ← tx6Only r ck then return some code
  -- `IDEIL_THEME_BUDGET_ONLY=1`: the designer's budgets at every size, its header, Filter and
  -- Contrast
  if (← IO.getEnv "IDEIL_THEME_BUDGET_ONLY").isSome then
    ThHeader.run ck
    if (← IO.getEnv "IDEIL_THEME_NO_TIMING").isNone then ThBudget.timing ck
    ThBudget.breakdown ck
    ThBudget.checkBreakdown ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if let some code ← mathEdgesOnly r ck then return some code
  if let some code ← mathCostOnly r ck then return some code
  return none

/-- The checks of this file: the stub backend, the loop and the shell's jobs (a failed step ends
them early, its check failed). -/
def coreChecks (r : IO.Ref Result) : IO Unit := do
  let red : Style := { fg := Color.red }
  -- 1. runs of equal style are merged; eol fills the rest of the row
  let scr := ((Screen.blank 10 2).putStr 0 0 "abc" red).putStr 0 3 "de"
  let rec_ ← Stub.new 10 2
  let b := Stub.backend rec_
  let _ ← frame b none scr
  let log ← Stub.take rec_
  -- a full repaint clears decorations and images, and the chrome
  let want := #["begin", "run 0 0 \"abc\" fg=std 1", "run 3 0 \"de\"", "run 5 0 \"     \"",
    "run 0 1 \"          \"", "deco clear", "image clear", "ui clear", "end"]
  check r "full frame: runs merged per style" (log == want) s!"{log}"
  -- reverse/bold are part of the style key
  let scr2 := (scr.putStr 1 0 "xy" { reverse := true }).putStr 1 2 "z"
      { reverse := true, bold := true }
  let got := ((plan none scr2).toList.take 6).drop 3
  check r "gui draw: styled runs are split by style" (got ==
    [.run 0 1 "xy" { reverse := true }, .run 2 1 "z" { reverse := true, bold := true },
     .run 3 1 "       " {}]) s!"{repr got}"
  -- 2. a rendered editor state: gutter, text, status bar, cursor
  let st := stateOf "def x := 1\ntheorem t : True := trivial" 60 12
  let s1 := render st 60 12
  let _ ← frame b none s1
  let log ← Stub.take rec_
  let col := State.textLeft
  check r "cursor placed at text start" (log.contains s!"cursor {col} 0") s!"{log}"
  check r "all rows painted on first frame" (runRows log == (List.range 12)) s!"{runRows log}"
  check r "gui draw: the document text is drawn"
      ((runs log).any (fun l => (l.splitOn "def x := 1").length > 1))
  check r "status bar is reverse"
      ((runs log).any fun l => l.startsWith "run 0 11 " && l.endsWith "reverse")
  -- After `prepareFrame` the keyword is its own run with the Dark+ keyword colour, bold
  let sHl := (stateOf "theorem t : True := trivial -- c" 60 12).prepareFrame
  let _ ← frame b none (render sHl 60 12)
  let log ← Stub.take rec_
  check r "highlight: theorem keyword fg + bold"
    (log.contains s!"run {col} 0 \"theorem\" fg=rgb 86 156 214 bold") s!"{log}"
  check r "highlight: comment italic green"
    ((runs log).any fun l =>
        (l.splitOn "\"-- c\" fg=rgb 106 153 85").length > 1 && l.endsWith "italic") s!"{log}"
  -- 3. second frame after typing: only dirty cells
  let (st2, _) := updateKey st (.char 'q')
  let s2 := render st2 60 12
  let _ ← frame b (some s1) s2
  let log ← Stub.take rec_
  let dirtyRows := (List.range 12).filter fun i => s1.cells[i]! != s2.cells[i]!
  check r "second frame: only changed rows" (runRows log == dirtyRows)
      s!"{runRows log} vs {dirtyRows}"
  check r "second frame: row 0 redraws from the edit"
      ((runs log).any fun l => l.startsWith s!"run {col} 0 \"q")
    s!"{log}"
  check r "second frame: cursor moved" (log.contains s!"cursor {col + 1} 0")
  let _ ← frame b (some s2) s2
  check r "unchanged frame: no runs" ((runs (← Stub.take rec_)).isEmpty)
  -- 4. resize and lost canvas repaint everything
  let s3 := render st2 70 14
  let _ ← frame b (some s2) s3
  check r "gui draw: a resize repaints every row" (runRows (← Stub.take rec_) == List.range 14)
  rec_.lostRef.set true
  let _ ← frame b (some s3) s3
  let log ← Stub.take rec_
  check r "lost canvas: full repaint" (log[0]? == some "begin lost" && runRows log == List.range 14)
  -- 5. key decoding
  let ctrl := Keys.ctrlBit
  let ch (c : Char) := Keys.charBit ||| c.toNat.toUInt32
  let keys := Keys.decode #[265, 264, 263, 262, 257, 259, 261, 268, 269, 266, 267, 290, 256, 258,
    ctrl ||| 83, ch 'a', ch 'é', ch '∀', ctrl ||| ch 's', 65, ctrl ||| 268, 340]
  check r "gui input: the host key codes map to keys"
      (keys == #[.up, .down, .left, .right, .enter, .backspace, .delete, .home, .endKey,
    .pageUp, .pageDown, .fn 1, .esc, .tab, .ctrl 's', .char 'a', .char 'é', .char '∀', .ctrlHome])
    s!"{repr keys}"
  -- 6. the loop on the stub: keys reach the reducer, resize reaches the state, quit ends it
  let lr ← Stub.new 60 12
  let lb := Stub.backend lr
  lr.keys.set #[.char 'h', .char 'i', .enter]
  let some sh ← step lb {} { st := stateOf "" 60 12 } | check r "loop step" false; return
  check r "gui loop: typed text reaches the buffer"
      (sh.st.buf.lines == #["hi", ""]) s!"{sh.st.buf.lines}"
  -- typing marks the buffer dirty, which retitles the window before the frame (in the GUI's own
  -- `name • — IDEiL` format)
  let log ← Stub.take lr
  check r "loop: title follows dirty" (log.contains "title untitled.lean • — IDEiL") s!"{log}"
  let log := log.filter (!·.startsWith "title ")
  -- After the frame the loop gives the input method the place of its candidate window and the
  -- text before the caret (`Composition.push?`, due after typed text). This stub has no pixel
  -- chrome, so there is no place: the call gives the last place (0 0 1 1) and the empty text.
  -- It is one call after the frame's end, not a second frame.
  let ends := log.filter (· == "end")
  let after := log.extract ((log.findIdx? (· == "end")).getD log.size + 1) log.size
  check r "loop: one frame presented"
    (log[0]? == some "begin" && (log.filter (· == "begin")).size == 1 && ends.size == 1 &&
      after.size == 1 && after.all fun l => l.startsWith "ime-rect 0 0 1 1 " && l.endsWith " ")
    s!"{log.filter (!·.startsWith "run ")}"
  lr.sizeRef.set (80, 20)
  let some sh ← step lb {} sh | check r "loop resize" false; return
  check r "gui loop: a resize changes the size and repaints"
      (sh.st.cols == 80 && sh.st.rows == 20 && runRows (← Stub.take lr) == List.range 20)
  lr.keys.set #[.fn 9]
  let some sh ← step lb {} sh | check r "loop goals" false; return
  check r "loop: F9 toggles goals" sh.st.showGoals
  let log ← Stub.take lr
  check r "loop: F9 shows the infoview's Tactic state" ((runs log).any fun l =>
    (l.splitOn "Tactic state").length > 1) s!"{log}"
  -- F1 draws the palette box, typing filters, Enter runs the command
  let _ ← Stub.take lr
  lr.keys.set #[.fn 1]
  let some sh ← step lb {} sh | check r "palette step" false; return
  let log ← Stub.take lr
  check r "loop: F1 draws the palette"
      ((runs log).any fun l => (l.splitOn QuickPick.commandsTitle).length > 1)
    s!"{log}"
  lr.keys.set ("toggle infov".toList.map Key.char).toArray
  let some sh ← step lb {} sh | check r "palette filter step" false; return
  let log ← Stub.take lr
  check r "gui loop: typing filters the palette list"
      (((runs log).any fun l => (l.splitOn "Lean: Toggle Infoview").length > 1) &&
    !((runs log).any fun l => (l.splitOn "File: Save").length > 1)) s!"{log}"
  lr.keys.set #[.enter]
  let some sh ← step lb {} sh | check r "palette enter step" false; return
  check r "loop: Enter runs the command" (!sh.st.showGoals && sh.st.overlay.isNone)
  -- Ctrl-F draws the find bar; F10 shows the panel's Problems tab
  let _ ← Stub.take lr
  lr.keys.set #[.ctrl 'f']
  let some sh ← step lb {} sh | check r "find step" false; return
  let log ← Stub.take lr
  check r "loop: Ctrl-F draws the find bar" (sh.st.find?.isSome &&
    (runs log).any fun l => (l.splitOn "Find:").length > 1) s!"{log}"
  lr.keys.set #[.esc, .fn 10]
  let some sh ← step lb {} sh | check r "problems step" false; return
  let log ← Stub.take lr
  check r "loop: F10 shows the problems panel" (sh.st.find?.isNone && sh.st.build.visible &&
    (runs log).any fun l => (l.splitOn "[Problems (0)]").length > 1) s!"{log}"
  lr.keys.set #[.ctrl 'q', .ctrl 'q', .tab, .enter]
  let quit ← step lb {} sh
  check r "loop: quit (dirty buffer, confirmed by its Discard; the second Ctrl-Q answers nothing)"
    quit.isNone
  -- In the focused infoview, Down then Enter collapses the first goal
  -- The infoview auto-shows only when the editor keeps 60 columns: 100 wide
  let ir ← Stub.new 100 20
  let ib := Stub.backend ir
  let hp : UIHyp := { names := #["hp"], type := "p" }
  let g : UIGoals := { goals := #[{ userName? := some "left", type := "p", hyps := #[hp] }] }
  let s0 := ((stateOf "theorem t : p := by\n  exact hp\n" 100 20).applyEngineUpdate
    { goals := some (g, ⟨1, 2⟩) })
  ir.keys.set #[.fn 6, .down, .enter]
  let some sh ← step ib {} { st := s0 } | check r "infoview step" false; return
  let log ← Stub.take ir
  check r "infoview: auto-shown, Enter collapses the goal" (sh.st.showGoals &&
    sh.st.cur.info.isCollapsed (.goal 0) &&
    (runs log).any fun l => (l.splitOn "▸").length > 1) s!"{log}"
  -- 7. modifiers, mouse, resize/close events, platform calls
  let evs := Keys.decodeEvents #[263 ||| Keys.shiftBit, 262 ||| Keys.altBit, ch 'x' ||| Keys.altBit]
  check r "gui input: key events carry their modifiers"
      (evs == #[.key .left { shift := true }, .key .right { alt := true }, .key (.char 'x')])
    s!"{repr evs}"
  -- press left at (25, 45) px with Shift, drag with Cmd, wheel down; a partial trailing event
  let ms := Mouse.decode 10 20 #[(32 : UInt32), 25, 45, 2 + 8 + 64, 100, 0, 4 + 24, 0, 0, 1]
  check r "gui input: mouse events decode with cells and modifiers" (ms == #[
    { kind := .press, button := .left, col := 2, row := 2, mods := { shift := true } },
    { kind := .drag, button := .right, col := 10, row := 0, mods := { ctrl := true } },
    { kind := .wheelDown, button := .none, col := 0, row := 0 }]) s!"{repr ms}"
  let mr ← Stub.new 60 12
  let mb := Stub.backend mr
  mr.mouseRef.set #[{ kind := .press, col := 7, row := 1 }]
  mr.events.set #[.resize 70 15]
  mr.sizeRef.set (70, 15)
  let some sh ← step mb {} { st := typeStr (stateOf "" 60 12) "ab" }
    | check r "event step" false; return
  check r "gui loop: one step applies a resize event"
      (sh.st.cols == 70 && sh.st.rows == 15 && runRows (← Stub.take mr) == List.range 15)
  check r "gui loop: one step counts a single click" (sh.lastClick.map (·.2.2.2) == some 1)
  mr.mouseRef.set #[{ kind := .press, col := 7, row := 1 }]
  let some sh ← step mb {} sh | check r "double click step" false; return
  check r "gui loop: a second click counts as a double click" (sh.lastClick.map (·.2.2.2) == some 2)
  mr.closeRef.set true
  let some sh ← step mb {} sh | check r "close asks" false; return
  check r "step: close on dirty asks"
      (sh.st.mode == .confirmQuit && sh.st.message == sh.st.quitPromptFor)
  let some sh ← step mb {} sh | check r "close edge" false; return
  check r "step: close is edge-triggered" (sh.st.mode == .confirmQuit)
  mr.closeRef.set true
  let some sh ← step mb {} sh | check r "step: a second close does not answer the question" false
  check r "step: a second close does not answer the question" (sh.st.mode == .confirmQuit)
  mr.keys.set #[.tab, .enter]
  let quit ← step mb {} sh
  check r "step: the question's Discard quits" quit.isNone
  let _ ← Stub.take mr
  let sh ← runCmds {} (platformOf mb) sh #[.setTitle "a.lean • IDEiL", .setClipboard "x y"]
  let log ← Stub.take mr
  -- The GUI titles the window itself (`guiTitle`), the terminal-format command is dropped
  check r "title command dropped, clipboard in log" (log == #["clip set \"x y\""]) s!"{log}"
  mr.clipRef.set (some "pasted")
  -- the quit dialog closed
  let sh ← runCmds {} (platformOf mb)
      { sh with st := { sh.st with mode := .normal, overlay := none } } #[.requestPaste]
  check r "gui loop: a paste request inserts the clipboard text"
      (sh.st.buf.lines == #["abpasted"] && sh.changed)
    s!"{sh.st.buf.lines}"
  -- `.openFile` from the loop opens a tab; the tab bar takes row 0
  let tmp ← IO.FS.createTempDir
  let other := tmp / "other.lean"
  IO.FS.writeFile other "def other := 1\n"
  let or_ ← Stub.new 60 12
  let ob := Stub.backend or_
  let sh0 : Shell := { st := stateOf "def a := 1" 60 12 }
  let some sh1 ← step ob {} sh0 | check r "openFile step" false; return
  let _ ← Stub.take or_
  let sh2 ← runCmds {} (platformOf ob) sh1 #[.openFile other]
  let some sh3 ← step ob {} sh2 | check r "openFile frame" false; return
  let log ← Stub.take or_
  check r "openFile: second tab active" (sh3.st.docs.size == 2 && sh3.st.active == 1 &&
    sh3.st.buf.lines == #["def other := 1"]) s!"{sh3.st.docs.size} {sh3.st.buf.lines}"
  check r "gui loop: opening a file retitles the window"
      (log.contains "title other.lean — IDEiL") s!"{log}"
  check r "openFile: tab bar on row 0" ((runs log).any fun l =>
    (l.splitOn " ").getD 2 "" == "0" && (l.splitOn "other.lean").length > 1) s!"{log}"
  check r "openFile: text moves to row 1" ((runs log).any fun l =>
    -- `def` and `1` are coloured runs of their own
    (l.splitOn " ").getD 2 "" == "1" && (l.splitOn " other := ").length > 1) s!"{log}"
  -- Ctrl-V with the stub clipboard pastes; without one the internal clipboard is used
  or_.clipRef.set (some "clip!")
  or_.keys.set #[.ctrl 'v']
  let some sh4 ← step ob {} sh3 | check r "paste step" false; return
  check r "ctrl-v pastes the platform clipboard" (sh4.st.buf.lines == #["clip!def other := 1"])
    s!"{sh4.st.buf.lines}"
  or_.clipRef.set none
  let sh5 ← runCmds {} (platformOf ob) { sh4 with st := { sh4.st with clipboard := "int" } }
      #[.requestPaste]
  check r "requestPaste falls back to the internal clipboard"
      (sh5.st.buf.lines == #["clip!intdef other := 1"])
    s!"{sh5.st.buf.lines}"
  Ideil.Rt.IO.removeAll tmp
  -- Truecolour, 256-colour and italic reach the backend
  check r "styleStr rgb idx italic"
      (Stub.styleStr { fg := .rgb 1 2 3, bg := .idx 236, italic := true } ==
    "fg=rgb 1 2 3 bg=idx 236 \
          italic" && Stub.styleStr { bold := true, italic := true, underline := true } ==
    "bold italic underline")
  let _ ← Stub.take rec_
  let _ ←
    frame b none ((Screen.blank 4 1).putStr 0 0 "ab" { fg := .rgb 10 20 30, italic := true })
  let log ← Stub.take rec_
  check r "frame logs rgb italic" (log.contains "run 0 0 \"ab\" fg=rgb 10 20 30 italic") s!"{log}"
  -- A wide glyph's blank continuation run is drawn before the glyph that overhangs it
  let wp := plan none ((Screen.blank 4 1).putStr 0 1 "漢" red)
  check r "wide glyph plan order" (wp.toList.take 4 ==
    [.run 0 0 " " {}, .run 2 0 " " red, .run 1 0 "漢" red, .run 3 0 " " {}]) s!"{repr wp}"
  -- `\alpha` typed through the loop: underlined while pending, `α` afterwards
  let ar ← Stub.new 60 12
  let ab := Stub.backend ar
  ar.keys.set ("\\alp".toList.map Key.char).toArray
  let some sa ← step ab {} { st := stateOf "" 60 12 } | check r "abbrev step" false; return
  let log ← Stub.take ar
  check r "loop: pending abbreviation underlined" ((runs log).any fun l =>
    (l.splitOn "alp\" fg=").length > 1 && (l.splitOn "underline").length > 1) s!"{runs log}"
  ar.keys.set ("ha".toList.map Key.char).toArray
  let some sa ← step ab {} sa | check r "abbrev step 2" false; return
  let log ← Stub.take ar
  check r "loop: \\alpha becomes α, no underline" (sa.st.buf.lines == #["α"] &&
    ((runs log).any fun l => (l.splitOn "\"α").length > 1) &&
    !((runs log).any fun l => (l.splitOn "underline").length > 1)) s!"{runs log}"
  -- Ctrl-B shows the file tree (listed by a shell job), a click on a row opens the file
  let ttmp ← IO.FS.createTempDir
  IO.FS.createDirAll (ttmp / "sub")
  IO.FS.createDirAll (ttmp / ".git")
  IO.FS.writeFile (ttmp / "a.lean") "def a := 1\n"
  IO.FS.writeFile (ttmp / "zz.lean") "def zz := 2\n"
  let tr ← Stub.new 120 30
  let tb := Stub.backend tr
  let tst := { stateOf "def a := 1" 120 30 with tree := FileTree.ofRoot ttmp ttmp }
  tr.keys.set #[.ctrl 'b']
  let some ts0 ← step tb {} { st := tst } | check r "tree step" false; return
  -- the listing comes back as `Event.app (.dirLoaded …)` on a later frame
  let mut ts := ts0
  for _ in [0:200] do
    if ts.st.tree.rootNode.children.isSome then break
    IO.sleep 5
    let some ts' ← step tb {} ts | break
    ts := ts'
  let some ts1 ← step tb {} ts | check r "tree frame" false; return
  let _ ← Stub.take tr
  let some ts2 ← step tb {} { ts1 with prev := none } | check r "tree full frame" false; return
  let log ← Stub.take tr
  let rootName := (Path.normPath ttmp).fileName.getD ""
  check r "Ctrl-B shows the tree" (ts2.st.prefs.sidebar &&
    ((runs log).any fun l => (l.splitOn s!"▾ {rootName}").length > 1) &&
    ((runs log).any fun l => (l.splitOn "▸ sub").length > 1) &&
    !((runs log).any fun l => (l.splitOn ".git").length > 1)) s!"{runs log}"
  -- rows: 0 root, 1 sub, 2 a.lean, 3 zz.lean
  let click : Mouse := { kind := .press, button := .left, col := 4, row := 3 }
  let (_, cc) := update ts2.st (.mouse click)
  check r "click on a row emits openFile" (cc == #[.openFile (Path.normPath ttmp / "zz.lean")])
      s!"{repr cc}"
  tr.mouseRef.set #[click]
  let some ts3 ← step tb {} ts2 | check r "tree click step" false; return
  check r "click opens the file in a tab"
      (ts3.st.docs.size == 2 && ts3.st.buf.lines == #["def zz := 2"])
    s!"{ts3.st.docs.size} {ts3.st.buf.lines}"
  Ideil.Rt.IO.removeAll ttmp
  -- Ctrl-click asks for the definition (the answer opens the target through
  -- `Cmd.openFile`); the completion popup is drawn by the backend
  let ns := stateOf "def a := 1\ndef b := a" 60 12
  let ctrlClick : Mouse :=
      { kind := .press, button := .left, col := State.textLeft + 9, row := 1, mods :=
          { ctrl := true } }
  let (n1, _) := update ns (.mouse ctrlClick)
  check r "Ctrl-click emits the definition request" (n1.buf.cur == ⟨1, 9⟩ &&
    (n1.navReq?.map (·.kind)) == some .definition) s!"{repr n1.navReq?}"
  let n2 := n1.applyEngineUpdate { definitions := some (n1.navReqId,
    #[{ path := "/tc/Init/Prelude.lean", selection := (⟨3, 4⟩, ⟨3, 8⟩), readOnly := true }]) }
  let (_, nc) := update n2 (.tick 100)
  check r "the definition answer emits openFile"
      (nc.contains (.openFile "/tc/Init/Prelude.lean" true (some ⟨3, 4⟩))) s!"{repr nc}"
  let cs := { (stateOf "#check Nat." 60 12).setBuf
                ((Buffer.ofString "#check Nat.").setCursor ⟨0, 11⟩) with
    completion? :=
                CompletionState.make
                #[{ label := "succ", detail? := some "Nat → Nat" }, { label := "pred" }]
      ⟨0, 11⟩ ((Buffer.ofString "#check Nat.").setCursor ⟨0, 11⟩) }
  let _ ← frame b none (render cs 60 12)
  let log ← Stub.take rec_
  check r "gui draw: the completion popup is drawn"
      ((runs log).any (fun l => (l.splitOn "succ").length > 1) &&
    (runs log).any (fun l => (l.splitOn "pred").length > 1)) s!"{runs log}"

/-- What the GUI test program can run. -/
def program : LeanTests.Support.Program where
  name := "ideil-gui-test"
  env := [
    ⟨"IDEIL_TEST_UNITS=NAME,…",
      "the units with these names (the lines of `LeanTests/StubUnits.lean`)"⟩,
    ⟨"IDEIL_TEST_SHARD=K/N", "one shard of the units, or the timing units (`timing`)"⟩,
    ⟨"IDEIL_OUTLINE_KEYS_SCRATCH_ONLY=1",
      "the OUTLINE section, the key reference and the scratchpad alone"⟩,
    ⟨"IDEIL_EDITOR_BEHAVIOUR_ONLY=1", "smart case, kept scroll and other editor behaviour alone"⟩,
    ⟨"IDEIL_GOALS_FIND_REPLACE_ONLY=1",
      "goals while a file is checked, find and replace, keys in large files alone"⟩,
    ⟨"IDEIL_HOT_EXIT_ONLY=1", "recovery copies and hot exit alone"⟩,
    ⟨"IDEIL_LINK_SCAN_DIALOGS_ONLY=1",
      "links in the workspace scan, shown names, delete dialogs alone"⟩,
    ⟨"IDEIL_LONG_LINES_ZOOM_ONLY=1", "very long lines and zoom alone"⟩,
    ⟨"IDEIL_MATH_COST_ONLY=1", "what looking at a formula may cost alone"⟩,
    ⟨"IDEIL_MATH_EDGES_ONLY=1", "the math preview at its edges alone"⟩,
    ⟨"IDEIL_PANE_MATH_ONLY=1", "formulas in hovers and the infoview alone"⟩,
    ⟨"IDEIL_SCROLLBAR_POINTS_ONLY=1", "scroll bars dragged and pressed in points alone"⟩,
    ⟨"IDEIL_SCROLL_CHECKS_ONLY=1", "scrolling alone"⟩,
    ⟨"IDEIL_SYMLINK_CHECKS_ONLY=1", "symbolic links alone"⟩,
    ⟨"IDEIL_THEME_BUDGET_ONLY=1", "the theme designer's budgets alone"⟩,
    ⟨"IDEIL_THEME_CHECK_ONLY=1", "the theme designer's Check page alone"⟩,
    ⟨"IDEIL_THEME_COMPOSE_ONLY=1", "the theme designer's composed preview alone"⟩,
    ⟨"IDEIL_THEME_FILES_TERMINAL_ONLY=1", "theme files and the terminal's input alone"⟩,
    ⟨"IDEIL_THEME_FIXES_ONLY=1", "the theme designer's fixes alone"⟩,
    ⟨"IDEIL_THEME_PAIR_ONLY=1", "the light and dark pair alone"⟩,
    ⟨"IDEIL_THEME_PIXEL_ONLY=1", "the theme designer's pixel chrome alone"⟩,
    ⟨"IDEIL_THEME_SLOTS_ONLY=1", "the newly drawn slots alone"⟩,
    ⟨"IDEIL_THEME_SUITES_ONLY=1",
      "the paint provenance and all suites of the theme designer alone"⟩,
    ⟨"IDEIL_TRUST_FIXES_ONLY=1", "the trust banner and its fixes alone"⟩,
    ⟨"IDEIL_TRUST_RECORDS_ONLY=1",
      "the tree walks, the trust store and the modules over them alone"⟩,
    ⟨"IDEIL_UNSAVED_ONLY=1", "unsaved work is never lost without a word alone"⟩,
    ⟨"IDEIL_VIEW_CONSISTENCY_ONLY=1", "a view that changed under the user alone"⟩,
    ⟨"IDEIL_WALKS_ONLY=1", "the rules of the tree walks alone"⟩,
    ⟨"IDEIL_WORKSPACE_TOOLCHAIN_ONLY=1", "workspace detection and the toolchain alone"⟩,
    ⟨"IDEIL_LARGE_FILE_BENCH=1", "the table of keys in a large file"⟩,
    ⟨"IDEIL_FAR_JUMP_BENCH=1", "the table of far jumps"⟩,
    ⟨"IDEIL_LONG_LINE_BENCH=1",
      "the table of long lines (also IDEIL_LONG_LINE_TYPE=1, IDEIL_LONG_LINE_PROFILE=KIND)"⟩,
    ⟨"IDEIL_UNDO_BENCH=1", "the table of undo steps"⟩,
    ⟨"IDEIL_LARGE_FILE_CHROME_BENCH=1", "the phases of a large file of declarations"⟩,
    ⟨"IDEIL_CODE_FOLDING_BENCH=1", "the keys and frames of a folded file"⟩
  ]

-- one `do` block of every module's run: deeper than the default limit
set_option maxRecDepth 1024 in
/-- Runs every check of the GUI test binary and prints the totals. The test units are the lines of
`LeanTests.StubUnits.all` (`LeanTests/StubUnits.lean`, `LeanTests/Support/Units.lean`):
`IDEIL_TEST_SHARD=k/n` runs one shard of them, `IDEIL_TEST_SHARD=timing` the timing units under the
timing lock, `IDEIL_TEST_UNITS` the units it names, `--all` every unit; the variables of `program`
run a part alone, and a start without a selection is refused (`LeanTests/Support/Args.lean`). -/
private def checks (args : List String) : IO UInt32 := LeanTests.Support.withScratch do
  -- this executable started as a settings writer by the settings files' checks: first, before the
  -- scratch folder (`disableHomeFiles`), which a writer that kills itself would leave behind
  if let some code ← LeanTests.SettingsFiles.writerChild then return code
  -- started as a start that only makes the computer's id (`LeanTests/SharedSettingsFolder.lean`)
  if let some code ← LeanTests.SharedSettingsFolder.idChild then return code
  if let some code ← LeanTests.Support.argsAnswered? program args then return code
  let r ← IO.mkRef ({} : Result)
  disableHomeFiles  -- never the user's ~/.config/ideil-cad/ files (Support.Check)
  -- the test build's frame loop, as the scripted flows run it: presented frames are kept for the
  -- probes (`IdeilGui.Probe.wanted`), and no hook is read (the caller's `IDEIL_*` variables are
  -- not honoured; a check that needs a hook installs its own table and restores this one)
  Ideil.Rt.TestHooks.table.set (some { read := fun _ => pure none, names := #[] })
  -- the large-file and far-jump tables only (`LeanTests/LargeFileKeys.lean`, `FarJump.lean`)
  if ← FarJump.benchesAsked then return 0
  if ← LongLine.benchAsked then return 0  -- the long-line table only
  if ← UndoSteps.benchAsked then return 0  -- the undo-step table only
  -- the phase table of the large file of declarations only (`LeanTests/LargeFileChrome.lean`)
  if (← IO.getEnv "IDEIL_LARGE_FILE_CHROME_BENCH") == some "1" then
    LargeFileChrome.bench
    return 0
  -- the time of a keystroke in a folded file only (`LeanTests/CodeFolding.lean`)
  if (← IO.getEnv "IDEIL_CODE_FOLDING_BENCH") == some "1" then
    LeanTests.CodeFolding.bench
    return 0
  -- what each test module's `run` gets
  let ck : LeanTests.Support.Check := fun n ok d => check r n ok d
  if let some code ← thSuites r ck then return code
  if let some code ← thFixOnly r ck then return code
  if let some code ← fe17Only r ck then return code  -- the scrolling checks alone
  if let some code ← fe18Only r ck then return code  -- the last surfaces by points alone
  if let some code ← fxFe2Only r ck then return code  -- changed views and presses alone
  -- goals while checking, find and keys in large files alone
  if let some code ← fxFe2cOnly r ck then return code
  if let some code ← fxFe2bOnly r ck then return code  -- scroll bars, presses alone
  if let some code ← fxFe1cOnly r ck then return code  -- long lines and zoom alone
  if let some code ← fxFe1bOnly r ck then return code  -- the editor-behaviour fixes alone
  -- `IDEIL_HOT_EXIT_ONLY=1`: the recovery-copy and hot-exit checks alone
  if (← IO.getEnv "IDEIL_HOT_EXIT_ONLY").isSome then
    LeanTests.HotExit.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  -- `IDEIL_UNSAVED_ONLY=1`: the checks that unsaved work is never lost without a word, alone
  if (← IO.getEnv "IDEIL_UNSAVED_ONLY").isSome then
    LeanTests.UnsavedWork.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  -- `IDEIL_SYMLINK_CHECKS_ONLY=1`: the symbolic-link checks alone
  if (← IO.getEnv "IDEIL_SYMLINK_CHECKS_ONLY").isSome then
    LeanTests.SymlinkOperations.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  -- `IDEIL_LINK_SCAN_DIALOGS_ONLY=1`: the links in the workspace scan, shown names and delete
  -- dialogs alone
  if (← IO.getEnv "IDEIL_LINK_SCAN_DIALOGS_ONLY").isSome then
    LeanTests.SymlinkScanDeleteDialogs.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  -- `IDEIL_TRUST_FIXES_ONLY=1`: the trust fixes found by using the app (the banner's colours, the
  -- close
  -- request, the prompt after a menu, Stop Trusting, shown names) and the modules they touch
  if (← IO.getEnv "IDEIL_TRUST_FIXES_ONLY").isSome then
    LeanTests.TrustFixes.run ck
    LeanTests.TrustPrompt.run ck
    LeanTests.WorkspaceTrust.run ck
    LeanTests.ProductBuild.run ck
    LeanTests.InvisibleChars.run ck
    LeanTests.HotExit.run ck
    LeanTests.SymlinkScanDeleteDialogs.run ck
    LeanTests.TrustRecords.run ck
    LocalHardening.run ck
    PixelHitPath.run ck
    PixelChrome.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  -- `IDEIL_WORKSPACE_TOOLCHAIN_ONLY=1`: the modules over the workspace detection and the toolchain
  -- rules (the
  -- toolchain name, trust's subjects, blueprint folders and builds, the welcome page's projects)
  if (← IO.getEnv "IDEIL_WORKSPACE_TOOLCHAIN_ONLY").isSome then
    RepoHardening.run ck
    LeanTests.WorkspaceTrust.run ck
    LeanTests.TrustPrompt.run ck
    LeanTests.TrustRecords.run ck
    WebPageRegressions.run ck
    BlueprintBuild.run ck
    BlueprintFreshness.run ck
    WelcomeTab.run ck
    LeanTests.AutoBlueprintUi.run ck
    LeanTests.CodeSiteUi.run ck
    LeanTests.SiteGenerator.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  -- theme files and terminal input begin
  -- `IDEIL_THEME_FILES_TERMINAL_ONLY=1`: the theme files and the terminal's input (string control
  -- sequences,
  -- the settings folder's reader and writer, export, Save Theme, the recipe digest)
  if (← IO.getEnv "IDEIL_THEME_FILES_TERMINAL_ONLY").isSome then
    LeanTests.StringSequences.run ck
    LeanTests.SettingsFiles.run ck
    ThTermColors.run ck
    ThFile.run ck
    ThRecipeJobs.run ck
    ThImport.run ck
    ThPair.run ck
    LeanTests.NoSettingsFolder.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  -- theme files and terminal input end
  -- `IDEIL_WALKS_ONLY=1`: the tree walks' rules and the repository's `.git` behind a link alone;
  -- `IDEIL_TRUST_RECORDS_ONLY=1`: those and the modules over the code they share (the walks, the
  -- trust
  -- store and its hooks, the blueprint build's start, the product's hooks)
  let fxtr2b := (← IO.getEnv "IDEIL_TRUST_RECORDS_ONLY").isSome
  if (← IO.getEnv "IDEIL_WALKS_ONLY").isSome || fxtr2b then
    LeanTests.TreeWalks.run ck
    if fxtr2b then
      LeanTests.TrustRecords.run ck
      LeanTests.ProductBuild.run ck
      LeanTests.WorkspaceTrust.run ck
      LeanTests.TrustPrompt.run ck
      LeanTests.SymlinkScanDeleteDialogs.run ck
      LeanTests.SymlinkOperations.run ck
      BlueprintBuild.run ck
      ReadyToProve.run ck
      BlueprintFreshness.run ck
      ResidentBuilds.run ck
      LeanTests.CodeSiteUi.run ck
      LeanTests.SiteGenerator.run ck
    let res ← r.get
    IO.println s!"gui stub: {res.passed} passed, {res.failed} failed"
    return if res.failed == 0 then 0 else 1
  let selected := (← LeanTests.Support.unitPick) != .all
  if let some code ← LeanTests.Support.nothingAsked? program args selected then return code
  LeanTests.StubUnits.all r ck coreChecks
  let res ← r.get
  let failed := res.failed + (← LeanTests.Support.unitErrors.get)  -- the units that threw
  IO.println s!"gui stub: {res.passed} passed, {failed} failed{← notComparableNote}"
  return if failed == 0 then 0 else 1

/-- The checks (`checks`), then the end of the process with their exit code. It does not wait for
the tasks that still run: a computation that a check has left waits for tasks of its own, which no
longer start once `main` has returned, so a `main` that returns could wait for it for ever. -/
def main (args : List String) : IO UInt32 := do
  let code ← checks args
  (← IO.getStdout).flush
  IO.Process.exit code.toUInt8
