/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.SmoothScroll
import Ideil.UI.Panel

/-!
# What is drawn, what a press hits and what is kept stay one view

Checks, through the reducer and the GUI shell's point events as a user drives them, that a view
changed under the user (a list that shrinks or is replaced, an ease in progress, a zoom) is drawn
in its normal form and that a press lands on what is drawn:

* `panelShrink`: the panel's lists (Problems, Search, References) after a wheel notch, when the list
  shrinks or a new one replaces it: the first row is drawn whole at the body's top, and a press on
  each drawn row selects and jumps to that row's item.
* `sameFileJobs`: a background answer (the lexer's catch-up of a large file, its outline tasks) is
  taken only by the tab that asked for it: a tab closed without saving and opened again under the
  same path, at the same text version, keeps its own colours and outline until its own answer
  comes; a tab saved under a name while its catch-up runs asks for the next one at once.
* `easeOwnership`: with smooth scrolling on, a press during an ease lands on the line or item drawn
  under the pointer (the shell's order: a tick, then the press mapped with the frame drawn last); a
  run over a popup that closes scrolls nothing under it; a press on another tab during the editor's
  ease leaves the first tab at the ease's target.
* `zoomOut`: a zoom out while the editor, the infoview, the build output and the completion list are
  scrolled by part of a row leaves each with less than a row scrolled out, the editor's first line
  the one drawn at the top.
* `zoomBothWays`: a zoom out and a zoom in, each through the three places a new cell height reaches
  the state (the reducer's resize, the shell's geometry update `pxSync` with the stub's font, and
  the frame's `prepareFrame` with no resize), leave every surface whose rows are the cell high (the
  editor's tabs, the infoview, the build output, the completion list, the scratch output) with less
  than a row scrolled out, and the editor's first line the one drawn at the top.
* `reloadedBackground`: a tab reloaded from the disk while another is shown is compared in the next
  frame only (its scan of invisible characters then holds its very lines), its summary right.
* `pointPass`: each step of the GUI shell's point pass (the search tree's twisties, the tab strip's
  thumb, the toasts' close buttons) through one step of the shell's own loop on the stub back end:
  what the step changes is kept by the shell (`IdeilGui.pxPass`), as the stub checks assume.
-/

namespace ViewConsistency

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)

/-- The first text op of a painter's output: its top and its text. -/
def firstText (ops : Array ChromeOp) : Option (Nat × String) :=
  ops.findSome? fun | .text _ y t .. => some (y, t) | _ => none

/-- `n` problems, problem `i` on line `7 i`. -/
def diagsOf (n : Nat) : Array Diag := (Array.range n).map fun i =>
  { start := ⟨i * 7, 0⟩, stop := ⟨i * 7, 3⟩, severity := .error, message := s!"problem {i}" }

/-- The panel's lists after a notch, when the list under the view changes. -/
def panelShrink (check : Check) : IO Unit := do
  let s0 := PaneScroll.panelScene .problems
  let some p := (layout s0).px | check "view consistency: panel geometry" false ""; return
  let b := PxPanel.bodyRect p
  let x := b.x + 120
  -- Problems: a notch over 80 problems (2 rows and 6 points), then the problems shrink to 3
  let s1 := PaneScroll.wheel s0 x (b.y + 30)
  check "view consistency problems: a notch leaves a view part of a row down"
    ((PxPanelList.view? s1).any fun (_, sub) => sub > 0) s!"{PxPanelList.view? s1}"
  let s2 := PixelHitPath.settle (s1.modifyDoc fun d => { d with diagnostics := diagsOf 3 })
  let ops := PxPanel.problemOps s2 p
  check "view consistency problems: shrunk to 3, the first row is drawn whole at the body's top"
    (PxPanelList.viewSub s2 == 0 && PxPanelList.problemStart s2 (b.h / VsM.rowH) == 0 &&
      (firstText ops).any (·.1 ≥ b.y))
    s!"view {PxPanelList.view? s2}, first text {firstText ops}, body top {b.y}"
  let mut bad : Array String := #[]
  for k in [0:3] do
    let s3 := PaneScroll.press s2 x (b.y + k * VsM.rowH + VsM.rowH / 2)
    if s3.panel.probSel != k || s3.buf.cursor.line != k * 7 then
      bad := bad.push s!"row {k}: problem {s3.panel.probSel}, line {s3.buf.cursor.line}"
  check "view consistency problems: a press on each drawn row selects it and jumps to its line"
    bad.isEmpty s!"{bad}"
  -- scrolled to the end, the list shrinks by ten: drawn at the deepest position, no empty strip
  let s4 := PaneScroll.wheels s0 x (b.y + 30) 40
  let s5 := PixelHitPath.settle (s4.modifyDoc fun d => { d with diagnostics := diagsOf 70 })
  let (mx, mxSub) := RowScroll.maxOf (fun _ => VsM.rowH) 70 b.h
  check "view consistency problems: at the end, 80 shrunk to 70: the last row at the bottom"
    (PxPanelList.view? s5 == some (mx, mxSub) && s5.panel.probScroll == mx)
    s!"{PxPanelList.view? s5} want {(mx, mxSub)}, cell scroll {s5.panel.probScroll}"
  -- Search: two notches, then a new search (one hit, then many): shown from its top, whole
  let t0 := PaneScroll.panelScene .search
  let t1 := PaneScroll.wheels t0 x (b.y + 30) 2
  for q in ["v299 ", "v1"] do
    let id := t1.search.nextId
    let (t2, _) := t1.startSearch q
    let hits := (Search.merge #[] (t2.search.buffers.map fun b => (b.tab.path, b.lines)) q).1
    let t3 := PixelHitPath.settle (update t2 (.app (.searchDone id hits { count := hits.size }))).1
    let ds := PxPanelList.drows t3
    let ops := PxPanelList.ops t3
    check s!"view consistency search: a new search ({q}) is drawn from its first row, whole"
      (PxPanelList.viewSub t3 == 0 && PxPanelList.windowStart t3 (b.h / VsM.rowH) ds == 0 &&
        ds.size > 0 && (firstText ops).any (·.1 ≥ b.y))
      s!"{ds.size} rows, view {PxPanelList.view? t3}, first text {firstText ops}"
  -- References: a scrolled list answered again is shown from its top
  let refs := (Array.range 40).map fun i => ((System.FilePath.mk "/w/a.lean"), (⟨i, 0⟩ : Pos), "r")
  let r0 := PixelHitPath.settle { t0 with panel := t0.panel.setReferences refs }
  let r1 := PaneScroll.wheels r0 x (b.y + 30) 2
  let r2 := PixelHitPath.settle { r1 with panel := r1.panel.setReferences (refs.extract 0 30) }
  check "view consistency references: answered again, the list is shown from its top"
    ((PxPanelList.view? r1).isSome && PxPanelList.viewSub r2 == 0 &&
      PxPanelList.windowStart r2 (b.h / VsM.rowH) (PxPanelList.drows r2) == 0)
    s!"{PxPanelList.view? r1} then {PxPanelList.view? r2}"

/-- 3,000 lines; every tenth a string holding dollars (formulas only inside a comment). -/
def bigBody : String := "\n".intercalate ((List.range 3000).map fun i =>
  if i % 10 == 5 then s!"def s{i} : String := \"$x^\{{i}}$ and $y_\{{i}}$\""
  else s!"def v{i} : Nat := {i}")

/-- The tab the shell opens for `path` with `body`. -/
def fileDoc (path : System.FilePath) (body : String := bigBody) : EditorDoc :=
  ({ doc := { path, existed := true }, buf := Buffer.ofString body } : EditorDoc).withLang

/-- The shell's step after a tick's events: the frame, then the catch-up it wants. -/
def frame (s : State) : State × Array AppJob := RunLexAhead.kick s.prepareFrame

/-- The catch-up job among `js`. -/
def seedOf (js : Array AppJob) : Option (System.FilePath × LexAhead.Seed) :=
  js.findSome? fun | .lexAhead p sd => some (p, sd) | _ => none

/-- The first line the tab's highlight cache calls exact whose start state differs from a scan of
its text from nothing. -/
def firstWrong (d : EditorDoc) : Option Nat := Id.run do
  let built := Ideil.Lang.Scan.Cache.build d.lang d.buf.lines
  for l in [0:min (d.hl.valid + 1) built.starts.size] do
    if d.hl.lex.starts[l]? != built.starts[l]? then return some l
  return none

/-- The lines in `[lo, hi)` with formulas in the tab's math cache, against a fresh scan's. -/
def mathDiffers (d : EditorDoc) (lo hi : Nat) : Bool :=
  let built := Ideil.Lang.Scan.Cache.build d.lang d.buf.lines
  let fresh := Ideil.Lang.MathScan.Cache.ensure {} d.math.kind d.hl.gen d.buf.lines
    (fun l => built.starts.getD l default) hi
  (List.range (hi - lo)).any fun k =>
    d.math.valid > lo + k && d.math.on (lo + k) != fresh.on (lo + k)

/-- Two tabs of one path: background answers go to the tab that asked. -/
def sameFileJobs (check : Check) : IO Unit := do
  let P : System.FilePath := "/w/big.lean"
  for math in [false, true] do
    let other := (fileDoc "/w/other.lean" "def x := 1")
    let s := { State.ofDoc other 100 30 with mathPreview := math }
    let (s, _) := frame s
    -- tab A: the file opened, an unclosed comment typed at its top, C-End
    let (s, _) := frame (s.openDoc (fileDoc P))
    let s := (s.edit (·.insertText "/-")).1
    let (s, _) := frame s
    let (s, jA) := frame (update s (.key .endKey { ctrl := true })).1
    -- closed without saving (Ctrl-W asks, Tab and Enter discard)
    let s := (LeanTests.Support.cmd s .closeTab).1
    let s := (update (update s (.key .tab {})).1 (.key .enter {})).1
    let (s, _) := frame s
    -- tab B: the file opened again, two characters typed (the same text version), C-End
    let (s, _) := frame (s.openDoc (fileDoc P))
    let s := (s.edit (·.insertText "xx")).1
    let (s, _) := frame s
    let (s, jB) := frame (update s (.key .endKey { ctrl := true })).1
    match seedOf jA, seedOf jB with
    | some (pA, seedA), some (pB, seedB) =>
      let sameGen := seedA.gen == seedB.gen && s.docs.size == 2
      -- A's task answers first
      let (s1, _) := frame (update s (.app (.lexAhead pA (LexAhead.run seedA)))).1
      let d1 := s1.cur
      check s!"view consistency jobs (math {math}): the closed tab's catch-up is not taken by the \
          tab opened again under its path at the same version"
        (sameGen && d1.hl.wants && d1.lexAhead? == s.cur.lexAhead? && firstWrong d1 == none &&
          !mathDiffers d1 2900 3000)
        s!"same version {sameGen}, wants {d1.hl.wants}, valid {d1.hl.valid}, waiting \
          {d1.lexAhead?}, first wrong line {firstWrong d1}"
      -- B's own answer
      let (s2, _) := frame (update s1 (.app (.lexAhead pB (LexAhead.run seedB)))).1
      let d2 := s2.cur
      check s!"view consistency jobs (math {math}): its own catch-up is taken, every line exact"
        (d2.hl.valid + 1 ≥ d2.buf.lines.size && !d2.hl.wants && d2.lexAhead?.isNone &&
          firstWrong d2 == none && !mathDiffers d2 2900 3000)
        s!"valid {d2.hl.valid} of {d2.buf.lines.size}, first wrong line {firstWrong d2}"
    | _, _ =>
      check s!"view consistency jobs (math {math}): both tabs ask for a catch-up" false
        s!"{jA.size} {jB.size}"
  -- the outline tasks of a file over `Outline.bigLines` lines: the same for both kinds of answer
  let bigText := "\n".intercalate ((List.range (Outline.bigLines + 2000)).map fun i =>
    s!"def v{i} : Nat := {i}")
  let a := State.ofDoc (fileDoc P bigText) 100 30
  let (a, ca) := RunChrome.synJob a a.cur.editGen
  -- B: the same path at the same version, after A was closed (the job counter goes on)
  let b := { State.ofDoc (fileDoc P bigText) 100 30 with jobSeq := a.jobSeq }
  let (b, cb) := RunChrome.synJob b b.cur.editGen
  let jobOf (cs : Array Cmd) : Option (System.FilePath × Nat × Nat) :=
    cs.findSome? fun | .io (.leanOutline p g j _) => some (p, g, j) | _ => none
  match jobOf ca, jobOf cb with
  | some (pa, ga, ja), some (pb, gb, jb) =>
    let rows := #[({ name := "closed", kind := "def", depth := 0, range := (⟨0, 0⟩, ⟨0, 1⟩),
                     selection := (⟨0, 0⟩, ⟨0, 1⟩) } : UISymbol)]
    let b1 := (update b (.app (.leanOutline pa ga ja rows))).1
    let b2 := (update b1 (.app (.leanOutline pb gb jb #[]))).1
    check "view consistency jobs: a big file's outline task answers only the tab that asked"
      (ga == gb && ja != jb && b1.cur.symbolsSynJob == b.cur.symbolsSynJob &&
        b1.cur.symbols.isEmpty && b2.cur.symbolsSynJob.isNone)
      s!"versions {ga} {gb}, jobs {ja} {jb}, after A's answer {b1.cur.symbols.size} rows"
    -- the engine outline's merge task, the same
    let (b3, m) := b.nextJob
    let b3 := b3.modifyDoc fun d => { d with outlineMerge? := some m }
    let b4 := (update b3 (.app (.outlineMerge P gb (m - 1) rows))).1
    let b5 := (update b4 (.app (.outlineMerge P gb m rows))).1
    check "view consistency jobs: a big file's outline merge answers only the tab that asked"
      (b4.cur.outlineMerge? == some m && b4.cur.symbols.isEmpty && b5.cur.outlineMerge?.isNone &&
        b5.cur.symbols.size == 1) s!"{b4.cur.outlineMerge?} {b5.cur.symbols.size}"
  | _, _ => check "view consistency jobs: both tabs ask for the outline in a task" false ""
  -- Save As of an untitled tab while its catch-up runs: the next one is asked for at once
  let u := State.ofDoc other0 100 30
  let (u, _) := RunDisk.newFile u
  let u := u.setBuf (Buffer.ofString bigBody)
  let u := (u.edit (·.insertText "/-")).1
  let (u, _) := frame u
  let (u, ju) := frame (update u (.key .endKey { ctrl := true })).1
  let u := { u with pickAccepted? := some "/tmp/never-written/saved.lean" }
  let (u, _) := RunDisk.saveUntitled u
  -- the shell names the tab once the write succeeded
  let u := RunDisk.adoptPath u "/tmp/never-written/saved.lean"
  match seedOf ju with
  | some (pu, sd) =>
    let (u, _) := update u (.app (.lexAhead pu (LexAhead.run sd)))
    let u := { u with nowMs := u.nowMs + 100 }
    let (u, again) := frame (update u (.key .endKey { ctrl := true })).1
    check "view consistency jobs: Save As while the catch-up runs; the next one starts at once"
      (u.doc.path.toString.endsWith "saved.lean" && (seedOf again).isSome)
      s!"{u.doc.path} waiting {u.cur.lexAhead?}, asked again {again.size}"
  | none => check "view consistency jobs: the untitled tab asks for a catch-up" false ""
where
  /-- A small tab to start from. -/
  other0 : EditorDoc := fileDoc "/w/other.lean" "def x := 1"

/-- One batch of the shell (`App.applyEvents`): a tick at `now`, the events, the step after them
(`State.afterEvents`), then the frame's settling. -/
def batch (s : State) (now : Nat) (es : List Event) : State :=
  let s := (update s (.tick now)).1
  let s := es.foldl (fun s e => (update s e).1) s
  PixelHitPath.settle s.afterEvents.1

/-- The editor tile's rectangle in points. -/
def edRect (s : State) : Option PxRect :=
  (layout s).px.bind fun p => (p.tiles.find? (·.name == "editor")).map p.tileRect

/-- The completion list open over a 300-line editor (the caret on line 5 after `w`), 60 items. -/
def complOpen (smooth : Bool) : State :=
  let txt := "\n".intercalate ((List.range 300).map fun i =>
    if i == 5 then "w" else s!"def v{i} : Nat := {i}")
  let s := PaneScroll.base.setBuf ((Buffer.ofString txt).setCursor ⟨5, 1⟩)
  let items : Array UICompletionItem := (Array.range 60).map fun i =>
    { label := s!"w{if i < 10 then "0" else ""}{i}", kind := "function" }
  let s := match CompletionState.make items ⟨5, 0⟩ s.buf with
    | some c => PixelHitPath.settle { s with completion? := some c }
    | none => s
  SmoothScrollTests.tick { s with smoothScroll := smooth } 1000

/-- The position of the tab of `path` (hundredths of a point), wherever it is. -/
def posOf (s : State) (path : String) : Nat :=
  match s.allDocs.find? (·.doc.path.toString == path) with
  | some d => d.scrollLine * s.rowHund + d.scrollSub
  | none => 0

/-- Smooth scrolling: presses meet what is drawn; a run or an ease ends with its surface or
document. -/
def easeOwnership (check : Check) : IO Unit := do
  -- the editor: a notch at 1000 ms, a frame drawn at `tDraw`, a press mapped with that frame and
  -- handled in the next batch (its tick at `tNext` first)
  let s0 := SmoothScrollTests.tick (SmoothScrollTests.scene true) 1000
  let (x, _) := SmoothScrollTests.edPt s0
  let some r := edRect s0 | check "view consistency ease: editor geometry" false ""; return
  let s1 := PaneScroll.wheel s0 x (r.y + 120)
  let mut bad : Array String := #[]
  let mut n := 0
  for (tDraw, tNext) in [(1008, 1017), (1008, 1025), (1017, 1033), (1050, 1067), (1110, 1127)] do
    let d := SmoothScrollTests.tick s1 tDraw
    for k in [0:54] do
      let yy := r.y + 40 + k
      let drawn := (d.scrollPos / 100 + (yy - r.y)) / (d.rowHund / 100)
      let got := (batch d tNext [.mouse (PaneScroll.at_ d .press x yy)]).buf.cursor.line
      n := n + 1
      if got != drawn && bad.size < 4 then bad := bad.push s!"{tDraw}/{tNext} y {yy}: {got} {drawn}"
  check s!"view consistency ease: a press during an editor ease lands on the line drawn ({n} \
      presses)" bad.isEmpty s!"{bad}"
  -- the completion list: the item drawn under the pointer is the one inserted
  let c0 := complOpen true
  let some sg := PxHover.suggestGeo? c0 | check "view consistency ease: list geometry" false ""
  let c1 := PaneScroll.wheel c0 (sg.box.x + 60) (sg.box.y + 10)
  let mut cbad : Array String := #[]
  for (tDraw, tNext) in [(1008, 1017), (1008, 1025), (1050, 1067)] do
    let d := SmoothScrollTests.tick c1 tDraw
    for k in [0:3 * sg.itemH] do
      let yy := sg.box.y + 1 + sg.itemH + k
      let m := PaneScroll.at_ d .press (sg.box.x + 60) yy
      let drawn := (update d (.mouse m)).1.buf.getLine 5
      let got := (batch d tNext [.mouse m]).buf.getLine 5
      if got != drawn && cbad.size < 4 then cbad := cbad.push s!"y {yy}: {got} vs {drawn}"
  check "view consistency ease: a press during a list's ease accepts the item drawn"
    cbad.isEmpty s!"{cbad}"
  -- a notch over the completion list, one frame, Escape: the editor under it does not move
  let e1 := SmoothScrollTests.tick (PaneScroll.wheel c0 (sg.box.x + 60) (sg.box.y + 40)) 1008
  let e2 := PixelHitPath.settle (update e1 (.key .esc {})).1
  let (e3, ps) := SmoothScrollTests.ticks e2 (SmoothScrollTests.frames 1010 16)
    SmoothScrollTests.edPos
  check "view consistency ease: a list closed during its ease scrolls nothing under it"
    (e1.completion?.isSome && e2.completion?.isNone && ps.all (· == SmoothScrollTests.edPos e2) &&
      !e3.smooth.active)
    s!"editor {SmoothScrollTests.edPos e2} pt, then {ps}"
  -- Page Down on tab a, a press on tab b 40 ms in: tab a is left at the ease's target
  let txt := "\n".intercalate ((List.range 300).map fun i => s!"def v{i} : Nat := {i}")
  let t0 := PixelHitPath.scene 1440 900 #["/w/a.lean", "/w/b.lean"] (text := txt)
  let t0 := SmoothScrollTests.tick { t0 with smoothScroll := true, active := 0 } 1000
  let off := posOf (update { t0 with smoothScroll := false } (.key .pageDown {})).1 "/w/a.lean"
  let k := PixelHitPath.runE t0 [.key .pageDown {}]
  let k := SmoothScrollTests.tick (SmoothScrollTests.tick k 1020) 1040
  let mid := posOf k "/w/a.lean"
  match (PxTargets.find? k "tab:b.lean").map (·.centre) with
  | none => check "view consistency ease: tab b's target" false ""
  | some (bx, by_) =>
    let k2 := batch k 1048 [.mouse (PaneScroll.at_ k .press bx by_),
      .mouse (PaneScroll.at_ k .release bx by_)]
    let (k3, _) := SmoothScrollTests.ticks k2 (SmoothScrollTests.frames 1050 16)
      SmoothScrollTests.edPos
    check "view consistency ease: a press on another tab during the editor's ease leaves the \
        first tab at the ease's target"
      (k2.doc.path.toString == "/w/b.lean" && 0 < mid && mid < off &&
        posOf k3 "/w/a.lean" == off && !k3.smooth.active)
      s!"mid-ease {mid}, after the switch {posOf k3 "/w/a.lean"}, target {off}"
  -- a middle-click closing a tab before the active one: the ease goes on on its document
  let m0 := PixelHitPath.scene 1440 900 #["/w/z.lean", "/w/a.lean"] (text := txt)
  let m0 := SmoothScrollTests.tick { m0 with smoothScroll := true, active := 1 } 1000
  let offM := posOf (update { m0 with smoothScroll := false } (.key .pageDown {})).1 "/w/a.lean"
  let m1 := SmoothScrollTests.tick (PixelHitPath.runE m0 [.key .pageDown {}]) 1030
  match (PxTargets.find? m1 "tab:z.lean").map (·.centre) with
  | none => check "view consistency ease: tab z's target" false ""
  | some (zx, zy) =>
    let mid := { PaneScroll.at_ m1 .press zx zy with button := .middle }
    let m2 := batch m1 1035 [.mouse mid, .mouse { mid with kind := .release }]
    let (m3, _) := SmoothScrollTests.ticks m2 (SmoothScrollTests.frames 1035 16)
      SmoothScrollTests.edPos
    check "view consistency ease: a tab closed before the eased one by a middle-click: the ease \
        goes on to its target"
      (m2.docs.size == 1 && m2.smooth.editor?.isSome && posOf m3 "/w/a.lean" == offM &&
        !m3.smooth.active)
      s!"{m2.docs.size} tabs, easing {m2.smooth.editor?.isSome}, {posOf m3 "/w/a.lean"} vs {offM}"

/-- A zoom out (18 to 15 point rows) while every surface is scrolled by part of a row. -/
def zoomOut (check : Check) : IO Unit := do
  let s0 := complOpen false
  let some g := s0.pxGeom | check "view consistency zoom: geometry" false ""; return
  -- the editor at line 10 and 17 points; the infoview, the build output and the list likewise
  let s1 := (s0.setScrollPos 10 1700).modifyDoc fun d =>
    { d with info := { d.info with scroll := 4, scrollSub := 1700, subAt := 4 } }
  let c1 : Option CompletionState :=
    s1.completion?.map fun c => { c with scroll := 2, scrollSub := 17 }
  let s1 := { s1 with build := { s1.build with scroll := some 3, scrollSub := 1700 },
                      completion? := c1 }
  -- the shell's new cell, then the resize it posts, then the frame
  let s2 := { s1 with pxGeom := some { g with cellH := 1500 } }
  let s3 := PixelHitPath.settle (update s2 (.resize s2.cols s2.rows)).1
  let rh := s3.rowHund
  let i := s3.cur.info
  let dy := ((layout s3).px.bind fun p => (p.tiles.find? (·.name == "editor")).map (·.dy)).getD 0
  check "view consistency zoom: after a zoom out every part of a row is below the new row height"
    (rh == 1500 && s3.scrollSub < rh && s3.scrollLine == 11 && dy == s3.scrollSub &&
      Infoview.InfoviewState.subShown i < rh && i.scroll == 5 &&
      s3.build.scrollSub < rh && s3.build.scroll == some 4 &&
      (s3.completion?.all fun c => c.scrollSub < 15 && c.scroll == 3))
    s!"editor ({s3.scrollLine}, {s3.scrollSub}) dy {dy}, infoview ({i.scroll}, {i.scrollSub}), \
      build ({s3.build.scroll}, {s3.build.scrollSub}), list \
      {s3.completion?.map fun c => (c.scroll, c.scrollSub)}"

/-- The part-row offsets of every surface scrolled by rows of the cell's height, with the row
height each is below in its normal form: each tab's editor, the infoview, the build output, the
completion list (in points) and the scratch output. -/
def partRows (s : State) : Array (String × Nat × Nat) :=
  let rh := s.rowHund
  (s.allDocs.map fun d => (s!"editor {d.doc.path}", d.scrollSub, rh)) ++
  #[("infoview", Infoview.InfoviewState.subShown s.cur.info, rh),
    ("build output", s.build.scrollSub, rh),
    ("completion list", (s.completion?.map (·.scrollSub)).getD 0, max 1 (rh / 100)),
    ("scratch output", s.scratch.scrollSub, rh)]

/-- Whether every surface of `partRows` is in its normal form. -/
def allNormal (s : State) : Bool := (partRows s).all fun (_, sub, h) => sub < h

/-- `s` with every surface of `partRows` scrolled `sub` hundredths of a point into its row (the
completion list `sub / 100` points): the editor at line 10, the infoview at row 4, the build output
at row 3, the list at row 2, the scratch output 2 rows up. -/
def scrolledBy (s : State) (sub : Nat) : State :=
  let s := s.mapAllDocs fun d =>
    { d with scrollLine := 10, scrollSub := sub,
             info := { d.info with scroll := 4, scrollSub := sub, subAt := 4 } }
  { s with build := { s.build with scroll := some 3, scrollSub := sub },
           completion? := s.completion?.map fun c => { c with scroll := 2, scrollSub := sub / 100 },
           scratch := { s.scratch with scroll := 2, scrollSub := sub } }

/-- A zoom out (the cell from 18 to 15 points) and a zoom in (from 18 to 20 points) through the
reducer's resize, the shell's geometry update and the frame alone: every part-row surface ends in
its normal form; the zoom out moves the editor's first line on by the whole rows of its offset and
draws it at the offset's rest, the zoom in keeps both. -/
def zoomBothWays (check : Check) : IO Unit := do
  let s0 := complOpen false
  let some g := s0.pxGeom | check "view consistency zoom both ways: geometry" false ""; return
  let s1 := scrolledBy { s0 with pxGeom := some { g with cellH := 1800 } } 1700
  -- the stub's cell is 1.25 em high: 12 points give 15, 16 points 20
  for (label, px, cellH, line, sub) in
      [("out", 12, 1500, 11, 200), ("in", 16, 2000, 10, 1700)] do
    let s2 := { s1 with pxGeom := some { g with cellH } }
    -- the reducer's resize, before any frame
    let r := (update s2 (.resize s2.cols s2.rows)).1
    check s!"view consistency zoom {label}: the reducer's resize leaves every part row normal"
      (allNormal r && r.scrollLine == line && r.scrollSub == sub) s!"{partRows r}"
    -- the frame alone (a new cell without a new grid)
    let f := s2.prepareFrame
    let dy := ((layout f).px.bind fun p =>
      (p.tiles.find? (·.name == "editor")).map (·.dy)).getD 0
    check s!"view consistency zoom {label}: the frame alone draws every part row normal"
      (allNormal f && f.scrollLine == line && dy == f.scrollSub) s!"{partRows f} dy {dy}"
    -- the shell's geometry update from the stub's font, before the step's events
    let rec_ ← Stub.new s1.cols s1.rows
    rec_.fontRef.set px
    let b := { Stub.backend rec_ with pixelChrome := true, windowPt := pure (g.winW, g.winH) }
    let sh ← pxSync b { st := s1 }
    check
      s!"view consistency zoom {label}: the shell's geometry update leaves every part row normal"
      (sh.st.rowHund == cellH && allNormal sh.st && sh.st.scrollLine == line &&
        sh.st.scrollSub == sub)
      s!"row {sh.st.rowHund} {partRows sh.st}"

/-- `n` lines of code, then `last`. -/
def codeText (n : Nat) (last : String) : String :=
  "\n".intercalate (((List.range n).map fun i => s!"def v{i} : Nat := {i}") ++ [last])

/-- A background tab reloaded from the disk: compared once. -/
def reloadedBackground (check : Check) : IO Unit := do
  for n in [2000, 200000] do
    let s := PixelHitPath.scene 1440 900 #["/w/a.lean", "/w/b.lean"] (text := codeText n "-- end")
    -- b shown once (its caches made), then a shown again
    let s := PixelHitPath.settle { (PixelHitPath.settle { s with active := 1 }) with active := 0 }
    -- b reloaded: the same number of lines as new strings, the last changed to hold U+200B
    let buf := Buffer.ofString (codeText n "-- \u200B changed")
    let s1 := { s with docs := s.docs.modify 1 fun d => RunDisk.reloadDoc d d.doc buf }
    let t0 ← IO.monoNanosNow
    let s2 ← IO.lazyPure fun _ => s1.refreshInvisible
    let t1 ← IO.monoNanosNow
    let s3 ← IO.lazyPure fun _ => s2.refreshInvisible
    let t2 ← IO.monoNanosNow
    -- what each tick compared before: the highlight cache's lines with the reloaded ones
    let same ← IO.lazyPure fun _ => sameLines s3.docs[1]!.hl.snap s3.docs[1]!.buf.lines
    let t3 ← IO.monoNanosNow
    let b := s3.docs[1]!
    IO.println s!"reloaded background tab of {n + 1} lines: first frame {(t1 - t0) / 1000} µs, \
      next {(t2 - t1) / 1000} µs (the whole-text comparison each tick made before: \
      {(t3 - t2) / 1000} µs)"
    check s!"view consistency reload ({n + 1} lines): after one frame the scan holds the reloaded \
        lines and finds the new character"
      (!same && samePtr b.invisible.snap b.buf.lines &&
        (b.invisible.found.map (·.line)) == some n)
      s!"{repr b.invisible.found}"

/-- One step of the GUI shell's loop (`IdeilGui.step`) on the stub back end from `s`, with the
pointer events `ms` (window points). -/
def shellStep (s : State) (ms : Array Mouse) : IO (Option State) := do
  let r ← Stub.new s.cols s.rows
  r.mouseRef.set ms
  return (← step (Stub.backend r) {} { st := s }).map (·.st)

/-- A left press and its release at (`x`, `y`) as the backend hands them over. -/
def click (x y : Nat) : Array Mouse :=
  #[{ kind := .press, button := .left, col := 0, row := 0, pt := some (x, y) },
    { kind := .release, button := .left, col := 0, row := 0, pt := some (x, y) }]

/-- The point pass's steps through the shell's loop: their effects are kept. -/
def pointPass (check : Check) : IO Unit := do
  -- the Search list's first file row: a press on its twistie collapses it
  let t0 := PaneScroll.panelScene .search
  let some p := (layout t0).px | check "view consistency point pass: geometry" false ""; return
  let b := PxPanel.bodyRect p
  let some t1 ← shellStep t0 (click (b.x + 10) (b.y + VsM.rowH / 2))
    | check "view consistency point pass: a step" false ""
  check "view consistency point pass: a twistie pressed through the shell's step collapses its file"
    (t1.listCollapsed.size == 1 && t0.listCollapsed.isEmpty) s!"{t1.listCollapsed}"
  -- the tab strip's thumb (30 tabs overflow the strip): pressed and dragged right
  let many := (Array.range 30).map fun i => s!"/w/file{i}.lean"
  let d0 := PixelHitPath.scene 1440 900 many
  match (PxTabs.strips d0).findSome? fun st => (PxTabs.scrollThumb st).map (st, ·) with
  | none => check "view consistency point pass: the strip overflows" false ""
  | some (st, tx, w) =>
    let band := PxTabs.thumbBand st tx w
    let (x, y) := band.centre
    let at_ (kind : MouseKind) (x : Nat) : Mouse :=
      { kind, button := .left, col := 0, row := 0, pt := some (x, y) }
    let ms := #[at_ .press x, at_ .drag (x + 200), at_ .release (x + 200)]
    let some d1 ← shellStep d0 ms | check "view consistency point pass: a step" false ""
    check "view consistency point pass: the tab strip's thumb dragged through the shell's step \
        moves the strip"
      ((d1.tabScrollPx?.map (·.1)).any (· > 0) && d1.tabThumbDrag?.isNone)
      s!"{d1.tabScrollPx?} {d0.tabScrollPx?}"
  -- a toast's close button
  let m0 := PixelHitPath.settle { PaneScroll.base with message := "Saved a.lean" }
  match (PxDialog.toasts m0).find? (·.stack?.isNone) with
  | none => check "view consistency point pass: the toast is shown" false ""
  | some t =>
    let (x, y) := (PxDialog.closeBox t.box).centre
    let some m1 ← shellStep m0 (click x y) | check "view consistency point pass: a step" false ""
    check "view consistency point pass: a toast closed through the shell's step is gone"
      (m1.message.isEmpty && (PxDialog.toasts m1).isEmpty) s!"{m1.message}"

/-- Every check of this module. -/
def run (check : Check) : IO Unit := do
  panelShrink check
  sameFileJobs check
  easeOwnership check
  zoomOut check
  zoomBothWays check
  reloadedBackground check
  pointPass check

end ViewConsistency
