/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Loop
import Ideil.UI.EngineBridge
import LeanTests.PixelChromeBase
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events

/-!
# Keystrokes in a very large file

The Lean side of a keystroke in a file of 500,001 lines (the parity runner's large file,
`scripts/parity.sh`), at its end, its start and its middle, on the pixel GUI state with the VS Code
chrome and the math preview on: the reducer, `prepareFrame`, the composed screen and the named
targets, phase by phase. Every bound compares the large file with the same work on a file of
5,001 lines measured in the same run (interleaved), by a generous factor, so that a loaded machine
slows both alike; a check over its bound is measured up to twice more before it fails.

1. The keystroke frame: its median at most 4 × the small file's; at most two more slow frames
   (over 10 × the small file's median) than the small file had (the syntactic outline of the
   whole file, every 250 ms, made a frame in five ten times slower; a stall of a loaded machine
   hits both files alike); the screen and the targets at most 4 × the small file's (the scrollbar
   added up the math block rows of every line, four times a frame); `prepareFrame` under the
   small file's whole frame (the per-line caches compared and copied every line).
2. The shell after an edit: without a crash handler (the GUI) the buffer is not serialized for one;
   the recovery copy of a large tab and the terminal's crash-handler text come from tasks, with
   the right text, and a removal waits for a write in flight.
3. The open: `Document.load` at most 4 × reading the file, the engine guard at most 4 × reading it;
   the guard of an opened tab, on its own lines, under a tenth of reading it (no second read);
   telling the engine bridge of an edit keeps the next edit from copying the tab's lines.
4. A large file's syntactic outline is computed in its task, not while the task is made.

`IDEIL_LARGE_FILE_BENCH=1 ideil-gui-test` prints the phase table only (`bench`).
-/

namespace LargeFileKeys

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check Span Stamp Note say)

/-- The parity runner's file: `n` comment lines and a theorem. -/
def bigLines (n : Nat) : Array String :=
  (Array.range n).map (fun i => s!"-- line {i + 1}") ++ #["theorem t : 1 + 1 = 2 := rfl", ""]

/-- The pixel GUI state (1440 × 900 pt, chrome and math preview on) on one Lean tab of `n` lines
(`lines`, by default `bigLines n`), drawn once. -/
def bigState (n : Nat) (lines : Array String := bigLines n) : State :=
  let s := PixelChromeBase.guiPx 1440 900 (m := { icons := true })
  let d : EditorDoc :=
    ({ buf := Buffer.ofLines lines, doc := { path := "/w/big.lean" } } : EditorDoc).withLang
  let s := { s with docs := #[d], active := 0, mathPreview := State.mathPreviewDefault }
  let s := s.withChrome (some "on")
  let (cols, rows) := PxFrame.gridFor s s.pxGeom.get!
  ({ s with cols, rows }.ensureVisible).prepareFrame

/-- Nanoseconds spent in each phase of one keystroke frame. -/
structure Phases where
  /-- The reducer (the tick and the key). -/
  update : Span := .zero
  /-- `State.prepareFrame`. -/
  prepare : Span := .zero
  /-- The hit map and the composed screen. -/
  screen : Span := .zero
  /-- The named targets. -/
  targets : Span := .zero
deriving Inhabited

/-- The sum of the phases. -/
def Phases.total (p : Phases) : Span := p.update + p.prepare + p.screen + p.targets

/-- One frame of the GUI loop on `s` at clock `now` for key `k` (its commands are not run: a task
the reducer asks for runs elsewhere): the new state and the phases' times. -/
def keyEventFrame (s : State) (now : Nat) (k : Key) : IO (State × Phases) := do
  let t0 ← Stamp.now
  let s ← IO.lazyPure fun _ => (update (update s (.tick now)).1 (.key k {})).1
  let t1 ← Stamp.now
  let s ← IO.lazyPure fun _ => s.prepareFrame
  let t2 ← Stamp.now
  let h := VM.Hit.Map.of s
  let scr ← IO.lazyPure fun _ => screenOf s h.l
  let k := scr.cells.size
  let t3 ← Stamp.now
  let n := h.lines.size + k % 1
  let t4 ← Stamp.now
  let ph : Phases :=
    { update := t0.span t1, prepare := t1.span t2, screen := t2.span t3, targets := t3.span t4 }
  return ({ s with nowMs := now + n % 1 }, ph)

/-- One keystroke frame of character `c` (`keyEventFrame`). -/
def keyFrame (s : State) (now : Nat) (c : Char := 'x') : IO (State × Phases) :=
  keyEventFrame s now (.char c)

/-- The median of `xs`. -/
def median (xs : Array Span) : Span := Span.median xs

/-- The largest of `xs`. -/
def maxOf (xs : Array Span) : Span := Span.largest xs

/-- The 90th percentile of `xs` (a frame in five slower shows; one stall of a loaded machine does
not). -/
def p90 (xs : Array Span) : Span := Span.percentile xs 9 10

/-- `s` with the caret at `p`, scrolled to it and drawn once (the lines down to it lexed). -/
def at' (s : State) (p : Pos) : State := (s.setBuf (s.buf.setCursor p)).ensureVisible.prepareFrame

/-- `k` keystrokes on `s` (placed with `at'`), 60 ms apart on the state's clock: each frame's
phases. -/
def keysOn (s : State) (k : Nat) : IO (Array Phases) := do
  let mut s := s
  let mut out := #[]
  let mut now := s.nowMs + 1000
  for _ in [0:k] do
    let (s', ph) ← keyFrame s now
    s := s'
    out := out.push ph
    now := now + 60
  return out

/-- `k` keystrokes at `p`. -/
def keys (s : State) (p : Pos) (k : Nat) : IO (Array Phases) := keysOn (at' s p) k

/-- A line of phase medians and the worst total (µs). -/
def report (label : String) (ps : Array Phases) : Note :=
  let m (f : Phases → Span) := (median (ps.map f)).usText
  note!"{label}: total median {m Phases.total} µs, p90 {(p90 (ps.map Phases.total)).usText} µs, \
    max {(maxOf (ps.map Phases.total)).usText} µs \
    (update {m (·.update)}, prepare {m (·.prepare)}, screen {m (·.screen)}, \
    targets {m (·.targets)})"

/-- The positions of the checks: the line before the last, the first, the middle. -/
def places (s : State) : List (String × Pos) :=
  let last := s.buf.lines.size - 1
  [("end", ⟨last - 1, 0⟩), ("start", ⟨0, 0⟩), ("middle", ⟨last / 2, 3⟩)]

/-- Prints the phase table for the parity file and a small one. -/
def bench : IO Unit := do
  for n in [5000, 500000] do
    let s := bigState n
    for (w, p) in places s do
      say (report s!"{n} lines, {w}" (← keys s p 20))

/-- The keystrokes of the large file `big` against those of the small file `small`, interleaved
(the small file, the large file, the small file again), at the place `w`: four bounds (the median
frame at most 4 × the small file's; at most two more slow frames, over 10 × the small file's
median, than the small file had; the screen and the targets at most 4 × the small file's;
`prepareFrame` under the small file's median frame) and the phase tables. -/
def measureFrames (w : String) (small big : State) : IO LeanTests.Support.Measured := do
  let a ← keysOn small 12
  let b ← keysOn big 20
  let c ← keysOn small 12
  let sm := a ++ c
  let medS := median (sm.map Phases.total)
  let scrS := median (sm.map fun p => p.screen + p.targets)
  -- slow frames: the outline scanned in the frame made one in five (four of twenty) slow; a stall
  -- of a loaded machine hits both files alike
  return { bounds := #[
             (s!"large file: a keystroke frame in 500,001 lines at the {w} at most 4 × one in \
               5,001 lines", median (b.map Phases.total), 4 * medS),
             (s!"large file: the screen and targets (the scrollbar's block rows) at the {w} at \
               most 4 × the small file's", median (b.map fun p => p.screen + p.targets), 4 * scrS),
             (s!"large file: prepareFrame (the per-line caches) at the {w} under a whole \
               5,001-line frame", median (b.map (·.prepare)), medS)]
           outliers := #[
             (s!"large file: no run of slow keystroke frames in 500,001 lines at the {w} (over \
               10 × a 5,001-line frame: the outline is not scanned in the frame)",
               b.map Phases.total, sm.map Phases.total, 10, 2)]
           detail := note!"{report "500,001 lines" b}; {report "5,001 lines" sm}" }

/-- 1. The keystroke frames of the large file against the small file's, at each place (a place
whose numbers miss a bound is measured up to twice more). -/
def frameChecks (check : Check) (small big : State) : IO Unit := do
  for ((w, pb), (_, ps)) in (places big).zip (places small) do
    -- placed once (the lines down to the caret lexed), so a try costs only its keys
    let (sp, bp) := (at' small ps, at' big pb)
    let r ← LeanTests.Support.measureTries 3 (measureFrames w sp bp)
    say note!"large file keystrokes, {w}: {r.detail}"
    r.report check

/-- A shell on `st` after an edit (`changed`), dirty, with its recovery copy due at once. -/
def editedShell (st : State) : Shell :=
  { st := st.modifyDoc (fun d => { d with doc := { d.doc with dirty := true } }), changed := true }

/-- The median time of `act` over `n` runs. -/
def medianTime (n : Nat) (act : IO Unit) : IO Span := do
  let mut ts := #[]
  for _ in [0:n] do
    ts := ts.push (← LeanTests.Support.timeOf act).2
  return median ts

/-- 2. The shell's recovery work after an edit of a large tab. -/
def recoveryChecks (check : Check) (small0 big0 : State) : IO Unit :=
    LeanTests.Support.withRtTempDir fun tmp => do
  let mk (n : Nat) (s : State) : IO State := do
    let p := tmp / s!"big{n}.lean"
    IO.FS.writeFile p ""
    return s.modifyDoc fun d => { d with doc := { d.doc with path := p } }
  let small ← mk 5000 small0
  let big ← mk 500000 big0
  -- the GUI's platform has no crash handler: nothing is serialized for one
  let m ← LeanTests.Support.measureTwice do
    let tS ← medianTime 5 (discard <| afterTick {} {} (editedShell small))
    let tB ← medianTime 5 (discard <| afterTick {} {} (editedShell big))
    return { bounds := #[("large file: after an edit the GUI shell does not serialize the buffer \
               for a crash handler", tB, 4 * tS + .ofMs 2)]
             detail := note!"after an edit: 500,001 lines {tB.usText} µs, 5,001 lines \
               {tS.usText} µs" }
  m.report check
  -- the recovery copy of a large tab is written by a task, with the tab's text
  let m ← LeanTests.Support.measureTwice do
    let tS ← medianTime 3
      (discard <| syncRecovery { editedShell small with recoverDue := some 0 } 1)
    waitRecoveryWrites
    -- (the second time: in the GUI the text is already shareable between threads, as the
    -- first task leaves it)
    discard <| syncRecovery { editedShell big with recoverDue := some 0 } 1
    waitRecoveryWrites
    let (_, tB) ← LeanTests.Support.timeOf
      (discard <| syncRecovery { editedShell big with recoverDue := some 0 } 1)
    waitRecoveryWrites
    return { bounds := #[("large file: its recovery copy is written by a task", tB,
               4 * tS + .ofMs 2)]
             detail := note!"the copy due: 500,001 lines {tB.usText} µs, 5,001 lines \
               {tS.usText} µs" }
  m.report check
  let some rp ← Ideil.Project.Recovery.path? big.doc.path | check "recovery path" false ""; return
  let text := ((Backup.decode (← Ideil.Rt.IO.readBytes rp)).toOption.map (·.text)).getD ""
  check "large file: its recovery copy holds the tab's text"
    (text == docDiskText big.cur) s!"copy {text.utf8ByteSize} bytes"
  -- a removal waits for a write in flight
  discard <| syncRecovery { editedShell big with recoverDue := some 0 } 1
  dropRecoveryOf big.doc.path (docDiskText big.cur)
  let left ← Ideil.Rt.IO.fileExists rp
  check "large file: a removal of the copy waits for its write" (!left) ""
  -- the terminal: a large tab's crash-handler text from a task, a small one's at once
  let handed ← IO.mkRef (#[] : Array (String × Nat))
  let tui : Platform :=
    { keepsCrashText := true, setRecovery := fun p t =>
        -- the copy's text (the handler gets the whole copy, its header first)
        handed.modify (·.push (p, ((Backup.ofText t).toOption.map (·.text.utf8ByteSize)).getD 0)) }
  let sh ← afterTick {} tui (editedShell big)
  let at0 ← handed.get
  let waited ← match sh.crashText with
    | some (t, _) => do discard <| IO.wait t; pure true
    | none => pure false
  let sh ← afterTick {} tui { sh with changed := false }
  let at1 ← handed.get
  let sh2 ← afterTick {} tui (editedShell small)
  let at2 ← handed.get
  check "large file: the terminal's crash-handler text of a large tab comes from a task"
    (at0.isEmpty && waited && at1.size == 1 &&
      at1[0]!.2 == (diskText big).utf8ByteSize && sh.crashText.isNone &&
      at2.size == 2 && at2[1]!.2 == (diskText small).utf8ByteSize && sh2.crashText.isNone)
    s!"{at0} {waited} {at1} {at2}"

/-- 3. Opening the large file: the load and the engine guard against reading the file. -/
def openChecks (check : Check) : IO Unit := LeanTests.Support.withRtTempDir fun tmp => do
  let p := tmp / "big500k.lean"
  IO.FS.writeFile p ("\n".intercalate (bigLines 500000).toList)
  let m ← LeanTests.Support.measureTwice do
    let tR ← medianTime 3 (discard <| Ideil.Rt.IO.readFile p)
    let tL ← medianTime 3 (discard <| Document.load p)
    let tG ← medianTime 3 (discard <| EngineBridge.guardEngine "embedded" p)
    return { bounds := #[
               ("large file: Document.load costs at most 4 × reading the file", tL, 4 * tR),
               ("large file: the engine guard costs at most 4 × reading the file", tG, 4 * tR)]
             detail := note!"read {tR.usText} µs, load {tL.usText} µs,\
               engine guard {tG.usText} µs" }
  say note!"large file open: {m.detail}"
  m.report check
  let (_, b) ← Document.load p
  check "large file: Document.load gives its 500,001 lines" (b.lines.size == 500001) ""
  -- a tab's open guards its own lines: no second read of the file
  let m ← LeanTests.Support.measureTwice do
    let tR ← medianTime 3 (discard <| Ideil.Rt.IO.readFile p)
    let tG ← medianTime 3 (discard <| EngineBridge.guardEngine "embedded" p (lines? := b.lines))
    return { bounds := #[("large file: the engine guard of an opened tab costs under a tenth of \
               reading the file", 10 * tG, tR)]
             detail := note!"read {tR.usText} µs, guard of the tab's lines {tG.usText} µs" }
  let (name, msg) ← EngineBridge.guardEngine "embedded" p (lines? := b.lines)
  let (name0, msg0) ← EngineBridge.guardEngine "embedded" p
  say note!"large file guard: {m.detail}"
  m.report check
  check "large file: the engine guard of an opened tab gives the verdict of the guard that reads \
    the file" (name == name0 && msg == msg0) s!"{msg} / {msg0}"
  -- an edit is only marked for the engine, so the tab's lines are not shared with the bridge
  let br ← EngineBridge.new {} p
  let st := (bigState 500000).modifyDoc fun d => { d with doc := { d.doc with path := p } }
  let m ← LeanTests.Support.measureTwice do
    let edits (s0 : State) (withBridge : Bool) : IO Span := do
      let mut s := s0
      let t0 ← Stamp.now
      for _ in [0:20] do
        -- (in place, as the reducer edits: the tab's buffer taken out of the state)
        s := s.modifyDoc fun d => { d with buf := d.buf.insertChar 'x' }
        if withBridge then EngineBridge.onDocChanged br s
      let s' ← IO.lazyPure fun _ => s
      return (← t0.elapsed) + Span.ofNs (s'.buf.lines.size % 1)
    let tA ← edits st false
    let tB ← edits st true
    return { bounds := #[("large file: telling the engine bridge of an edit does not make the \
               next edit copy the tab's lines", tB, 2 * tA + .ofMs 2)]
             detail := note!"20 edits {tA.usText} µs alone, {tB.usText} µs with the bridge told of \
               each" }
  say note!"large file edits and the bridge: {m.detail}"
  m.report check
  check "large file: the engine bridge marks the edit as waiting to be sent"
    (← br.loc.get).pending ""

/-- 4. The outline task: `runJob` hands the scan to the task. -/
def outlineChecks (check : Check) : IO Unit := do
  let lines := bigLines 500000
  let m ← LeanTests.Support.measureTwice do
    let t0 ← Stamp.now
    let syms ← IO.lazyPure fun _ => Outline.symbols .lean lines
    let t1 ← Stamp.now
    let sh ← runJob {} { st := State.ofDoc {} } (.leanOutline "/w/big.lean" 3 1 lines)
    let t2 ← Stamp.now
    let got ← match sh.jobs.back? with
      | some t => pure (match t.get with
          | .ok (.app (.leanOutline _ 3 1 ss)) => ss.size == syms.size
          | _ => false)
      | none => pure false
    return { bounds := #[("large file: the outline task scans in the task, not while it is made",
               4 * t1.span t2, t0.span t1)]
             states := #[("large file: the outline task gives the scan's symbols", got)]
             detail := note!"scan {(t0.span t1).usText} µs, runJob {(t1.span t2).usText} µs, \
               {syms.size} symbols" }
  m.report check

/-- Runs the checks of this module, reporting each through `check`. Each bounds a measured time
against the small file's, so the module is one timing unit (the timing stage of `scripts/qa.sh`
runs it). -/
def timing (check : Check) : IO Unit := do
  let t0 ← Stamp.now
  let (small, big) := (bigState 5000, bigState 500000)
  frameChecks check small big
  recoveryChecks check small big
  openChecks check
  outlineChecks check
  LeanTests.Support.say note!"large file checks: {(← t0.elapsed).msText} ms"

end LargeFileKeys
