/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Events
import Ideil.UI.App
import Ideil.UI.Panel

/-!
# Opening files that are not ordinary files

A path the user opens (an argument, the session, a recent file, Quick Open, a link) may name
anything. These checks put a FIFO, a character device, a symbolic link loop, a directory named
`x.png` and a 1 GiB sparse file in front of the readers the editor uses (`Ideil.Rt.IO.readUser`,
`readBytes`, `Document.load`, the image probe) and through the shell's own open path (`Cmd.openFile`
of an image, the probe task `syncImageProbes`, the answer `AppMsg.imageProbed`): each answers at
once with its reason, the image tab that waited closes and says why, a readable image's tab fills
in, and a late or stale probe answer is dropped. A reader that blocked would hang its check: each
risky call runs in a task that must end within 10 s (a hang detector with a wide margin, not a
measurement of speed).
-/

namespace LeanTests.UserFileOpen

open Ideil.Core Ideil.UI
open LeanTests.Support (Check withRtTempDir)

/-- `act`'s result when its task ends within 10 s, else `none` (it blocked). -/
def within {α : Type} (act : IO α) : IO (Option α) := do
  let t ← IO.asTask (prio := .dedicated) act
  for _ in [0:1000] do
    if ← IO.hasFinished t then
      return match t.get with
        | .ok a => some a
        | .error _ => none
    IO.sleep 10
  return none

/-- The refusal `readUser` gives for `p`, as text (`ok`, `absent`, or the refusal's words). -/
def verdict (p : System.FilePath) : IO String := do
  match ← Ideil.Rt.IO.readUser p with
  | .ok b _ => return s!"ok {b.size}"
  | .absent => return "absent"
  | .refused r => return r.text

/-- Make a FIFO at `p` (`/usr/bin/mkfifo`). -/
def mkfifo (p : System.FilePath) : IO Unit := do
  discard <| Ideil.Rt.IO.runUngated { cmd := "/usr/bin/mkfifo", args := #[p.toString] }

/-- A sparse file of `n` bytes at `p`: one byte written at offset `n - 1`. -/
def sparse (p : System.FilePath) (n : Nat) : IO Unit := do
  Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openWrite p) fun f => do
    discard <| f.seek (n - 1)
    f.writeAll ⟨#[0]⟩

/-- Run `sh`'s loop the way a tick does until no image tab waits for its probe (10 s at most):
the per-tick work (`afterTick`, which starts the probes), then the jobs' answers. -/
def settle (sh : Shell) : IO Shell := do
  let mut sh := sh
  for _ in [0:2000] do
    sh ← afterTick {} {} sh
    let (sh', es) ← drainJobs sh
    sh ← applyEvents {} {} sh' es
    if (checkingImages sh.st).isEmpty && sh.jobs.isEmpty then break
    IO.sleep 5
  return sh

/-- The checks. -/
def run (check : Check) : IO Unit := withRtTempDir fun dir => do
  let fifo := dir / "x.png"
  let fifoText := dir / "pipe.lean"
  mkfifo fifo
  mkfifo fifoText
  let loopA := dir / "loop-a.png"
  let loopB := dir / "loop-b.png"
  discard <| Ideil.Rt.IO.runUngated
    { cmd := "/bin/ln", args := #["-s", loopB.toString, loopA.toString] }
  discard <| Ideil.Rt.IO.runUngated
    { cmd := "/bin/ln", args := #["-s", loopA.toString, loopB.toString] }
  let dirPng := dir / "folder.png"
  Ideil.Rt.IO.mkdir dirPng
  let huge := dir / "huge.png"
  sparse huge (1024 * 1024 * 1024)
  let hugeText := dir / "huge.txt"
  sparse hugeText (1024 * 1024 * 1024)
  -- 1. the reader itself
  for (what, p, want) in [("a FIFO", fifo, "is not a regular file"),
      ("a character device", ("/dev/zero" : System.FilePath), "is not a regular file"),
      ("a symbolic link loop", loopA, "symbolic link that leads nowhere"),
      ("a directory named x.png", dirPng, "is a directory"),
      ("a 1 GiB sparse file", huge, "is too large to open")] do
    let v ← within (verdict p)
    check s!"open: readUser refuses {what} at once" (v.any fun t => (t.splitOn want).length > 1)
      s!"{v}"
  let v ← within (do
    try discard <| Ideil.Rt.IO.readBytes fifo; pure "read" catch e => pure (toString e))
  check "open: readBytes fails on a FIFO at once" (v.any (·.endsWith "or a socket)")) s!"{v}"
  check "open: two sizes that differ never read alike: whole MiB only when exact, else bytes"
    (Ideil.Rt.IO.sizeText (32 * 1048576) == "32 MiB" &&
      Ideil.Rt.IO.sizeText (32 * 1048576 + 1) == "33554433 bytes" &&
      Ideil.Rt.IO.sizeText (512 * 1024) == "512 KiB" &&
      Ideil.Rt.IO.overLimitText (33 * 1048576) (32 * 1048576) ==
        "33 MiB; the limit is 32 MiB" &&
      Ideil.Rt.IO.overLimitText (32 * 1048576 + 1) (32 * 1048576) ==
        "33554433 bytes; the limit is 33554432 bytes" &&
      Ideil.Rt.IO.sizeText 10 == "10 bytes") ""
  -- 2. a text tab's load
  let d ← within (do return (← Document.load fifoText).1.loadError)
  check "open: a FIFO named like a source file loads with the reason, at once"
    (d == some (some "is not a regular file (a pipe, a device or a socket)")) s!"{d}"
  let d ← within (do return (← Document.load hugeText).1.loadError)
  check "open: a 1 GiB file loads with the reason, at once"
    (d.any (·.any (·.startsWith "is too large to open (1024 MiB"))) s!"{d}"
  let d ← within (do return (← Document.load dirPng).1.loadError)
  check "open: a directory loads as one" (d == some (some "is a directory")) s!"{d}"
  let d ← within (do return (← Document.load loopA).1.loadError)
  check "open: a symbolic link loop loads with the reason"
    (d.any (·.any (·.startsWith "is a symbolic link"))) s!"{d}"
  -- 3. the image probe
  for (what, p, want) in [("a FIFO", fifo, "x.png is not a regular file"),
      ("a directory", dirPng, "folder.png is a directory"),
      ("a link loop", loopA, "loop-a.png is a symbolic link"),
      ("a 1 GiB file", huge, "huge.png is too large to open")] do
    let r ← within (probeImage p)
    let why := match r with
      | some (.error w) => w
      | some (.ok _) => "opened"
      | none => "blocked"
    check s!"open: the image probe refuses {what} with its reason" (why.startsWith want) why
  -- 4. through the shell: an image tab that waits, then closes and says why
  let s0 : State := { docs := #[{ buf := Buffer.ofString "x", doc := { path := dir / "a.txt" } }],
                      cols := 100, rows := 30 }
  let sh ← runCmds {} {} { st := s0 } #[.openFile fifo]
  let waiting := checkingImages sh.st
  check "open: an image opens as a tab that waits for its probe (nothing read yet)"
    (waiting.size == 1 && sh.st.docs.size == 2) s!"{waiting.map (·.2)}"
  let sh? ← within (settle sh)
  let ok := sh?.any fun sh => sh.st.docs.size == 1 &&
    sh.st.message == "Not opened: x.png is not a regular file (a pipe, a device or a socket)"
  check "open: the FIFO's tab closes and the message line says why"
    ok s!"{sh?.map (·.st.message)}"
  let sh ← runCmds {} {} { st := s0 } #[.openFile "tests/fixtures/img/a.png"]
  let sh? ← within (settle sh)
  let filled := sh?.any fun sh => sh.st.docs.size == 2 && match sh.st.cur.kind with
    | .image i => i.checking.isNone && i.w > 0 && i.format == "PNG"
    | _ => false
  check "open: a readable image's tab fills in from its probe" filled
    s!"{sh?.map (·.st.message)}"
  -- 5. stale answers: another probe's, and one for a closed tab, are dropped
  let s1 := (s0.openImageChecking (dir / "b.png") 7).1
  let (s2, _) := s1.imageProbedMsg 6 (dir / "b.png") none "b.png is not a readable image"
  check "open: an older probe's answer is dropped"
    ((checkIndices s2) == #[7] && s2.docs.size == 2) s!"{checkIndices s2}"
  let (s3, _) := s1.closeTabNow 1
  let (s4, _) := s3.imageProbedMsg 7 (dir / "b.png") none "b.png is not a readable image"
  check "open: the answer for a closed tab is dropped"
    (s4.docs.size == s3.docs.size && s4.message == s3.message) s4.message
  -- 6. a closed tab's probe is told to stop
  let sh ← afterTick {} {} { st := s1 }
  let started := (← imageProbes.get).any (·.1 == 7)
  let sh ← afterTick {} {} { sh with st := s3 }
  let stopped := !(← imageProbes.get).any (·.1 == 7)
  check "open: a probe starts for a waiting tab and stops when the tab closes"
    (started && stopped) s!"{started} {stopped}"
  discard <| drainJobs sh
where
  /-- The probe numbers the image tabs of `s` wait for. -/
  checkIndices (s : State) : Array Nat := (checkingImages s).map (·.1)

end LeanTests.UserFileOpen
