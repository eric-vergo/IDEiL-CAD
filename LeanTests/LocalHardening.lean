/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import Ideil.Engine.Client
import Ideil.Project.Recovery
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events

/-!
# What a child's output, a crash and a build may not do

Run from `LeanTests/Gui.lean`'s `main`:

1. **A child's line**: a line of 1 GiB from a child process reaches the reader cut to its first
   16 MiB, followed by ` [line truncated at 16 MiB]`, and the next line arrives whole after it;
   a 15 MiB line delivered in pipe-sized reads is split in linear time.
2. **An LSP header**: `readLspBody` refuses a `Content-Length` over 256 MiB before reading any of
   the body.
3. **Control characters**: C1 controls written to the screen show as U+FFFD, and no cell, however
   it was written, sends a control character to the terminal.
4. **A crash-recovery copy**: the copy of a modified tab is written outside the project folder
   (which holds only the user's files afterwards), is found again when the file is opened, and
   goes when the file is saved.
5. **The build**: this test executable (linked with the same C objects as the app) does not
   contain the path of the toolchain under the builder's home.

Parts 1 to 5 (`behaviour`) go through the long-standing entry points (`LineReader.new`,
`readLspBody`, `Screen.putStr`, `Ansi.frame`, the GUI loop's `step`, `openMessage`). Part 6
(`afterFix`) checks the functions that implement the limits: `LineCut.find`, a small `maxLine`,
`truncationMarker`, `Screen.safeChar`, `Recovery.fileName` / `fnv1a64`, the copy's place, its
modes and a planted link; and with no settings folder (`IDEIL_HOME=off`, no `HOME`) the per-user
temporary folder (`dirFrom`, `userTempDir`, `privateDir`, a copy written there). The end-to-end
runs of those two cases are `tests/pty/test_crash.py` (`NoSettingsRecoveryTest`) and
`tests/gui/app-flows.sh` (`recover-off`, `recover-nohome`), which set the environment the app starts
with.
-/

namespace LocalHardening

open LeanTests.Support (Check withTempDir)
open Ideil.Core Ideil.Term Ideil.UI IdeilGui

/-! ## 1. A child's line -/

/-- Read every line of `sh -c script` with a `LineReader`, within `ms` milliseconds; `none` when
the reader did not finish in time (the shell and its children are killed then). Also the time it
took. -/
private def readLines (script : String) (ms : Nat) :
    IO (Option (Array String) × LeanTests.Support.Span) := do
  let c ← Ideil.Rt.IO.spawnUngated { cmd := "sh", args := #["-c", script], stderr := .null }
  let some out := c.stdout? | return (none, .zero)
  let t0 ← LeanTests.Support.Stamp.now
  let task ← IO.asTask (prio := .dedicated) do
    let r ← Ideil.Rt.IO.LineReader.new out
    let mut acc := #[]
    repeat
      match ← r.next with
      | some l => acc := acc.push l
      | none => break
    return acc
  LeanTests.Support.waitUntil (IO.hasFinished task) ms (stepMs := 20)
  let dt ← t0.elapsed
  unless ← IO.hasFinished task do
    Ideil.Rt.IO.killAll ((← Ideil.Rt.IO.descendants c.pid.toNat) ++ #[c.pid.toNat])
    discard <| c.wait
    return (none, dt)
  discard <| c.wait
  out.close
  match task.get with
  | .ok ls => return (some ls, dt)
  | .error _ => return (none, dt)

/-- 1 GiB of NUL bytes as one line, then `after`: cut at 16 MiB with the marker, `after` whole. -/
def lineCap (check : Check) : IO Unit := do
  let (ls, dt) ← readLines "head -c 1073741824 /dev/zero; echo; echo after" 90000
  let mib := 1024 * 1024
  let marker := " [line truncated at 16 MiB]"
  match ls with
  | none =>
    LeanTests.Support.checkNote check "child line: a 1 GiB line is read within 90 s" false
      note!"{dt.msText} ms"
  | some ls =>
    let first := ls[0]?.getD ""
    LeanTests.Support.checkNote check
      "child line: a 1 GiB line arrives cut to 16 MiB with the marker"
      (ls.size == 2 && first.utf8ByteSize == 16 * mib + marker.utf8ByteSize &&
        first.endsWith marker && ls[1]? == some "after")
      note!"{ls.size} lines, the first {first.utf8ByteSize} bytes, {dt.msText} ms"

/-- A 15 MiB line (under the cap) in pipe-sized reads: read in well under a second (the
re-appending reader took several, rescanning and copying the whole line on every read). -/
def lineLinear (check : Check) : IO Unit := do
  let (ls, dt) ← readLines "head -c 15728640 /dev/zero; echo; echo end" 60000
  let ok := match ls with
    | some ls => ls.size == 2 && (ls[0]?.map (·.utf8ByteSize)) == some 15728640
    | none => false
  LeanTests.Support.boundCheck check
      "child line: a 15 MiB line is split in linear time (under 1.5 s)" dt (.ofMs 1500)
    (strict := true)
  check "child line: a 15 MiB line is read whole, then the next line" ok
    s!"{ls.map (·.size)} lines"

/-- `lineLinear` as a timing unit (the timing stage of `scripts/qa.sh` runs it). -/
def lineTiming (check : Check) : IO Unit := lineLinear check

/-! ## 2. An LSP header -/

/-- A header announcing 1 GiB: refused before any byte of the body is read. -/
def lspCap (check : Check) : IO Unit := do
  let header ← IO.mkRef ["Content-Length: 1073741824\r\n", "\r\n"]
  let asked ← IO.mkRef 0
  let getLine : IO String := header.modifyGet fun
    | l :: rest => (l, rest)
    | [] => ("", [])
  -- a body stream of 1 MiB of zeros, then its end
  let read (n : USize) : IO ByteArray := do
    let sent ← asked.get
    let k := min n.toNat (min 4096 (1024 * 1024 - sent))
    asked.set (sent + k)
    return ⟨Array.replicate k 0⟩
  let r ← try
      match ← Ideil.Engine.Client.readLspBody getLine read with
      | some b => pure s!"a body of {b.size} bytes"
      | none => pure "the end of the stream"
    catch e => pure s!"error: {e}"
  check "LSP header: Content-Length over 256 MiB refused before the body is read"
    (r.startsWith "error:" && (← asked.get) == 0) s!"{r}; {← asked.get} body bytes read"

/-! ## 3. Control characters -/

/-- C1 controls in `putStr` show as U+FFFD; a control character set straight into a cell does not
reach the terminal's output. -/
def controls (check : Check) : IO Unit := do
  let s := (Screen.blank 10 1).putStr 0 0 "a\u0085b\u009bc"
  let row := (s.cells[0]!.toList.take 5).map (·.ch)
  check "putStr shows U+0085 and U+009B as U+FFFD" (row == ['a', '�', 'b', '�', 'c'])
    s!"{row.map Char.toNat}"
  let raw := (Screen.blank 4 1).set 0 0 { ch := '\x1b' } |>.set 0 1 { ch := '\u009b' }
    |>.set 0 2 { ch := '\x07' }
  let out := Ansi.frame none raw
  let clean := Ansi.frame none ((Screen.blank 4 1).set 0 0 { ch := ' ' } |>.set 0 1 { ch := ' ' }
    |>.set 0 2 { ch := ' ' })
  let count (t : String) (c : Char) := (t.toList.filter (· == c)).length
  check "no cell sends ESC, CSI or BEL to the terminal"
    (count out '\x1b' == count clean '\x1b' && count out '\u009b' == 0 && count out '\x07' == 0)
    (toString (repr out))

/-! ## 4. A crash-recovery copy -/

/-- The names in `dir`, sorted. -/
private def names (dir : System.FilePath) : IO (List String) := do
  return ((← Ideil.Rt.IO.listDir dir).toList.mergeSort (· ≤ ·))

/-- A modified tab of `proj/a.lean` gets its copy (two seconds after the edit, here at once) with
nothing new in `proj`; the copy is offered when the file is opened again and goes on a save. -/
def recovery (check : Check) : IO Unit := withTempDir fun tmp => do
  let proj := tmp / "proj"
  IO.FS.createDirAll proj
  let file := proj / "a.lean"
  IO.FS.writeFile file "def a := 1\n"
  let st0 ← initialState #[file] "" 60 12
  let tr ← Stub.new 60 12
  let tb := Stub.backend tr
  let some sh ← step tb {} { st := st0 } | check "recovery: first step" false ""; return
  tr.keys.set #[.char 'x']
  let some sh ← step tb {} sh | check "recovery: edit step" false ""; return
  let some sh ← step tb {} { sh with recoveryMs := 0, changed := true }
    | check "recovery: write step" false ""; return
  check "recovery: the copy is written" (!sh.recoverWritten.isEmpty) s!"{sh.recoverWritten}"
  waitRecoveryWrites  -- (the copy is written by a task)
  check "recovery: nothing but the user's file in the project folder"
    ((← names proj) == ["a.lean"]) s!"{← names proj}"
  check "recovery: the copy is not inside the project folder"
    (sh.recoverWritten.all fun p => !(p.toString.startsWith proj.toString)) s!"{sh.recoverWritten}"
  -- after a crash: the next start (another instance) opens the file again and finds its copy
  Ideil.Project.Recovery.startOver
  let (doc, _) ← Document.load file
  let msg ← openMessage doc ""
  check "recovery: found again when the file is opened"
    (msg.startsWith "Recovery copy from a crash") msg
  tr.keys.set #[.ctrl 's']
  let some _ ← step tb {} sh | check "recovery: save step" false ""; return
  let (doc', _) ← Document.load file
  let msg' ← openMessage doc' ""
  check "recovery: a save drops the copy" (!(msg'.startsWith "Recovery copy")) msg'
  check "recovery: the project folder still holds only the user's file"
    ((← names proj) == ["a.lean"]) s!"{← names proj}"

/-! ## 5. The build -/

/-- Whether `needle` occurs in `hay` (a plain scan; `needle` is not empty). -/
private def contains (hay needle : ByteArray) : Bool := Id.run do
  let n := needle.size
  if n == 0 || hay.size < n then return false
  let first := needle[0]!
  for i in [0:hay.size - n + 1] do
    if hay[i]! == first then
      let mut same := true
      for j in [1:n] do
        if hay[i + j]! != needle[j]! then
          same := false
          break
      if same then return true
  return false

/-- This executable does not name the toolchains' folder of the builder's elan,
`$ELAN_HOME/toolchains/` (else `$HOME/.elan/toolchains/`), which `lean/lean.h`'s assertions put
into every C object compiled without a prefix map. The program is read whole, up to 1 GiB: the
limit of a user's file is not about it. -/
def buildPaths (check : Check) : IO Unit := do
  let exe ← IO.appPath
  let bytes ← Ideil.Rt.IO.readBytes exe (cap := 1 <<< 30)
  let elan ← match ← IO.getEnv "ELAN_HOME" with
    | some e => pure e
    | none => pure s!"{(← IO.getEnv "HOME").getD ""}/.elan"
  let needle := elan ++ "/toolchains/"
  check "build: the executable does not contain the toolchain's path under the home"
    (!contains bytes needle.toUTF8) s!"{needle} in {exe} ({bytes.size} bytes)"

/-- Parts 1 to 5. -/
def behaviour (check : Check) : IO Unit := do
  lineCap check
  lspCap check
  controls check
  recovery check
  buildPaths check

/-! ## 6. The functions of the fix -/

/-- `LineCut.find`, a reader with `maxLine` 4, the marker's text, the LSP body limit. -/
def lineChecks (check : Check) : IO Unit := do
  let b := "abcd\nefghij\nkl".toUTF8
  check "LineCut: a line of exactly maxLine bytes is whole"
    (Ideil.Rt.IO.LineCut.find b 0 0 4 == .line 4) ""
  check "LineCut: a longer one is cut" (Ideil.Rt.IO.LineCut.find b 5 5 4 == .long) ""
  check "LineCut: the last bytes need more" (Ideil.Rt.IO.LineCut.find b 12 12 4 == .more 14) ""
  check "LineCut: the searched part is not searched again"
    (Ideil.Rt.IO.LineCut.find "ab\ncd".toUTF8 0 3 9 == .more 5) ""
  check "marker: in MiB and in bytes"
    (Ideil.Rt.IO.truncationMarker (16 * 1024 * 1024) == " [line truncated at 16 MiB]" &&
      Ideil.Rt.IO.truncationMarker 4 == " [line truncated at 4 bytes]") ""
  let c ← Ideil.Rt.IO.spawnUngated
    { cmd := "printf", args := #["abcd\\nabcdefgh\\nij\\nklmnopq"], stderr := .null }
  let r ← Ideil.Rt.IO.LineReader.new c.stdout?.get! (maxLine := 4)
  let mut ls := #[]
  repeat
    match ← r.next with
    | some l => ls := ls.push l
    | none => break
  discard <| c.wait
  c.stdout?.get!.close
  let m := Ideil.Rt.IO.truncationMarker 4
  check "hardening: LineReader cuts lines at maxLine 4"
      (ls == #["abcd", "abcd" ++ m, "ij", "klmn" ++ m]) s!"{ls}"
  let lines ← IO.mkRef ["Content-Length: 11\r\n", "\r\n"]
  let r ← try
      discard <| Ideil.Engine.Client.readLspBody
        (lines.modifyGet fun | l :: t => (l, t) | [] => ("", [])) (fun _ => pure .empty)
        (maxBody := 10)
      pure ""
    catch e => pure (toString e)
  check "hardening: an LSP message over maxBody is refused with its size" (r == "LSP message of \
      11 bytes (the limit is 10)") r

/-- `safeChar` over the control ranges and their neighbours: a C0 control or DEL as its control
picture (a tab as a blank), a C1 control as U+FFFD, the line separator as the invisible marker. -/
def charChecks (check : Check) : IO Unit := do
  let cases : List (Nat × Char) :=
    [(0, '\u2400'), (0x07, '\u2407'), (0x09, ' '), (0x1b, '\u241B'), (0x1f, '\u241F'),
     (0x20, ' '), (0x7e, '~'), (0x7f, '\u2421'), (0x80, '\uFFFD'), (0x9f, '\uFFFD'),
     (0xa0, '\u00A0'), (0x2028, '▯')]
  let bad := cases.filter fun (n, want) => Screen.safeChar (Char.ofNat n) != want
  check "safeChar: C0, DEL, C1 and the line separator" bad.isEmpty s!"{bad.map (·.1)}"

/-- The mode bits of `p` (`stat -f %Lp`), e.g. `600`. -/
private def modeOf (p : System.FilePath) : IO String := do
  let some o ← Ideil.Rt.IO.runUngated
    { cmd := "stat", args := #["-f", "%Lp", p.toString] } | return "?"
  return o.stdout.trimAscii.toString

/-- The copy's name, its folder and modes, and a link planted at its name. -/
def recoveryChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  check "Recovery: FNV-1a test vectors"
    (Ideil.Project.Recovery.fnv1a64 "" == 0xcbf29ce484222325 &&
      Ideil.Project.Recovery.fnv1a64 "a" == 0xaf63dc4c8601ec8c) ""
  let n := Ideil.Project.Recovery.fileName "/w/p/x y/Ünï code.lean"
  check "Recovery: the name is the hash and the safe last component"
    (n == Ideil.Core.Hex.hexLower (Ideil.Project.Recovery.fnv1a64 "/w/p/x y/Ünï code.lean").toNat 16
      ++ "-_n__code.lean") n
  let long := Ideil.Project.Recovery.fileName ("/w/" ++ String.ofList (List.replicate 300 'a'))
  check "Recovery: at most 64 characters of the file's name" (long.length == 16 + 1 + 64) long
  check "Recovery: '..' and '/' give one component starting with a hex digit"
    ((["..", ".", "/", "", "a/.."].map Ideil.Project.Recovery.fileName).all fun n =>
      !n.contains '/' && n != ".." && n != "." &&
        (n.front.isDigit || ('a' ≤ n.front && n.front ≤ 'f')))
    ""
  let saved ← Ideil.Project.Recovery.dirOverride.get
  let home := tmp / "home" / "recover"
  Ideil.Project.Recovery.dirOverride.set (some home)
  try
    let file := tmp / "proj" / "b.lean"
    IO.FS.createDirAll (tmp / "proj")
    IO.FS.writeFile file "def b := 1\n"
    let some rp ← Ideil.Project.Recovery.path? file | check "Recovery: a path" false ""; return
    let own := home / (← Ideil.Project.Recovery.self).name
    check "Recovery: the copy is in this instance's folder in the recovery folder"
      (rp.parent == some own) s!"{rp}"
    Ideil.Project.Recovery.write rp "def b := 2\n"
    check "Recovery: folders 0700, copy 0600"
      ((← modeOf home) == "700" && (← modeOf own) == "700" && (← modeOf rp) == "600")
      s!"{← modeOf home} {← modeOf own} {← modeOf rp}"
    let rp2 ← Ideil.Project.Recovery.path? ((tmp / "proj" / "." / "b.lean"))
    check "Recovery: another spelling of the file finds the same copy" (rp2 == some rp) s!"{rp2}"
    -- a link planted at the copy's name: the write fails and its target is not created
    IO.FS.removeFile rp
    let target := tmp / "target"
    discard <| Ideil.Rt.IO.runUngated { cmd := "ln", args := #["-s", target.toString, rp.toString] }
    -- the copy is written under a temporary name and renamed over the link, which goes
    let r ← try Ideil.Project.Recovery.write rp "secret\n"; pure "written" catch _ => pure "refused"
    check "Recovery: a link at the copy's name is not followed (replaced, its target not made)"
      (!(← target.pathExists) && !(← Ideil.Rt.IO.isLink rp)) r
  finally
    Ideil.Project.Recovery.dirOverride.set saved

/-- With no settings folder: where the directory is (both cases), the per-user temporary folder,
the private directory's checks, and a copy written in the temporary folder's recovery directory. -/
def tempChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let t : System.FilePath := "/T"
  let off := Ideil.Project.ConfigDir.dirFor (some "off") none (some "/h")
  let noHome := Ideil.Project.ConfigDir.dirFor none none none
  check "Recovery: IDEIL_HOME=off and no HOME: the temporary folder's directory"
    (Ideil.Project.Recovery.dirFrom off (some (Ideil.Project.Recovery.tempDirIn t)) ==
        some (t / "ideil-cad-recover") &&
      Ideil.Project.Recovery.dirFrom noHome (some (Ideil.Project.Recovery.tempDirIn t)) ==
        some (t / "ideil-cad-recover")) ""
  check "Recovery: a settings folder wins; no folder at all, no directory"
    (Ideil.Project.Recovery.dirFrom (Ideil.Project.ConfigDir.dirFor none none (some "/h"))
        (some (Ideil.Project.Recovery.tempDirIn t))
        == some ((("/h" : System.FilePath) / ".config" / "ideil-cad" / "recover")) &&
      Ideil.Project.Recovery.dirFrom off none == none) ""
  let some base ← Ideil.Project.Recovery.userTempDir
    | check "Recovery: a per-user temporary folder" false ""
  let others := ((← modeOf base).toList.drop 1).all fun c => "0145".contains c
  check "Recovery: the temporary folder is not the shared /tmp, and only this user writes it"
    (base.toString != "/tmp" && base.toString != "/private/tmp" && others)
    s!"{base} {← modeOf base}"
  -- the private directory: created 0700, a wider mode of ours tightened, a link or a file refused
  let pd := tmp / "priv"
  let PD (p : System.FilePath) (create := false) := Ideil.Project.Recovery.privateDir p create
  check "privateDir: a missing directory is not one" (!(← PD pd)) ""
  check "privateDir: created with mode 0700" ((← PD pd true) && (← modeOf pd) == "700")
    (← modeOf pd)
  discard <| Ideil.Rt.IO.runUngated { cmd := "chmod", args := #["755", pd.toString] }
  check "privateDir: a wider mode is set back to 0700" ((← PD pd) && (← modeOf pd) == "700")
    (← modeOf pd)
  let link := tmp / "link"
  discard <| Ideil.Rt.IO.runUngated { cmd := "ln", args := #["-s", pd.toString, link.toString] }
  check "privateDir: a link to a directory is refused" (!(← PD link) && !(← PD link true)) ""
  IO.FS.writeFile (tmp / "file") ""
  check "privateDir: a file is refused" (!(← PD (tmp / "file") true)) ""
  -- a copy in the temporary folder's recovery directory: 0700 / 0600, and gone afterwards
  let d := Ideil.Project.Recovery.tempDirIn base
  check "Recovery: tempDir is the temporary folder's directory"
    ((← Ideil.Project.Recovery.tempDir) == some d && (← Ideil.Project.Recovery.inTemp d)) s!"{d}"
  let rp := Ideil.Project.Recovery.pathIn d (← Ideil.Project.Recovery.canonicalOf (tmp / "t.lean"))
  try
    Ideil.Project.Recovery.write rp "def t := 2\n"
    check "Recovery: in the temporary folder, folder 0700, copy 0600"
      ((← modeOf d) == "700" && (← modeOf rp) == "600") s!"{← modeOf d} {← modeOf rp}"
    IO.FS.removeFile rp
    discard <| Ideil.Rt.IO.runUngated
      { cmd := "ln", args := #["-s", (tmp / "target").toString, rp.toString] }
    let r ← try Ideil.Project.Recovery.write rp "secret\n"; pure "written" catch _ => pure "refused"
    check "Recovery: in the temporary folder, a link at the copy's name is not followed"
      (!(← (tmp / "target").pathExists) && !(← Ideil.Rt.IO.isLink rp)) r
  finally
    try IO.FS.removeFile rp catch _ => pure ()

/-- Part 6. -/
def afterFix (check : Check) : IO Unit := do
  lineChecks check
  charChecks check
  recoveryChecks check
  tempChecks check

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  behaviour check
  afterFix check

end LocalHardening
