/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.IO
import LeanTests.Support.Args

/-!
# Runtime IO test

`ideil-rt-test`: `Ideil.Rt.IO` checks (files, directories, processes).
-/

open Ideil Ideil.Rt

/-- The number of passed and failed checks. -/
structure Tally where
  /-- Checks that passed. -/
  passed : Nat := 0
  /-- Checks that failed. -/
  failed : Nat := 0

/-- With `--all`, runs the `Ideil.Rt.IO` checks; exit code 0 when every check passes. -/
def main (args : List String) : IO UInt32 := do
  let program : LeanTests.Support.Program := { name := "ideil-rt-test" }
  if let some code ← LeanTests.Support.argsAnswered? program args then return code
  if let some code ← LeanTests.Support.nothingAsked? program args then return code
  let io ← IO.mkRef ({} : Tally)
  let cio (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
    if ok then io.modify fun x => { x with passed := x.passed + 1 }
    else
      io.modify fun x => { x with failed := x.failed + 1 }
      IO.eprintln s!"FAIL io {name} {detail}"
  let tmp ← Rt.IO.createTempDir
  let d := tmp / "a" / "b"
  Rt.IO.mkdirAll d
  cio "mkdirAll" (← Rt.IO.isDir d)
  Rt.IO.mkdirAll d
  let f := d / "x.txt"
  Rt.IO.writeFile f "héllo\nwörld\n"
  cio "readFile" ((← Rt.IO.readFile f) == "héllo\nwörld\n")
  let st ← Rt.IO.stat f
  cio "stat size" (st.size == "héllo\nwörld\n".utf8ByteSize && st.kind == .file) s!"{repr st}"
  cio "stat mtime" (st.mtimeSec > 1600000000)
  cio "exists" ((← Rt.IO.fileExists f) && !(← Rt.IO.fileExists (d / "nope")))
  let bad := d / "bad.txt"
  Rt.IO.writeBytes bad (ByteArray.mk #[0x61, 0x62, 0xff, 0x63])
  let msg ← try discard <| Rt.IO.readFile bad; pure "" catch e => pure (toString e)
  cio "invalid utf8" (msg.contains "not valid UTF-8" && msg.contains "offset 2") msg
  let big := String.ofList (List.replicate 300000 'z')
  Rt.IO.writeFile (d / "big") big
  cio "big file" ((← Rt.IO.readFile (d / "big")) == big)
  Rt.IO.rename (d / "big") (d / "big2")
  cio "rename" (!(← Rt.IO.fileExists (d / "big")) && (← Rt.IO.fileExists (d / "big2")))
  cio "listDir" ((← Rt.IO.listDir d) == #["bad.txt", "big2", "x.txt"]) s!"{← Rt.IO.listDir d}"
  let missing ← try discard <| Rt.IO.readFile (d / "nope"); pure "" catch e => pure (toString e)
  cio "missing file error" (missing.contains "no such file") missing
  let r1 ← Rt.IO.runUngated { cmd := "sh", args := #["-c", "echo out; echo err >&2; exit 3"] }
  cio "run" (r1.map (fun o => (o.exitCode, o.stdout, o.stderr)) == some (3, "out\n", "err\n"))
  let r2 ← Rt.IO.runUngated { cmd := "pwd", cwd := some d }
  let real := (← Rt.IO.runUngated
    { cmd := "sh", args := #["-c", "cd \"$0\" && pwd -P", d.toString] })
  cio "run cwd" ((r2.map (·.stdout)) == (real.map (·.stdout)) || (r2.map (·.stdout)) ==
      some s!"{d}\n")
  let r3 ← Rt.IO.runUngated
      { cmd := "sh", args := #["-c", "echo $IDEIL_RT_X"], env := #[("IDEIL_RT_X", some "42")] }
  cio "run env" ((r3.map (·.stdout)) == some "42\n")
  -- the run ends at its 200 ms timeout, long before a five-second child would: a reference child
  -- of three seconds, started first, still runs when it returns (a state, not a measured time)
  let ref ← Rt.IO.spawnUngated { cmd := "sleep", args := #["3"] }
  let r4 ← Rt.IO.runUngated { cmd := "sleep", args := #["5"] } (timeoutMs? := some 200)
  let refRuns := (← ref.tryWait).isNone
  ref.kill
  discard <| ref.wait
  cio "run timeout: ended before a 3 s reference child" (r4.isNone && refRuns) s!"{refRuns}"
  let r5 ← try discard <| Rt.IO.runUngated { cmd := "/nonexistent/prog" }; pure "" catch e =>
      pure (toString e)
  cio "spawn missing exe" (!r5.isEmpty) r5
  let c ← Rt.IO.spawnUngated
      { cmd := "sh", args := #["-c", "echo one; sleep 0.2; echo two; printf three"] }
  let lr ← Rt.IO.LineReader.new c.stdout?.get!
  let l1 ← lr.next
  let l2 ← lr.next
  let l3 ← lr.next
  let l4 ← lr.next
  let code ← c.wait
  cio "spawn lines" ([l1, l2, l3, l4] == [some "one", some "two", some "three", none] && code == 0)
    s!"{[l1, l2, l3, l4]}"
  c.stdout?.get!.close
  if let some e := c.stderr? then e.close
  Rt.IO.removeAll tmp
  cio "removeAll" (!(← Rt.IO.fileExists tmp))
  cio "lossy" (Rt.IO.decodeLossy (ByteArray.mk #[0x61, 0xff, 0x62]) == "a�b")
  let y ← io.get
  IO.println s!"rt io: {y.passed} passed, {y.failed} failed"
  return if y.failed == 0 then 0 else 1
