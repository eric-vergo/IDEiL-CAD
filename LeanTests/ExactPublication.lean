/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.App.Commands
import LeanTests.Support.TempDir

/-!
# Publication through the shell and project replacement
-/

namespace LeanTests.ExactPublication

open Ideil.Core Ideil.UI

private def edited (path : System.FilePath) (raw : String) : IO EditorDoc := do
  IO.FS.writeBinFile path raw.toUTF8
  let .read doc buf text ← Document.loadExact path | throw (IO.userError "read failed")
  let d := EditorDoc.readText { doc, buf } text
  return (update (State.ofDoc d) (.key (.char 'X') {})).1.cur

private def matchesFile (d : EditorDoc) (raw : String) : IO Bool := do
  let some t := d.savedTab | return false
  return t.key == d.fileKey && !d.doc.dirty && Document.SavedTab.settledClean d.savedTab &&
    t.file.saved.baseline.text == raw && (← IO.FS.readBinFile d.doc.path) == raw.toUTF8

private def both (root : System.FilePath) : IO Bool := do
  let a ← edited (root / "a") "a\r\nb\nc"
  let b ← edited (root / "b") "a\rb\r\nc\n"
  let st : State := { docs := #[a], other? := some { docs := #[b] } }
  let sh ← runCmds {} {} { st } #[.saveAll]
  let some g := sh.st.other? | return false
  let some other := g.docs[0]? | return false
  return sh.saveAllFailed.isEmpty && sh.st.cur.uid != other.uid && other.doc.leanDiffers &&
    (← matchesFile sh.st.cur "Xa\r\nb\nc") && (← matchesFile other "Xa\rb\r\nc\n")

private def conflict (p : System.FilePath) : IO Bool := do
  let d ← edited p "a\r\nb\n"
  let d := { d with diskNoticed := some (1, 2) }
  IO.FS.writeFile p "external"
  let sh ← runCmds {} {} { st := State.ofDoc d } #[.save]
  let some t := sh.st.cur.savedTab | return false
  if !t.failed || t.pending.isSome || t.file.saved.baseline.text != "a\r\nb\n" ||
      !sh.st.dirty || (← IO.FS.readFile p) != "external" then return false
  -- a second save asks again; only the answer Overwrite writes the file
  let sh ← runCmds {} {} sh #[.save]
  if !sh.st.dirty || (← IO.FS.readFile p) != "external" then return false
  let done ← runCmds {} {} { sh with st := sh.st.setOverwriteArmed true } #[.save]
  return done.st.cur.checkSource?.isSome && (← matchesFile done.st.cur "Xa\r\nb\n")

private def first (root : System.FilePath) : IO Bool := do
  let named ← edited (root / "source") "a\r\nb\n"
  let untitled := { named.detachFile with untitled := true }
  let path := root / "new"
  IO.FS.writeFile path "occupied"
  let st := State.ofDoc untitled
  let refused ← runCmds {} {} { st } #[.saveAs path .absent]
  if !refused.st.cur.untitled || refused.st.cur.savedTab.isSome ||
      (← IO.FS.readFile path) != "occupied" then return false
  IO.FS.removeFile path
  let sh ← runCmds {} {} { st } #[.saveAs path .absent]
  return !sh.st.cur.untitled && sh.st.doc.path == path && (← matchesFile sh.st.cur "Xa\r\nb\n")

private def aliases (root : System.FilePath) : IO Bool := do
  let path := root / "disk.lean"
  let alias := root / "alias.lean"
  IO.FS.writeFile path "hit\r\nb\nc\r\n"
  let result ← IO.Process.output { cmd := "/bin/ln", args := #[path.toString, alias.toString] }
  if result.exitCode != 0 then return false
  let edits : Array SearchHit := #[{ path, pos := ⟨0, 0⟩, len := 3, text := "hit" }]
  let (n, _, missed) ← Ideil.Project.Search.replaceOnDiskReport root edits "new" {} #[alias]
  if n != 0 || missed.size != 1 || (← IO.FS.readFile alias) != "hit\r\nb\nc\r\n" then return false
  let (n, hits, _) ← Ideil.Project.Search.replaceOnDiskReport root edits "new"
  return n == 1 && hits == 1 && (← IO.FS.readFile alias) == "new\r\nb\nc\r\n"

/-- Use real files and shell commands without platform callbacks. -/
def run : IO (Array String) := Support.withTempDir fun root => do
  let mut bad := #[]
  unless ← both root do bad := bad.push "Save All in both groups"
  unless ← conflict (root / "conflict") do bad := bad.push "Save conflict and overwrite"
  unless ← first root do bad := bad.push "Save As conflict and first publication"
  unless ← aliases root do bad := bad.push "hard link and mixed replacement"
  return bad

end LeanTests.ExactPublication
