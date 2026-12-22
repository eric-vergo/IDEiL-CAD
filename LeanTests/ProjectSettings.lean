/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Setup
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.TempDir

/-!
# The settings of a project reach into the packages it has on disk

What Lake gives a file depends on more than the files in the workspace's own folder: a
package required by path, or cloned under `.lake/packages`, has a lakefile, a manifest and a
toolchain file of its own. `Project.settingsScan` lists them all, and the number an engine is
created for (`EngineBridge.settingsToken`) and the key Lake's cached answers are kept under
(`Project.stampOf`) both read that list. This module checks, on a project made in a temporary
folder:

1. the list: the workspace's folder, a package the lakefile requires by path, a package that
   package requires by path (a dependency of a dependency, with no manifest that names it), a
   path package and a cloned package the root's manifest names, and the package overrides of the
   workspace alone;
2. the number moves when any one of those files changes: a dependency's lakefile, a dependency of
   a dependency's `lean-toolchain`, a cloned package's lakefile, a manifest created in a
   dependency, the root's manifest edited; and so does the stamp Lake's answers are kept under;
3. a file rewritten to another text of the same size with its modification time put back moves
   the number and the key of Lake's cached answers (the texts are compared, by a hash, not the
   times alone): a kept answer and the project record are used only for the same texts;
4. the bounds: no more folders than `Project.settingsPackageCap`, and a file over
   `Project.settingsTextCap` is told apart by its time and size;
5. the coverage: a scan within its bounds says it is complete, and a scan that left a folder out,
   did not read a file's text (over its cap, past the cap of all the bytes read, a link) says
   that it is not and why (`SettingsScan.gap?`), and so does the bridge's reading of the
   settings an engine is created for (`EngineBridge.settingsReading`).
-/

namespace LeanTests.ProjectSettings

open LeanTests.Support (Check withTempDir)
open Ideil.Project Ideil.UI

/-- `text` written to `p`, its folder made first. -/
def put (p : System.FilePath) (text : String) : IO Unit := do
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p text

/-- The root's manifest: a path package in `vendored` and a cloned package `g`, and `extra`. -/
def manifest (extra : String := "") : String :=
  "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": [" ++
    "{\"type\": \"path\", \"name\": \"vendored\", \"dir\": \"vendored\"}, " ++
    "{\"type\": \"git\", \"name\": \"g\", \"url\": \"https://example.org/g\", \"rev\": \"0\"}" ++
    extra ++ "]}\n"

/-- The project of the checks under `root`: its lakefile requires `sub` by path; `sub`'s Lean
lakefile requires `deep` by path; the manifest names `vendored` and the clone of `g`. The Lean
file the number is asked for. -/
def project (root : System.FilePath) : IO System.FilePath := do
  put (root / "lean-toolchain") (ideilToolchain ++ "\n")
  put (root / "lakefile.toml") "name = \"p\"\n\n[[require]]\nname = \"sub\"\npath = \"sub\"\n"
  put (root / "lake-manifest.json") manifest
  put (root / "sub" / "lakefile.lean")
    "import Lake\nopen Lake DSL\npackage sub\nrequire deep from \"../deep\"\n"
  put (root / "deep" / "lakefile.toml") "name = \"deep\"\n"
  put (root / "deep" / "lean-toolchain") (ideilToolchain ++ "\n")
  put (root / "vendored" / "lakefile.toml") "name = \"vendored\"\n"
  put (root / ".lake" / "packages" / "g" / "lakefile.lean") "import Lake\npackage g\n"
  put (root / "A.lean") "theorem a : 1 = 1 := rfl\n"
  return root / "A.lean"

/-- `p` rewritten to `text` with the modification time it had. Whether the time and size are
the ones it had (the rewrite is then invisible to a look at the file's metadata). -/
def rewriteKeepingTime (p : System.FilePath) (text : String) : IO Bool := do
  let before ← fileStamp p
  let ref : System.FilePath := p.toString ++ ".ref"
  discard <| IO.Process.run { cmd := "/bin/cp", args := #["-p", p.toString, ref.toString] }
  IO.FS.writeFile p text
  discard <| IO.Process.run { cmd := "/usr/bin/touch", args := #["-r", ref.toString, p.toString] }
  IO.FS.removeFile ref
  return (← fileStamp p) == before

/-- The checks of item 5 that need a project of their own: a project within every bound is
complete; one whose settings files are under the cap of a file each but over the cap of all the
bytes read is not; one whose lakefile is a symbolic link (the reader does not follow one) is not. -/
def coverage (check : Check) : IO Unit :=
  withTempDir fun tmp => do
    let root ← IO.FS.realPath tmp
    let a ← project root
    let scan ← settingsScan root
    check "settings: a scan within its bounds says it is complete"
      (scan.gap?.isNone && (← EngineBridge.settingsReading a).2.isNone) s!"{scan.gap?}"
    -- nine folders whose lakefiles are just under the cap of one file: more than the cap in all
    let pad := String.ofList (List.replicate (settingsTextCap - 64) 'x')
    let reqs := (List.range 9).foldl (init := "name = \"p\"\n") fun acc i =>
      acc ++ s!"\n[[require]]\nname = \"w{i}\"\npath = \"wide/w{i}\"\n"
    put (root / "lakefile.toml") reqs
    for i in [0:9] do
      put (root / "wide" / s!"w{i}" / "lakefile.toml") (s!"name = \"w{i}\"\n# " ++ pad ++ "\n")
    let wide ← settingsScan root
    check "settings: files under the cap of one file each, over the cap of all the bytes read: the \
        scan says it is not complete"
      (wide.gap?.any (·.contains "in all")) s!"{wide.gap?}"
    invalidate root
    Ideil.Rt.IO.removeAll (root / "wide")
    put (root / "lakefile.toml") "name = \"p\"\n"
    put (root / "real-lakefile.toml") "name = \"p\"\n"
    IO.FS.removeFile (root / "lakefile.toml")
    discard <| IO.Process.run
      { cmd := "/bin/ln", args := #["-s", "real-lakefile.toml", (root / "lakefile.toml").toString] }
    let linked ← settingsScan root
    check "settings: a lakefile that is a symbolic link is not read: the scan says it is not \
        complete"
      (linked.gap?.any (·.startsWith "lakefile.toml is a symbolic link")) s!"{linked.gap?}"
    -- a regular lakefile that cannot be read: the reason is the true one, not a link
    IO.FS.removeFile (root / "lakefile.toml")
    put (root / "lakefile.toml") "name = \"p\"\n"
    IO.setAccessRights (root / "lakefile.toml") {}
    let closed ← settingsScan root
    IO.setAccessRights (root / "lakefile.toml") { user := { read := true, write := true } }
    check "settings: a lakefile without read permission is not read: the scan says so, with the \
        cause the reader met, never that it is a link"
      (closed.gap? == some "lakefile.toml: permission denied (error code: 13), not read")
      s!"{closed.gap?}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit :=
  withTempDir fun tmp => do
    let root ← IO.FS.realPath tmp
    let a ← project root
    let scan ← settingsScan root
    let files := scan.files
    let norm (p : System.FilePath) := (Ideil.Core.Path.normPathRooted p).toString
    let folders : Array System.FilePath :=
      #[root, root / "sub", root / "deep", root / "vendored", root / ".lake" / "packages" / "g"]
    let want := folders.flatMap (fun d => (watchedFiles d).map norm) ++ #[norm (overridesFile root)]
    check "settings: the files of the workspace's folder, of a package required by path, of the \
        package that one requires by path, and of the path package and the clone its manifest \
        names: four files of each folder, and the package overrides of the workspace"
      (files.size == 21 && want.all fun w => files.any fun f => norm f.path == w)
      s!"{files.map (·.path)}"
    check "settings: a file that exists is listed with its time and size and a hash of its text, \
        one that does not with neither"
      (files.all (fun f => f.stamp.isSome == (f.text != 0)) &&
        (files.filter (·.stamp.isSome)).size == 8)
      s!"{(files.filter (·.stamp.isSome)).map (·.path)}"
    -- the number an engine is created for, and the key of Lake's cached answers
    let mut token ← EngineBridge.settingsToken a
    let mut stamp ← stampOf root
    check "settings: the number of a file of the project is not a loose file's, and is the same \
        when nothing changed"
      (token != 0 && token == (← EngineBridge.settingsToken a)) s!"{token}"
    let changes : Array (String × IO Unit) := #[
      ("the lakefile of a package required by path",
        put (root / "sub" / "lakefile.lean")
          "import Lake\nopen Lake DSL\npackage sub where\nrequire deep from \"../deep\"\n"),
      ("the lean-toolchain of a dependency of a dependency",
        put (root / "deep" / "lean-toolchain") "leanprover/lean4:v4.34.0\n"),
      ("the lakefile of a package cloned under .lake/packages",
        put (root / ".lake" / "packages" / "g" / "lakefile.lean") "import Lake\npackage g where\n"),
      ("a manifest created in a dependency",
        put (root / "sub" / "lake-manifest.json") "{\"packages\": []}\n"),
      ("a toolchain file created in a path package the manifest names",
        put (root / "vendored" / "lean-toolchain") (ideilToolchain ++ "\n")),
      ("the root's manifest edited",
        put (root / "lake-manifest.json")
          (manifest ", {\"type\": \"path\", \"name\": \"late\", \"dir\": \"late\"}"))]
    for (what, change) in changes do
      change
      let t ← EngineBridge.settingsToken a
      let s ← stampOf root
      check s!"settings: {what}: the number an engine is created for moves, and so does the stamp \
          Lake's answers are kept under"
        (t != token && s != stamp) s!"{token} {t}"
      token := t
      stamp := s
    check "settings: a package the edited manifest names is looked at from then on"
      ((← settingsScan root).files.any (·.path == root / "late" / "lakefile.toml")) ""
    -- a rewrite that a look at the times and sizes cannot see
    put (root / "sub" / "lakefile.toml") "name = \"sub\"\n# option = true \n"
    token ← EngineBridge.settingsToken a
    stamp ← stampOf root
    let ws : Workspace :=
      { root, lakefile := root / "lakefile.toml", name := "p", toolchain? := some ideilToolchain }
    putRecord { root, realRoot := ws.realRoot, stamp, leanPath := #["/l/a"], srcPath := #[],
                precompiled := false }
    let served ← record? ws
    let kept ← rewriteKeepingTime (root / "sub" / "lakefile.toml")
      "name = \"sub\"\n# option = false\n"
    check "settings: a dependency's lakefile rewritten to another text of the same size, its \
        modification time put back: the time and size are the ones it had, and the number moves"
      (kept && (← EngineBridge.settingsToken a) != token) s!"time and size kept: {kept}"
    check "settings: the same rewrite moves the key Lake's cached answers are kept under, and the \
        project record kept for the text before serves no file"
      (kept && served.isSome && (← stampOf root) != stamp && (← record? ws).isNone)
      s!"record before: {served.isSome}"
    invalidate root
    -- the bounds
    let many := (List.range 80).foldl (init := "name = \"p\"\n") fun acc i =>
      acc ++ s!"\n[[require]]\nname = \"m{i}\"\npath = \"many/m{i}\"\n"
    put (root / "lakefile.toml") many
    IO.FS.removeFile (root / "lake-manifest.json")
    let manyScan ← settingsScan root
    let n := manyScan.files.size
    check "settings: a lakefile that requires eighty folders by path: no more folders are looked \
        at than the cap, four files of each and the package overrides"
      (n == 4 * settingsPackageCap + 1) s!"{n}"
    check "settings: that scan says it is not complete: it left folders out"
      (manyScan.gap?.any (·.contains "package folders")) s!"{manyScan.gap?}"
    let big := String.ofList (List.replicate (settingsTextCap + 1) 'x')
    put (root / "lakefile.toml") ("name = \"p\"\n# " ++ big ++ "\n")
    let bigScan ← settingsScan root
    let f? := bigScan.files.find? (·.path == root / "lakefile.toml")
    check "settings: a settings file larger than the reader takes is not read: it is told apart \
        by its time and size"
      (f?.any fun f => f.stamp.isSome && f.text == 0) s!"{repr (f?.map (·.text))}"
    check "settings: that scan says it is not complete, and names the file it did not read"
      (bigScan.gap?.any (·.startsWith "lakefile.toml ")) s!"{bigScan.gap?}"
    let (_, readingGap?) ← EngineBridge.settingsReading a
    check "settings: the reading of the settings an engine is created for says so too"
      (readingGap? == bigScan.gap? && readingGap?.isSome) s!"{readingGap?}"
    coverage check

end LeanTests.ProjectSettings
