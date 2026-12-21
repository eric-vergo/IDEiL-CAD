/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Engines
import Ideil.Project.Trust
import LeanTests.Support.Check
import LeanTests.Support.TempDir

/-!
# A document has one identity

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--document-identity`).
A file and its project are the same, whatever spelling of the path names them:

1. **Paths** (`paths`): the one physical path of a file (`Ideil.Rt.IO.physicalPath`) and its URI,
   the absolute path without `.` and `..` (`absolutize`), and the project found from each spelling,
   also for workspace trust.
2. **Projects** (`projects`): when two projects are one (`Workspace`'s `==`).
-/

namespace LeanTests.DocumentIdentity

open Ideil.Engine Ideil.Project
open LeanTests.Support (Check withTempDir)

/-! ## Files -/

/-- Makes the symbolic link `link` that leads to `target`, in place of a link that is there. -/
def linkTo (target : String) (link : System.FilePath) : IO Unit := do
  let r ← IO.Process.output { cmd := "ln", args := #["-sfn", target, link.toString] }
  unless r.exitCode == 0 do throw (IO.userError s!"ln -s {target} {link}: {r.stderr}")

/-- `act` while `dir` is the only trusted folder. The record is kept in `store`. -/
def trusting {α : Type} (store dir : System.FilePath) (act : IO α) : IO α := do
  let old ← Trust.override.get
  IO.FS.writeFile store (Ideil.UI.TrustStore.add "" (← Trust.canonical dir))
  Trust.override.set (some (.store (some store)))
  try act finally Trust.override.set old

/-- True if workspace trust lets an engine run for `file`. -/
def permitted (file : System.FilePath) : IO Bool :=
  return (← Trust.decide .engine file) matches .ok _

/-- A lakefile with the libraries `libs`: the name of each, and its `autoImplicit`. -/
def lakefile (libs : Array (String × Bool)) : String :=
  libs.foldl (init := "name = \"identity\"\n") fun s (lib, auto) =>
    s ++ s!"\n[[lean_lib]]\nname = \"{lib}\"\nleanOptions = \{ autoImplicit = {auto} }\n"

/-- A project at `root` with the libraries `libs` (`lakefile`) and the files `files`: the name and
the text of each. -/
def project (root : System.FilePath) (libs : Array (String × Bool))
    (files : Array (String × String) := #[]) : IO Unit := do
  IO.FS.createDirAll root
  IO.FS.writeFile (root / "lakefile.toml") (lakefile libs)
  IO.FS.writeFile (root / "lean-toolchain") s!"{ideilToolchain}\n"
  for (n, t) in files do IO.FS.writeFile (root / n) t

/-! ## 1. Paths -/

/-- The physical path, the URI, the absolute path, and the project found, also for trust. -/
def paths (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  project (tmp / "tool") #[("Doc", false)] #[("Doc.lean", ""), ("sub.txt", "")]
  IO.FS.createDirAll (tmp / "tool" / "sub")
  IO.FS.writeFile (tmp / "Loose.lean") ""
  linkTo "tool" (tmp / "linked")
  linkTo "tool/sub" (tmp / "inner")
  linkTo "Doc.lean" (tmp / "tool" / "Alias.lean")
  linkTo "nowhere" (tmp / "dangling")
  let same (what : String) (f : System.FilePath → IO System.FilePath)
      (cases : Array (String × String)) : IO Unit := do
    for (given, want) in cases do
      let got ← f s!"{tmp}{given}"
      check s!"{what}: {given}" (got == (s!"{tmp}{want}" : System.FilePath)) s!"{got}"
  same "physical path" Ideil.Rt.IO.physicalPath #[
    ("/tool/Doc.lean", "/tool/Doc.lean"), ("/tool/./Doc.lean", "/tool/Doc.lean"),
    ("/tool/sub/../Doc.lean", "/tool/Doc.lean"), ("//linked//Doc.lean", "/tool/Doc.lean"),
    ("/inner/../Doc.lean", "/tool/Doc.lean"), ("/linked/Alias.lean", "/tool/Doc.lean"),
    ("/linked/New.lean", "/tool/New.lean"), ("/inner/a/b/New.lean", "/tool/sub/a/b/New.lean"),
    ("/dangling", "/dangling")]
  let nul : System.FilePath := s!"{tmp}/tool/Doc.lean\u0000x"
  check "physical path: one that holds a NUL is not cut there"
    ((← Ideil.Rt.IO.physicalPath nul) == nul) ""
  check "physical path: a path below the root that is not there"
    ((← Ideil.Rt.IO.physicalPath "/no-such-folder/A.lean") == "/no-such-folder/A.lean") ""
  let cwd ← IO.currentDir
  check "physical path: a relative path is taken from the current folder"
    ((← Ideil.Rt.IO.physicalPath "lean-toolchain") == (← IO.FS.realPath (cwd / "lean-toolchain")))
    ""
  -- (links stay in the absolute path: the project of a file is found from the path as opened)
  same "absolute path" absolutize #[
    ("/linked/Doc.lean", "/linked/Doc.lean"), ("/./linked/./Doc.lean", "/linked/Doc.lean"),
    ("//linked//Doc.lean/", "/linked/Doc.lean"), ("/linked/sub/../Doc.lean", "/linked/Doc.lean"),
    ("/tool/../Loose.lean", "/Loose.lean"), ("/inner/../Doc.lean", "/tool/Doc.lean"),
    ("/gone/../Loose.lean", "/gone/../Loose.lean"),
    ("/tool/sub.txt/../Doc.lean", "/tool/sub.txt/../Doc.lean")]
  check "absolute path: the root and its parents"
    ((← absolutize "/") == "/" && (← absolutize "/../..") == "/" && (← absolutize "/../a") == "/a")
    s!"{← absolutize "/../a"}"
  check "absolute path: relative, with and without a dot"
    ((← absolutize "A.lean") == cwd / "A.lean" && (← absolutize "./A.lean") == cwd / "A.lean") ""
  -- a file's address does not change when its first save makes it
  let new := tmp / "linked" / "New.lean"
  let before ← pathToUri new
  IO.FS.writeFile new ""
  let after ← pathToUri new
  check "document address: a new file in a linked folder keeps it when its first save makes it"
    (before == after && after == System.Uri.pathToUri (tmp / "tool" / "New.lean"))
    s!"{before} {after}"
  -- the project, also for trust
  let root? (p : String) : IO (Option System.FilePath) :=
    return (← engineWorkspace? s!"{tmp}{p}").map (·.root)
  for p in ["/tool/./Doc.lean", "/tool/sub/../Doc.lean", "/linked/../tool/Doc.lean"] do
    check s!"project: found without dots: {p}" ((← root? p) == some (tmp / "tool"))
      s!"{← root? p}"
  check "project: a file beside it that is named through it is loose"
    ((← root? "/tool/../Loose.lean").isNone && (← root? "/tool/sub/../../Loose.lean").isNone &&
     (← root? "/linked/../Loose.lean").isNone) s!"{← root? "/tool/../Loose.lean"}"
  trusting (tmp / "trust") (tmp / "tool") do
    check "trust: a trusted project is trusted for each spelling of its file"
      (← ["/tool/Doc.lean", "/tool/sub/../Doc.lean", "/linked/Doc.lean", "/linked/Alias.lean"].allM
        fun p => permitted s!"{tmp}{p}") ""
    check "trust: a file beside a trusted project is not trusted by a path through the project"
      (!(← permitted s!"{tmp}/tool/../Loose.lean") && !(← permitted s!"{tmp}/Loose.lean")) ""

/-! ## 2. Projects -/

/-- Equality of workspaces, and trust in one of them. -/
def projects (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let files := #[("Doc.lean", ""), ("Other.lean", "")]
  for p in ["one", "two"] do project (tmp / p) #[("Doc", false)] files
  linkTo "one" (tmp / "link")
  linkTo "one/Doc.lean" (tmp / "Outside.lean")
  linkTo "../one/Doc.lean" (tmp / "two" / "Guest.lean")
  let ws (p : String) : IO (Option Workspace) := engineWorkspace? (tmp / p)
  let one ← ws "one/Doc.lean"
  let link ← ws "link/Doc.lean"
  check "workspaces: a project and a link to it are one, each with its spelling"
    (one.isSome && one == link && one.map (·.root) == some (tmp / "one") &&
     link.map (·.root) == some (tmp / "link")) s!"{repr link}"
  check "workspaces: an equal project in another folder is another one"
    ((← ws "two/Doc.lean") != one) ""
  trusting (tmp / "trust") (tmp / "one") do
    check "trust: in a project it does not cover the project of a link to the same file"
      ((← permitted (tmp / "link" / "Doc.lean")) && !(← permitted (tmp / "two" / "Guest.lean"))) ""
  -- a link to the project that moves
  linkTo "two" (tmp / "link")
  check "workspaces: a link that leads to another folder than before is another project"
    ((← ws "link/Doc.lean") != link && (← ws "link/Doc.lean") == (← ws "two/Doc.lean")) ""
  -- the toolchain counts
  let before ← ws "one/Doc.lean"
  IO.FS.writeFile (tmp / "one" / "lean-toolchain") "leanprover/lean4:v4.35.0\n"
  check "workspaces: another toolchain makes another one"
    ((← ws "one/Doc.lean") != before) ""

/-- Every check. -/
def run (check : Check) : IO Unit := do
  paths check
  projects check

end LeanTests.DocumentIdentity
