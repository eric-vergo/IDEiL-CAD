/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Engines
import Ideil.Project.Tree
import Ideil.Project.Trust
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.Parts
import LeanTests.Support.Permits
import LeanTests.Support.TempDir

/-!
# A document has one identity

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--document-identity`).
The settings that Lake confirms belong to the file that is open, inside the project that Lake was
asked for, whatever spelling of the path names it. The import of the CAD library asks for them, so
these checks open files that import it, in the embedded engine and in the supervised one:

1. **Paths** (`paths`): the one physical path of a file (`Ideil.Rt.IO.physicalPath`) and its URI,
   the absolute path without `.` and `..` (`absolutize`), and the project found from each spelling,
   also for workspace trust.
2. **Projects** (`projects`): when two projects are one (`Workspace`'s `==`), where a setup holds
   (`Engine.SetupScope`, `scopeAt`), what is said of an import there (`confirmImport`), and the way
   of a scope through the options of an engine.
3. **Spellings** (`spellings`, `edited`): one engine is given its file by each spelling, and shows
   it with the file's own options each time. Then an edit during the first import, with exact sizes.
4. **Neighbours** (`neighbours`): one file on disk in two projects and outside both. Each project
   gives it its own options, and the engine of one refuses it as the file of another.
5. **Changes** (`changes`): the settings change, a loose file becomes part of a project, and a link
   to the file or to the project moves, while the file is open. The next import is refused, and a
   new engine shows the file with its new settings.
6. **Kept answers** (`answers`): the answers of Lake that IDEiL keeps for a path do not serve the
   project or the file that a moved link in the path leads to.
7. **Places** (`places`, `placeSizes`): a file of a package that an enclosing project includes. It
   has this project, and its sizes, by each path that leads to the folder of the file: another
   letter case, the other form of an accent, and links to the folder from inside and outside the
   project. The package alone has another dependency, which gives other sizes. A link to the file
   alone belongs to the place where it is.
8. **Trust** (`lentTrust`): a link in a trusted project to a folder of another project does not lend
   it the trust, and a link to a trusted project keeps its trust.

The projects are asked for with the real `lake`. Only those of the last three parts have modules to
build. The checks with an engine run in processes of their own (`LeanTests.Support.runParts`).
-/

namespace LeanTests.DocumentIdentity

open Ideil.Engine Ideil.Project
open LeanTests.Support (Check permit runParts withTempDir)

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

/-- A file that imports `mods`, modules of the CAD library. It has a theorem that needs
`autoImplicit`, and a command whose answer is `6 * n`. -/
def text (n : Nat) (mods : List String := ["CadView.Scene.Basic"]) : String :=
  "\n".intercalate (mods.map ("import " ++ ·)) ++
    s!"\ntheorem free (x : α) : x = x := rfl\n#eval {n} * 6\n"

/-- A file with a block of the sides 2, 3 and `n`. The volume is `6 * n`, and the area is
`12 + 10 * n`. `more` is put at the end of the header. -/
def block (n : Nat) (more : String := "") : String :=
  s!"import CadView\n{more}open LeanKernel Solid\n#cad block (vec 0 0 0) (vec 2 3 {n})\n"

/-! ## Engines -/

/-- The two engines, created as the editor and the engine program create them. -/
def kinds : Array (String × (System.FilePath → IO (Engine × ProjectInfo))) := #[
  ("embedded", fun f => do createEmbedded (← permit .engine) f),
  ("supervised", fun f => do createSupervised (← permit .engine) f (interp := false))]

/-- `act` with a new engine for `file` that Lake is asked for afresh: the answers kept for the
project are dropped first, as the editor drops them for a restart. -/
def withEngine {α : Type} (make : System.FilePath → IO (Engine × ProjectInfo))
    (file : System.FilePath) (act : Engine → ProjectInfo → IO α) : IO α := do
  if let some ws ← engineWorkspace? file then invalidate ws.root
  let (eng, info) ← make file
  try act eng info finally eng.shutdown

/-- The messages of `eng` once it is idle. It throws when the engine is not idle within 120 s, so no
check reads the messages of an elaboration that did not end. -/
def settled (eng : Engine) : IO (Array String) := do
  unless ← eng.waitIdle 120000 do throw (IO.userError "the engine was not idle within 120 s")
  return (← eng.diagnostics).map (·.message.trimAscii.toString)

/-- Whether some message contains `s`. -/
def mentions (ms : Array String) (s : String) : Bool := ms.any fun m => (m.splitOn s).length > 1

/-- The import was refused because the engine has other settings than the file, and nothing else of
the file is shown. -/
def refused (ms : Array String) : Bool :=
  ms.size == 1 && ms.all (·.startsWith Embedded.cadSetupNeeded)

/-- The messages are those of `text n`, elaborated with `autoImplicit` set to `auto`. -/
def shown (ms : Array String) (n : Nat) (auto : Bool) : Bool :=
  ms.contains (toString (6 * n)) && mentions ms "Unknown identifier `α`" != auto &&
    !mentions ms Embedded.cadSetupNeeded

/-- The messages have the exact sizes of `block n`. -/
def measured (ms : Array String) (n : Nat) : Bool :=
  mentions ms s!"volume {6 * n}: exact, not proved" &&
    mentions ms s!"area {12 + 10 * n}: exact, not proved"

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
  -- (links stay in the absolute path: it is the name that the user gave)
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

/-- Equality of workspaces, where a setup holds, and the way of that through the options. -/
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
  -- (the first lookup of a project writes its manifest, which is one of its settings)
  if let some ws := one then
    discard <| computeSearchPath (← permit .engine) ws (tmp / "one" / "Doc.lean")
  let scopeOf (p : String) : IO SetupScope := return (← scopeAt (tmp / p)).1
  let o ← scopeOf "one/Doc.lean"
  let same ← ["one/./Doc.lean", "two/../one/Doc.lean", "link/Doc.lean", "two/../link/Doc.lean",
    "one/Other.lean"].allM fun p => return (← scopeOf p) == o
  check "setup: it holds for the files of its project, whatever spelling opens them"
    (same && (o matches .project ..)) s!"{repr o}"
  check "setup: another project has its own, also for a link to the file, and a loose file has none"
    (#[← scopeOf "two/Doc.lean", ← scopeOf "two/Guest.lean", ← scopeOf "Outside.lean"].all
      (· != o) && (← scopeOf "Outside.lean") == .loose) ""
  -- (the header imports nothing of the project)
  let ask (scope : SetupScope) (p : String) (over? : Option String := none) : IO ImportAnswer := do
    confirmImport (← permit .engine)
      { scope, path := tmp / p, header := { imports := #[{ module := `Init }], isModule := false }
        over? := pure over? }
  for p in ["one/Doc.lean", "link/Doc.lean", "two/../one/Other.lean"] do
    let a ← ask o p
    check s!"import: Lake confirms it in the project of the setup: {p}" (a matches .current _)
      s!"{repr a}"
  for (what, scope, p) in ([("a link to the file in another project", o, "two/Guest.lean"),
      ("a loose link to the file", o, "Outside.lean"),
      ("the file of a project, for the engine of a loose one", .loose, "one/Doc.lean"),
      ("a setup that Lake did not confirm", .unconfirmed "why", "one/Doc.lean")] :
      List (String × SetupScope × String)) do
    let a ← ask scope p
    check s!"import: it needs another setup: {what}" (a matches .moved _) s!"{repr a}"
  check "import: a loose file has no answer of Lake"
    ((← ask .loose "Outside.lean") matches .loose) ""
  let over ← ask o "one/Doc.lean" (some "nobody waits")
  check "import: the question ends when nobody waits for it"
    (over matches .refused "nobody waits") s!"{repr over}"
  trusting (tmp / "trust") (tmp / "one") do
    check "trust: in a project it does not cover the project of a link to the same file"
      ((← permitted (tmp / "link" / "Doc.lean")) && !(← permitted (tmp / "two" / "Guest.lean"))) ""
  -- through the options of a worker
  let through (o : SetupScope) (opts : Lean.LeanOptions := {}) : Option SetupScope :=
    let a : Worker.Args := { options := (Lean.toJson (o.addTo opts)).compress }
    match Worker.parseArgs {} (a.toList.toList.drop 1) with
    | .ok b => SetupScope.of? b.leanOptions.toOptions
    | .error _ => none
  let odd : SetupScope := .project "/a b/\"é/⟨x⟩" 18446744073709551615 true
  let not : SetupScope := .unconfirmed "a line,\n\"another\""
  check "setup: its scope comes back whole from the options of a worker"
    (#[o, odd, .loose, not].all fun o => through o == some o) s!"{repr (through odd)}"
  let forged := SetupScope.loose.addTo {}
  check "setup: a value that a lakefile gives the option is replaced"
    (through not forged == some not && through o forged == some o) ""
  let of (v : Lean.LeanOptionValue) : Option SetupScope :=
    SetupScope.of? (Lean.LeanOptions.mk (({} : Lean.LeanOptions).values.insert SetupScope.key
      v)).toOptions
  check "setup: a value of the option that is not a scope confirms nothing"
    ((#[of "", of "{}", of true].all fun o? => o? matches some (.unconfirmed _)) &&
     SetupScope.of? {} == none) ""
  -- what the project layer says of the file by another spelling
  let file := tmp / "one" / "Doc.lean"
  let info : ProjectInfo := { ws? := one, setup? := some { stamp := ← stampOf (tmp / "one") } }
  check "settings: they are current for each spelling of the file"
    ((← info.settingsWarning? file).isNone &&
     (← info.settingsWarning? (tmp / "link" / "Doc.lean")).isNone)
    s!"{← info.settingsWarning? (tmp / "link" / "Doc.lean")}"
  check "settings: they are not those of an equal project"
    ((← info.settingsWarning? (tmp / "two" / "Doc.lean")) ==
      some s!"the project or its toolchain changed during the check ({ideilToolchain})") ""
  let late := { info with
    checkFile? := some file, check? := some (Task.pure (.ok (info.setup?.getD {}))) }
  check "late answer: it is for the open file, whatever spelling opened it"
    ((← late.lateVerdict? (some file)) == some .same &&
     (← late.lateVerdict? (some (tmp / "link" / "Doc.lean"))) == some .same) ""
  check "late answer: it is for no other file, and not for the file in another project"
    ((← late.lateVerdict? (some (tmp / "one" / "Other.lean"))).isNone &&
     (← late.lateVerdict? (some (tmp / "two" / "Guest.lean"))).isNone &&
     (← late.lateVerdict? (some (tmp / "Outside.lean"))).isNone &&
     (← late.lateVerdict? none).isNone) ""
  -- a link to the project that moves
  linkTo "two" (tmp / "link")
  check "workspaces: a link that leads to another folder than before is another project"
    ((← ws "link/Doc.lean") != link && (← ws "link/Doc.lean") == (← ws "two/Doc.lean")) ""
  -- the toolchain counts
  let before ← ws "one/Doc.lean"
  IO.FS.writeFile (tmp / "one" / "lean-toolchain") "leanprover/lean4:v4.35.0\n"
  check "workspaces: another toolchain makes another one, and ends its setups"
    ((← ws "one/Doc.lean") != before && (← ask o "one/Doc.lean") matches .moved _) ""

/-! ## 3. Spellings -/

/-- The project `tmp/house/tool` with the file `Doc.lean`, and three links: `Alias.lean` to the
file, `tmp/house/linked` to the project, and `tmp/door` to the folder above it. -/
def house (tmp : System.FilePath) : IO Unit := do
  project (tmp / "house" / "tool") #[("Doc", false)] #[("Doc.lean", text 4)]
  linkTo "Doc.lean" (tmp / "house" / "tool" / "Alias.lean")
  linkTo "tool" (tmp / "house" / "linked")
  linkTo "house" (tmp / "door")

/-- Each spelling of one file in one engine. -/
def spellings (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  house tmp
  let house := tmp / "house"
  IO.FS.createDirAll (house / "tool" / "sub")
  -- (relative to the folder of the test program, which stays where it is)
  let up := "../".intercalate ((← IO.FS.realPath ".").components.map fun _ => "")
  let relative : System.FilePath := s!"{up}{(tmp.toString.drop 1).toString}/house/tool/Doc.lean"
  let ways : Array (String × System.FilePath) := #[
    ("the physical path", house / "tool" / "Doc.lean"), ("a relative path", relative),
    ("a dot", s!"{house}/tool/./Doc.lean"), ("two dots", s!"{house}/tool/sub/../Doc.lean"),
    ("a linked folder above the project", tmp / "door" / "tool" / "Doc.lean"),
    ("a linked project", house / "linked" / "Doc.lean"),
    ("both links and two dots", s!"{tmp}/door/tool/../linked/Doc.lean"),
    ("a linked file", house / "tool" / "Alias.lean")]
  for (kind, make) in kinds do
    withEngine make (tmp / "door" / "linked" / "Alias.lean") fun eng _ => do
      for (what, path) in ways do
        eng.openDoc path (text 4)
        let ms ← settled eng
        check s!"{kind}: opened by {what}, the file has its own settings" (shown ms 4 false)
          s!"{ms}"

/-- The text changes before the first import ends, once below the header and once in it. -/
def edited (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  house tmp
  let path : System.FilePath := s!"{tmp}/door/tool/./Doc.lean"
  for (kind, make) in kinds do
    for (what, more) in [("the text", ""), ("the header", "import CadView.Scene.Basic\n")] do
      withEngine make path fun eng info => do
        eng.openDoc path (block 4)
        eng.update 1 (block 5 more)
        let ms ← settled eng
        check s!"{kind}: {what} edited during the first import: the sizes of the new text alone"
          (measured ms 5 && !measured ms 4 && !mentions ms Embedded.cadSetupNeeded) s!"{ms}"
        check s!"{kind}: {what} edited during the first import: the settings are still current"
          ((← info.settingsWarning? path (some eng)).isNone)
          s!"{← info.settingsWarning? path (some eng)}"

/-! ## 4. Neighbours -/

/-- One file on disk that is a document of two projects, and a loose one. -/
def neighbours (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  project (tmp / "strict") #[("Doc", false)] #[("Doc.lean", text 4)]
  project (tmp / "free") #[("Doc", true)]
  linkTo "../strict/Doc.lean" (tmp / "free" / "Doc.lean")
  linkTo "strict/Doc.lean" (tmp / "Doc.lean")
  let docs : Array (String × System.FilePath × Bool) := #[
    ("the strict project", tmp / "strict" / "Doc.lean", false),
    ("the free project", tmp / "free" / "Doc.lean", true),
    ("no project", tmp / "Doc.lean", true)]
  for (kind, make) in kinds do
    for (mine, file, auto) in docs do
      withEngine make file fun eng _ => do
        eng.openDoc file (text 4)
        let ms ← settled eng
        check s!"{kind}: the file in {mine} has the settings of that place" (shown ms 4 auto)
          s!"{ms}"
        for (other, path, _) in docs do
          if other == mine then continue
          eng.openDoc path (text 4)
          let ms ← settled eng
          check s!"{kind}: the engine for {mine} refuses the same file in {other}" (refused ms)
            s!"{ms}"
        eng.openDoc file (text 5)
        let ms ← settled eng
        check s!"{kind}: back in {mine}, the file is shown again" (shown ms 5 auto) s!"{ms}"

/-! ## 5. Changes -/

/-- `change` happens while `file` is open, with `autoImplicit` set to `before`. The next import, for
an edit of the header and for a restart, is refused. A new engine shows the file with `after`. -/
def changing (check : Check) (kind : String) (make : System.FilePath → IO (Engine × ProjectInfo))
    (what : String) (file : System.FilePath) (before after : Bool) (change : IO Unit)
    (warns : Option String := none) : IO Unit := do
  withEngine make file fun eng info => do
    eng.openDoc file (text 4)
    let ms ← settled eng
    check s!"{kind}: {what}: the file has its settings first" (shown ms 4 before) s!"{ms}"
    change
    eng.update 1 (text 5 ["CadView.Scene.Basic", "CadView.Scene.Decode"])
    let ms ← settled eng
    check s!"{kind}: {what}: the next import is refused" (refused ms) s!"{ms}"
    eng.restart
    let ms ← settled eng
    check s!"{kind}: {what}: a restart does not bring the old settings back" (refused ms) s!"{ms}"
    if let some why := warns then
      let w ← info.settingsWarning? file (some eng)
      check s!"{kind}: {what}: the check is not confirmed" (w == some why) s!"{w}"
  withEngine make file fun eng _ => do
    eng.openDoc file (text 5)
    let ms ← settled eng
    check s!"{kind}: {what}: a new engine has the new settings" (shown ms 5 after) s!"{ms}"

/-- What changes while the file is open. -/
def changes (check : Check) : IO Unit := do
  for (kind, make) in kinds do
    withTempDir fun tmp => do
      let root := (← IO.FS.realPath tmp) / "p"
      project root #[("Doc", false)] #[("Doc.lean", text 4)]
      changing check kind make "changed settings" (root / "Doc.lean") false true
        (IO.FS.writeFile (root / "lakefile.toml") (lakefile #[("Doc", true)]))
        (warns := some "the project settings changed during the check")
      changing check kind make "a project that is taken away" (root / "Doc.lean") true true
        (IO.FS.removeFile (root / "lakefile.toml"))
        (warns := some "the project or its toolchain changed during the check (no toolchain)")
      changing check kind make "a loose file that becomes part of a project" (root / "Doc.lean")
        true false (project root #[("Doc", false)])
    withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      project (tmp / "p") #[("Strict", false), ("Free", true)]
        #[("Strict.lean", text 4), ("Free.lean", text 4)]
      linkTo "Strict.lean" (tmp / "p" / "Doc.lean")
      changing check kind make "a link to the file that moves" (tmp / "p" / "Doc.lean") false true
        (linkTo "Free.lean" (tmp / "p" / "Doc.lean"))
    withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      project (tmp / "one") #[("Doc", false)] #[("Doc.lean", text 4)]
      linkTo "one" (tmp / "link")
      -- (the same settings files to the last bit, with their times: only the folder is another)
      let move : IO Unit := do
        IO.FS.createDirAll (tmp / "two")
        for f in ["lakefile.toml", "lean-toolchain", "lake-manifest.json", "Doc.lean"] do
          if ← (tmp / "one" / f).pathExists then
            IO.FS.hardLink (tmp / "one" / f) (tmp / "two" / f)
        linkTo "two" (tmp / "link")
      changing check kind make "a link to the project that moves to an equal one"
        (tmp / "link" / "Doc.lean") false false move
        (warns := some s!"the project or its toolchain changed during the check ({ideilToolchain})")

/-! ## 6. Kept answers -/

/-- An answer of Lake that is kept for a path does not serve the project or the file that a symbolic
link in this path leads to later, also when the settings files are equal with their times. -/
def answers (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  project (tmp / "one") #[("Doc", false), ("Other", false), ("Helper", false)]
    #[("Doc.lean", "import Helper\n"), ("Other.lean", ""), ("Helper.lean", "def one := 1\n")]
  let some ws ← engineWorkspace? (tmp / "one" / "Doc.lean")
    | throw (IO.userError "no workspace found")
  let run (cmd : String) (args : Array String) : IO Unit := do
    let r ← IO.Process.output { cmd, args, cwd := some (tmp / "one") }
    unless r.exitCode == 0 do throw (IO.userError s!"{cmd} {args}: {r.stderr}")
  run (← lakeFor ws).toString #["build", "Helper"]
  linkTo "Doc.lean" (tmp / "one" / "Link.lean")
  run "cp" #["-Rp", (tmp / "one").toString, (tmp / "two").toString]
  linkTo "one" (tmp / "link")
  -- where an engine's setup comes from, and which of the two projects its paths name
  let ask (p : String) : IO (String × Array String) := do
    let some ws ← engineWorkspace? (tmp / p) | throw (IO.userError s!"no workspace for {p}")
    let (r, _) ← startSetup (← permit .engine) ws (tmp / p)
    let paths := r.searchPath ++ r.pathModules.map (·.2)
    return (r.source, #["one", "two"].filter fun q =>
      paths.any fun f => f.toString.startsWith s!"{tmp / q}/")
  let first ← ask "link/Doc.lean"
  check "kept answer: a second engine for the file starts from it"
    (first == ("setup-file", #["one"]) && (← ask "link/Doc.lean") == ("cached", #["one"]))
    s!"{first}"
  linkTo "two" (tmp / "link")
  let other ← ask "link/Other.lean"
  check "kept record: that of a project does not serve the one that a moved link leads to"
    (other.1 == "setup-file" && !other.2.contains "one") s!"{other}"
  let moved ← ask "link/Doc.lean"
  check "kept answer: it does not serve the same file of that project"
    (moved.1 != "cached" && !moved.2.contains "one") s!"{moved}"
  linkTo "two" (tmp / "door")
  invalidate (tmp / "door")
  let fresh ← ask "link/Doc.lean"
  check "kept answers: they are forgotten for each spelling of the project's folder"
    (fresh == ("setup-file", #["two"])) s!"{fresh}"
  discard <| ask "one/Link.lean"
  linkTo "Other.lean" (tmp / "one" / "Link.lean")
  let link ← ask "one/Link.lean"
  check "kept answer: it does not serve another file that a moved link leads to"
    (link.1 != "cached") s!"{link}"

/-! ## 7. Places -/

/-- Two folders with a library `Dimensions` (heights 4 and 5), and a project `outer` that takes the
first and includes the package `outer/inner` by the path `path`. The package itself names the
second folder. `outer/inner/Client.lean` has a block of the sides 2, 3 and the height. -/
def twoHeights (tmp : System.FilePath) (path : String := "inner") : IO Unit := do
  let require (name path : String) := s!"\n[[require]]\nname = \"{name}\"\npath = \"{path}\"\n"
  let make (dir : System.FilePath) (name lib : String) (requires : String) : IO Unit := do
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "lakefile.toml")
      (s!"name = \"{name}\"\n" ++ requires ++ s!"\n[[lean_lib]]\nname = \"{lib}\"\n")
    IO.FS.writeFile (dir / "lean-toolchain") s!"{ideilToolchain}\n"
  for (dir, height) in [("four", 4), ("five", 5)] do
    make (tmp / dir) "dims" "Dimensions" ""
    IO.FS.writeFile (tmp / dir / "Dimensions.lean") s!"def height : Nat := {height}\n"
  make (tmp / "outer") "outer" "Outer" (require "dims" "../four" ++ require "inner" path)
  make (tmp / "outer" / "inner") "inner" "Client" (require "dims" "../../five")
  IO.FS.writeFile (tmp / "outer" / "inner" / "Client.lean")
    "import CadView\nimport Dimensions\nopen LeanKernel Solid\n\
      #cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (height : Rat)))\n"

/-- The links to the package of `twoHeights` and to its project: the name of each way, and the path
of `Client.lean`. `door` leads to the folder that holds all of them. -/
def waysIn (tmp : System.FilePath) : IO (Array (String × System.FilePath)) := do
  linkTo "inner" (tmp / "outer" / "link")
  IO.FS.createDirAll (tmp / "else")
  linkTo "../outer/inner" (tmp / "else" / "link")
  linkTo "../outer" (tmp / "else" / "project")
  linkTo "." (tmp / "door")
  let ways := #[
    ("its own path", tmp / "outer" / "inner"), ("a link in the project", tmp / "outer" / "link"),
    ("a link from outside", tmp / "else" / "link"),
    ("a link to the project", tmp / "else" / "project" / "inner"),
    ("two links", tmp / "else" / "project" / "link"),
    ("a link above the project", tmp / "door" / "outer" / "inner")]
  -- (on a volume that tells letter cases apart, the other case is another folder)
  let other := tmp / "outer" / "INNER"
  let ways := if ← other.pathExists then ways.push ("another letter case", other) else ways
  return ways.map fun (what, dir) => (what, dir / "Client.lean")

/-- The project found for a file of an included package, by each path to its folder. -/
def places (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root? (p : System.FilePath) : IO (Option System.FilePath) :=
    return (← engineWorkspace? p).map (·.realRoot)
  -- the package is named as it lies in the project, and by its full path
  for (how, path) in [("by a relative path", "inner"), ("by its full path",
      (tmp / "outer" / "inner").toString), ("through a link", "link"),
      ("with dots", "./inner/../inner")] do
    twoHeights tmp path
    for (what, file) in ← waysIn tmp do
      check s!"place: a package included {how}, opened by {what}, belongs to the project"
        ((← root? file) == some (tmp / "outer")) s!"{← root? file}"
  -- the spelling of the project's folder is that of the path, when the path goes through it
  let spelled (p : System.FilePath) : IO (Option System.FilePath) :=
    return (← engineWorkspace? p).map (·.root)
  check "place: the project keeps the spelling of a path that goes through it"
    ((← spelled (tmp / "else" / "project" / "link" / "Client.lean")) ==
        some (tmp / "else" / "project") &&
      (← spelled (tmp / "door" / "outer" / "link" / "Client.lean")) ==
        some (tmp / "door" / "outer")) ""
  check "place: the project has its physical path when a link leads into it from outside"
    ((← spelled (tmp / "else" / "link" / "Client.lean")) == some (tmp / "outer")) ""
  -- a package of `.lake/packages`, and a folder of a project without a lakefile of its own
  project (tmp / "outer" / ".lake" / "packages" / "q") #[("Q", false)] #[("Q.lean", "")]
  linkTo "../outer/.lake/packages/q" (tmp / "else" / "q")
  linkTo "outer/.lake" (tmp / "lake")
  for p in ["outer/.lake/packages/q/Q.lean", "else/q/Q.lean", "lake/packages/q/Q.lean"] do
    check s!"place: a fetched package belongs to the project that fetched it: {p}"
      ((← root? (tmp / p)) == some (tmp / "outer")) s!"{← root? (tmp / p)}"
  IO.FS.createDirAll (tmp / "outer" / "deep" / "er")
  linkTo "../outer/deep/er" (tmp / "else" / "er")
  check "place: a folder of a project that is reached by a link belongs to the project"
    ((← root? (tmp / "else" / "er" / "New.lean")) == some (tmp / "outer") &&
      (← Tree.rootOfDir (tmp / "else" / "er")) == tmp / "outer") ""
  -- a folder that a project reaches by a link belongs to the place where the folder is
  IO.FS.createDirAll (tmp / "loose")
  linkTo "../loose" (tmp / "outer" / "loose")
  check "place: a folder outside each project does not become part of one that links to it"
    ((← root? (tmp / "outer" / "loose" / "A.lean")).isNone) ""
  -- a link to one file
  linkTo "../outer/inner/Client.lean" (tmp / "else" / "Client.lean")
  linkTo "../../outer/inner/Client.lean" (tmp / "outer" / "deep" / "Client.lean")
  check "place: a link to the file alone belongs to the place where the link is"
    ((← root? (tmp / "else" / "Client.lean")).isNone &&
      (← root? (tmp / "outer" / "deep" / "Client.lean")) == some (tmp / "outer")) ""
  -- the two forms of an accent: `é` in one character, and `e` with a combining accent
  for (stored, asked) in [("caf\u00e9", "cafe\u0301"), ("cafe\u0301", "caf\u00e9")] do
    let home := tmp / s!"home-{stored.length}"
    twoHeights home stored
    IO.FS.rename (home / "outer" / "inner") (home / "outer" / stored)
    -- (on a volume that tells the two forms apart, the other form is another folder)
    if ← (home / "outer" / asked).pathExists then
      check s!"place: the other form of an accent leads to the same project ({stored.length})"
        ((← root? (home / "outer" / asked / "Client.lean")) == some (home / "outer"))
        s!"{← root? (home / "outer" / asked / "Client.lean")}"
      IO.FS.writeFile (home / "outer" / "lakefile.toml")
        s!"name = \"outer\"\n\n[[require]]\nname = \"inner\"\npath = \"{asked}\"\n"
      check s!"place: so does the other form in the lakefile ({stored.length})"
        ((← root? (home / "outer" / stored / "Client.lean")) == some (home / "outer")) ""
  -- the folders of the settings, by their physical paths
  project (tmp / "p") #[("P", false)]
  project (tmp / "dep") #[("D", false)]
  project (tmp / "else" / "dep") #[("E", false)]
  IO.FS.writeFile (tmp / "p" / "lakefile.toml") <|
    lakefile #[("P", false)] ++ "\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n" ++
      s!"\n[[require]]\nname = \"other\"\npath = \"{tmp / "else" / "dep"}\"\n"
  linkTo "../p" (tmp / "else" / "p")
  let scan ← settingsScan (tmp / "else" / "p")
  let read ← scan.files.filterMapM fun f => do
    if f.stamp.isNone then return none
    return some (← Ideil.Rt.IO.physicalPath f.path)
  check "settings: two package folders whose paths look equal through a link are both looked at"
    (read.contains (tmp / "dep" / "lakefile.toml") &&
      read.contains (tmp / "else" / "dep" / "lakefile.toml")) s!"{read}"
  let roots (p : System.FilePath) : SetupResult := { searchPath := #[p] }
  check "late answer: a folder beside a linked project is the folder that the link leads to"
    ((← judge (roots s!"{tmp}/else/p/../dep") (roots (tmp / "dep"))) == .same &&
      (← judge (roots s!"{tmp}/else/p/../dep") (roots (tmp / "else" / "dep"))) != .same) ""
  -- a request for a project whose link moved since then
  let some ws ← engineWorkspace? (tmp / "else" / "p" / "P.lean")
    | throw (IO.userError "no workspace found")
  let ask := lakeRequestProblem? (← permit .lake) ws (← lakeFor ws)
  let before ← ask
  project (tmp / "p2") #[("P", false)]
  linkTo "../p2" (tmp / "else" / "p")
  check "request to Lake: it does not run in the project that a moved link leads to"
    (before.isNone && (← ask) == some s!"Lake project changed in {tmp / "else" / "p"}")
    s!"{before} {← ask}"

/-- The sizes of the file of the included package in both engines, by the path `first` to its folder
(`waysIn`, from 0) and by every third path after that. -/
def placeSizes (first : Nat) (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  twoHeights tmp (tmp / "outer" / "inner").toString
  let some ws ← engineWorkspace? (tmp / "four" / "Dimensions.lean")
    | throw (IO.userError "no workspace found")
  -- (the project and the package alone each build the dependency that they name)
  for dir in [tmp / "outer", tmp / "outer" / "inner"] do
    let r ← IO.Process.output { cmd := (← lakeFor ws).toString, args := #["build", "Dimensions"],
                                cwd := some dir }
    unless r.exitCode == 0 do throw (IO.userError s!"lake build Dimensions: {r.stderr}")
  for ((what, file), way) in (← waysIn tmp).zipIdx do
    unless way % 3 == first do continue
    for (kind, make) in kinds do
      withEngine make file fun eng _ => do
        eng.openDoc file (← IO.FS.readFile file)
        let ms ← settled eng
        check s!"{kind}: a file of an included package, opened by {what}, has the sizes of its \
            project" (measured ms 4 && !measured ms 5) s!"{ms}"

/-! ## 8. Trust -/

/-- A link to a folder lends no trust, and takes none away. -/
def lentTrust (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let text := "#eval 6 * 7\n"
  project (tmp / "trusted") #[("Mine", false)] #[("Mine.lean", text)]
  project (tmp / "other") #[("Sub", false)]
  IO.FS.createDirAll (tmp / "other" / "sub")
  IO.FS.writeFile (tmp / "other" / "sub" / "Y.lean") text
  IO.FS.createDirAll (tmp / "loose")
  IO.FS.writeFile (tmp / "loose" / "Z.lean") text
  linkTo "../other/sub" (tmp / "trusted" / "out")
  linkTo "../loose" (tmp / "trusted" / "loose")
  linkTo "../trusted" (tmp / "other" / "back")
  trusting (tmp / "store") (tmp / "trusted") do
    for (kind, name) in [(Ideil.UI.EngineKind.embedded, "embedded"), (.supervised, "supervised")] do
      -- what the editor shows of the file, or the reason why no engine runs
      let shows (file : System.FilePath) : IO (Array String) := do
        try
          let (eng, _) ← Ideil.UI.EngineBridge.createEngine {} kind file
          try
            eng.openDoc file text
            settled eng
          finally eng.shutdown
        catch e => return #[toString e]
      let refusal := #[Ideil.UI.Trust.refusal .engine]
      let out ← shows (tmp / "trusted" / "out" / "Y.lean")
      check s!"trust: {name}: a file of another project does not run through a link in a trusted \
          one" (out == refusal) s!"{out}"
      let out ← shows (tmp / "trusted" / "loose" / "Z.lean")
      check s!"trust: {name}: nor does a file of a folder outside each project" (out == refusal)
        s!"{out}"
      let out ← shows (tmp / "other" / "back" / "Mine.lean")
      check s!"trust: {name}: a file of the trusted project runs, also through a link in another"
        (mentions out "42") s!"{out}"
    let asked ← Trust.subjectsOf (tmp / "trusted" / "out" / "Y.lean") true
    check "trust: the question names the project that the folder belongs to"
      (asked.map (fun t => (t.path, t.level)) == #[((tmp / "other").toString, .restricted)])
      s!"{repr asked}"

/-- Every check. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check [
    ("spellings", spellings), ("edited", edited), ("neighbours", neighbours), ("changes", changes),
    ("place sizes 1", placeSizes 0), ("place sizes 2", placeSizes 1),
    ("place sizes 3", placeSizes 2), ("lent trust", lentTrust)]
  paths check
  projects check
  answers check
  places check

end LeanTests.DocumentIdentity
