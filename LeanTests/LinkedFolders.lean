/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadScene
import Ideil.Project.CadWorker
import Ideil.Project.CodeSite
import Ideil.Project.Links
import LeanTests.DocumentIdentity
import LeanTests.KeptEngines
import LeanTests.Support.Parts

/-!
# Links that lead out of a project

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--linked-folders`). A
symbolic link in a project can lead to a file or a folder outside it. The project of the place gives
the settings, and the text comes from the other place:

1. **Subjects** (`subjects`): the places that workspace trust asks about, for a link to a file, to a
   folder and anywhere in the path. A path that no link leads out of its project has one.
2. **Runs** (`runs`): with each choice of trusted places, the files that run in the embedded engine,
   in the supervised one and in the worker of the CAD view.
3. **Moves** (`moves`): a link that leads to another folder while the file is open is asked about
   again, and Stop Trusting of either place ends the work. A build, a blueprint command and the
   generators of a site (`commands`) ask about both places too.
4. **Projects** (`projects`): the project of a folder of sources that two projects link to, of a
   package behind a link, and of a packages folder that is shared.
5. **Sizes** (`sharedSizes`, `packageSizes`, `fetchedSizes`): a `#cad` file in such a place has the
   exact sizes that Lake gives it from that project.
6. **Notes** (`notes`): an import that fails names the link and the project whose settings are used.
7. **Kept engines** (`keptTabs`): the engine kept for such a file is that of the project it was
   opened from, and a server for a project stays while a tab holds such a file.

The projects are asked for with the real `lake`, and the packages of `fetchedSizes` come from
repositories that the test makes. The groups whose embedded engine imports run in processes of their
own (`LeanTests.Support.runParts`).
-/

namespace LeanTests.LinkedFolders

open Ideil.Engine Ideil.Project
open Ideil.UI (EngineKind State TrustSubjectKind)
open LeanTests.Support (Check permit runParts withTempDir)
open LeanTests.DocumentIdentity (kinds linkTo measured mentions permitted project settled twoHeights
  withEngine)

/-! ## Trust and engines -/

/-- `act` while exactly the folders `dirs` are trusted. The records are kept in `store`. -/
def trusting {α : Type} (store : System.FilePath) (dirs : Array System.FilePath) (act : IO α) :
    IO α := do
  let old ← Trust.override.get
  let mut text := ""
  for d in dirs do text := Ideil.UI.TrustStore.add text (← Trust.canonical d)
  IO.FS.writeFile store text
  Trust.override.set (some (.store (some store)))
  try act finally Trust.override.set old

/-- `act` on the messages of a CAD worker for `file`, started as the CAD view starts it: behind the
engine gate of the file. The refusal is the message when no worker runs. -/
def cadShows (file : System.FilePath) : IO (Array String) := do
  let s ← CadWorker.Session.openFor file 0 (← IO.FS.readFile file) none
    (Ideil.UI.EngineBridge.engineGate file)
  try
    match ← s.ensure with
    | .error e => return #[e]
    | .ok r => settled r.eng
  finally s.close

/-- What the editor's engine of `kind` shows of `file`, or the reason why no engine runs. -/
def editorShows (kind : EngineKind) (file : System.FilePath) : IO (Array String) := do
  try
    if let some ws ← engineWorkspace? file then invalidate ws.root
    let (eng, _) ← Ideil.UI.EngineBridge.createEngine {} kind file
    try
      eng.openDoc file (← IO.FS.readFile file)
      settled eng
    finally eng.shutdown
  catch e => return #[toString e]

/-- Each way in which a file runs: its name, and what it shows of the file. -/
def ways : Array (String × (System.FilePath → IO (Array String))) := #[
  ("embedded", editorShows .embedded), ("supervised", editorShows .supervised),
  ("CAD view", cadShows)]

/-- The message of a file that workspace trust refuses. -/
def refusal : Array String := #[Ideil.UI.Trust.refusal .engine]

/-- The project `trusted` beside the project `other` and the folder `loose`, with the links that
lead from one place to another. -/
def neighbours (tmp : System.FilePath) : IO Unit := do
  let text := "#eval 6 * 7\n"
  project (tmp / "trusted") #[("Mine", false)] #[("Mine.lean", text)]
  project (tmp / "other") #[("X", false)] #[("X.lean", text)]
  for d in ["trusted/inside", "other/sub", "loose/deep"] do IO.FS.createDirAll (tmp / d)
  for f in ["trusted/inside/Y.lean", "other/sub/Y.lean", "loose/Z.lean", "loose/deep/W.lean",
      "Top.lean"] do
    IO.FS.writeFile (tmp / f) text
  for (target, link) in [("../other/sub", "trusted/out"), ("../other/X.lean", "trusted/Link.lean"),
      ("../loose", "trusted/loose"), ("../loose/Z.lean", "trusted/One.lean"),
      ("inside", "trusted/in"), ("..", "trusted/up"), ("../trusted", "other/lnk"),
      ("trusted/Mine.lean", "Solo.lean"), (".", "door")] do
    linkTo target (tmp / link)

/-! ## 1. Subjects -/

/-- The places that workspace trust asks about, for each kind of path. -/
def subjects (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  let one (p : String) := #[(tmp / p, TrustSubjectKind.lakeRoot)]
  let mine := one "trusted"
  let loose := mine.push (tmp / "loose", .linkedFolder)
  let cases : Array (String × String × Array (System.FilePath × TrustSubjectKind)) := #[
    ("no link", "trusted/Mine.lean", mine),
    ("a new file in a folder of the project", "trusted/inside/New.lean", mine),
    ("a link above the project", "door/trusted/Mine.lean", one "door/trusted"),
    ("a link inside the project", "trusted/in/Y.lean", mine),
    ("a link to a folder of another project", "trusted/out/Y.lean", one "other"),
    ("a link to a file of another project", "trusted/Link.lean",
      mine.push (tmp / "other", .linkedProject)),
    ("the same through a link above", "door/trusted/Link.lean",
      (one "door/trusted").push (tmp / "other", .linkedProject)),
    ("a link to a folder in no project", "trusted/loose/Z.lean", loose),
    ("a folder below that link", "trusted/loose/deep/W.lean", loose),
    ("a new file behind that link", "trusted/loose/New.lean", loose),
    ("the link itself, opened as a folder", "trusted/loose", loose),
    ("a link to a file in no project", "trusted/One.lean", loose),
    ("a link to the folder that holds the project", "trusted/up/Top.lean",
      mine.push (tmp / "Top.lean", .file)),
    ("a link to the project", "other/lnk/Mine.lean", one "other/lnk"),
    ("a loose link to a file of a project", "Solo.lean", #[(tmp / "Solo.lean", .file)]),
    ("a loose file", "loose/Z.lean", #[(tmp / "loose/Z.lean", .file)])]
  for (what, path, want) in cases do
    let got ← Trust.codeSubjects (tmp / path)
    check s!"trust: the places asked about: {what}" (got == want) s!"{repr got}"
  -- the question names the place that is missing
  trusting (tmp / "store") #[tmp / "trusted"] do
    for (path, kind, place) in [("trusted/Link.lean", TrustSubjectKind.linkedProject, "other"),
        ("trusted/loose/Z.lean", .linkedFolder, "loose"),
        ("trusted/out/Y.lean", .lakeRoot, "other")] do
      let info : Ideil.UI.TrustInfo :=
        { path, subjects := ← Trust.subjectsOf (tmp / path) true }
      check s!"trust: the question for {path} names {place} and not the trusted project"
        (info.restricted.map (fun t => (t.path, t.kind)) == #[((tmp / place).toString, kind)])
        s!"{repr info.subjects}"
    let folder ← Trust.subjectsOf (tmp / "trusted" / "loose") false
    check "trust: a folder behind a link is asked about when it is opened"
      ((folder.filter (·.level == .restricted)).map (·.path) == #[(tmp / "loose").toString])
      s!"{repr folder}"
  -- a package can lie in a subfolder of its repository: the shared folder covers it too
  project (tmp / "packages" / "mono" / "r") #[("R", false)] #[("R.lean", "")]
  IO.FS.createDirAll (tmp / "trusted" / ".lake")
  linkTo "../../packages" (tmp / "trusted" / ".lake" / "packages")
  let got ← Trust.codeSubjects (tmp / "trusted/.lake/packages/mono/r/R.lean")
  check "trust: a package in a subfolder of its repository is in the shared packages folder"
    (got == mine.push (tmp / "packages", .linkedFolder)) s!"{repr got}"

/-! ## 2. Runs -/

/-- A file runs only when the project of the place and the place of its text are both trusted. -/
def runs (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  -- the trusted folders, the files that run, and the files that do not
  let cases : Array (Array String × Array String × Array String) := #[
    (#["trusted"], #["trusted/Mine.lean", "trusted/in/Y.lean", "other/lnk/Mine.lean"],
      #["trusted/out/Y.lean", "trusted/Link.lean", "trusted/loose/Z.lean", "trusted/One.lean",
        "trusted/up/Top.lean"]),
    (#["other"], #["trusted/out/Y.lean"], #["trusted/Link.lean", "other/lnk/Mine.lean"]),
    (#["loose"], #[], #["trusted/loose/Z.lean", "trusted/One.lean"]),
    (#["trusted", "other"], #["trusted/Link.lean", "trusted/out/Y.lean"],
      #["trusted/loose/Z.lean"]),
    (#["trusted", "loose"], #["trusted/loose/deep/W.lean", "trusted/One.lean"],
      #["trusted/Link.lean"])]
  for (dirs, run, held) in cases do
    trusting (tmp / "store") (dirs.map fun (d : String) => tmp / d) do
      for (way, shows) in ways do
        for f in run do
          let ms ← shows (tmp / f)
          check s!"trust: {way}: with {dirs} trusted, {f} runs" (mentions ms "42") s!"{ms}"
        for f in held do
          let ms ← shows (tmp / f)
          check s!"trust: {way}: with {dirs} trusted, {f} does not run" (ms == refusal) s!"{ms}"

/-! ## 3. Moves -/

/-- The error of `act`, or `none`. -/
def errorOf (act : IO Unit) : IO (Option String) := do
  try act; return none catch e => return some (toString e)

/-- A link that moves while the file is open, and Stop Trusting of either place. -/
def moves (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  let store := tmp / "store"
  let refused := some (Ideil.UI.Trust.refusal .engine)
  let link := tmp / "trusted" / "way"
  let file := link / "Y.lean"
  let text ← IO.FS.readFile (tmp / "Top.lean")
  let places := #[tmp / "trusted", tmp / "loose"]
  for (kind, name) in [(EngineKind.embedded, "embedded"), (.supervised, "supervised")] do
    linkTo "inside" link
    trusting store places do
      let (eng, _) ← Ideil.UI.EngineBridge.createEngine {} kind (tmp / "trusted" / "Mine.lean")
      try
        eng.openDoc file text
        let ms ← settled eng
        check s!"trust: {name}: a file behind a link inside the project runs" (mentions ms "42")
          s!"{ms}"
        linkTo "../other/sub" link
        check s!"trust: {name}: no text runs after the link leads to another project"
          ((← errorOf (eng.update 1 text)) == refused && (← errorOf eng.restart) == refused &&
            (← errorOf (eng.refresh 2 text)) == refused) ""
        -- the text that was read there, after the link leads into the project again
        linkTo "inside" link
        let there := tmp / "other" / "sub" / "Y.lean"
        eng.textFrom there
        let update ← errorOf (eng.update 3 text)
        eng.textFrom there
        let refresh ← errorOf (eng.refresh 4 text)
        check s!"trust: {name}: a text read in the other project does not run behind any link"
          (update == refused && refresh == refused) s!"{update} {refresh}"
        eng.textFrom (tmp / "trusted" / "inside" / "Y.lean")
        check s!"trust: {name}: a text that was read again in the project runs"
          (← errorOf (eng.update 5 text)).isNone ""
      finally eng.shutdown
    for (gone, i) in places.zipIdx do
      trusting store places do
        let (eng, _) ← Ideil.UI.EngineBridge.createEngine {} kind (tmp / "trusted/loose/Z.lean")
        try
          eng.openDoc (tmp / "trusted/loose/Z.lean") text
          let before ← errorOf (eng.update 1 text)
          discard <| Trust.revoke gone
          check s!"trust: {name}: no text runs after Stop Trusting of place {i + 1}"
            (before.isNone && (← errorOf (eng.update 2 text)) == refused) s!"{before}"
        finally eng.shutdown
  -- the worker of the CAD view
  let session (f : System.FilePath) : IO CadWorker.Session :=
    CadWorker.Session.openFor f 0 text none (Ideil.UI.EngineBridge.engineGate f)
  linkTo "inside" link
  trusting store places do
    let s ← session file
    try
      let started := (← s.ensure) matches .ok _
      linkTo "../other/sub" link
      s.update 1 text none
      check "trust: CAD view: the worker ends when the link leads to another project"
        (started && (← s.running.get).isNone && (← s.ensure) matches .error _) s!"{started}"
    finally s.close
  for (gone, i) in places.zipIdx do
    trusting store places do
      let s ← session (tmp / "trusted/loose/Z.lean")
      try
        let started := (← s.ensure) matches .ok _
        let kept ← CadWorker.stopRefused
        discard <| Trust.revoke gone
        let ended ← CadWorker.stopRefused
        check s!"trust: CAD view: Stop Trusting of place {i + 1} ends the worker"
          (started && kept == 0 && ended == 1 && (← s.running.get).isNone)
          s!"{started} {kept} {ended}"
      finally s.close

/-- A build, a blueprint command and the generators of a site ask about both places too, for the
file or the folder that they run for. -/
def commands (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  let store := tmp / "store"
  let folder := tmp / "trusted" / "loose"
  let data (dir : System.FilePath) : IO AutoBlueprint.Summary :=
    return (← AutoBlueprint.run dir (cacheDir? := some none)).1
  let off := Ideil.UI.Trust.refusal .blueprint
  trusting store #[tmp / "trusted"] do
    let file := tmp / "trusted" / "Link.lean"
    let s : State := { docs := #[← LeanTests.KeptEngines.load file], tree := { root := folder } }
    let br ← Ideil.UI.EngineBridge.new { kind := .supervised } file
    let hk := Ideil.UI.EngineBridge.hooks br
    let said : IO (Array String) := do
      let some r ← br.sh.build.get | return #[]
      return (← r.snapshot).lines
    try
      hk.onBuild s
      let ms ← said
      check "trust: a build for a file behind a link is refused"
        (mentions ms "Lake builds are off") s!"{ms}"
      hk.onBlueprint s .build
      let ms ← said
      check "trust: a blueprint build for a folder behind a link is refused"
        (mentions ms "blueprint builds are off") s!"{ms}"
    finally hk.onQuit
    check "trust: the blueprint data of a folder behind a link is refused"
      (← data folder).refused ""
    check "trust: a site for a folder behind a link is refused"
      (← CodeSite.generate folder (cache? := some (tmp / "cache"))).refused ""
    check "trust: a migration for a folder behind a link is refused"
      ((← CodeSite.migrate folder false).2 == #[off]) ""
    check "trust: the project itself is not refused"
      (!(← data (tmp / "trusted")).refused &&
        (← CodeSite.migrate (tmp / "trusted") false).2 != #[off]) ""
  trusting store #[tmp / "trusted", tmp / "loose"] do
    check "trust: with both places trusted, the folder behind the link is not refused"
      (!(← data folder).refused && (← CodeSite.migrate folder false).2 != #[off]) ""

/-! ## 4. Projects -/

/-- A project `name` in `dir` that takes the library `dims` of the folder `dims`. -/
def client (dir : System.FilePath) (name dims : String) : IO Unit := do
  project dir #[(name, false)] #[(s!"{name}.lean", "")]
  IO.FS.writeFile (dir / "lakefile.toml") <|
    s!"name = \"{name.toLower}\"\n\n[[require]]\nname = \"dims\"\npath = \"{dims}\"\n" ++
      s!"\n[[lean_lib]]\nname = \"{name}\"\n"

/-- The projects `p` and `p2`, whose folder `Shared` is the folder `shared`. The block of
`Foo.lean` there has the height that the library `Dimensions` gives: 4 for `p` and 5 for `p2`. -/
def shared (tmp : System.FilePath) : IO Unit := do
  twoHeights tmp
  client (tmp / "p") "P" "../four"
  client (tmp / "p2") "PTwo" "../five"
  IO.FS.createDirAll (tmp / "shared")
  IO.FS.writeFile (tmp / "shared" / "Foo.lean")
    (← IO.FS.readFile (tmp / "outer" / "inner" / "Client.lean"))
  for p in ["p", "p2"] do linkTo "../shared" (tmp / p / "Shared")

/-- The project found for a file behind a link, and the settings that count for it. -/
def projects (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  shared tmp
  let at? (p : String) : IO (Option (System.FilePath × System.FilePath)) :=
    return (← engineWorkspace? (tmp / p)).map fun ws => (ws.root, ws.realRoot)
  let belongs (what path root : String) (real : String := root) : IO Unit := do
    let got ← at? path
    check s!"place: {what}: {path}" (got == some (tmp / root, tmp / real)) s!"{got}"
  belongs "a folder in no project belongs to the project that links to it" "p/Shared/Foo.lean" "p"
  belongs "and to another one by that one's link" "p2/Shared/Foo.lean" "p2"
  check "place: by its own path, that folder is in no project"
    ((← at? "shared/Foo.lean").isNone) s!"{← at? "shared/Foo.lean"}"
  linkTo "p" (tmp / "door")
  belongs "a link to the project before it" "door/Shared/Foo.lean" "door" "p"
  -- a folder with a project above it belongs to that one
  project (tmp / "mono") #[("Mono", false)] #[("Mono.lean", "")]
  project (tmp / "mono" / "p") #[("P", false)] #[("P.lean", "")]
  IO.FS.createDirAll (tmp / "mono" / "shared")
  linkTo "../shared" (tmp / "mono" / "p" / "Shared")
  belongs "a folder in a project belongs to it by each path" "mono/p/Shared/Foo.lean" "mono"
  -- a folder that has the name of the project, on a path that a link leaves
  IO.FS.createDirAll (tmp / "else" / "outer")
  linkTo "../../outer/inner" (tmp / "else" / "outer" / "lnk")
  belongs "a folder with the project's name is not the project" "else/outer/lnk/Client.lean" "outer"
  -- a package that the project names through a link
  IO.FS.createDirAll (tmp / "away")
  IO.FS.rename (tmp / "outer" / "inner") (tmp / "away" / "inner")
  linkTo "../away/inner" (tmp / "outer" / "inner")
  belongs "a package behind a link belongs to the project that includes it"
    "outer/inner/Client.lean" "outer"
  belongs "by its own path it stands alone" "away/inner/Client.lean" "away/inner"
  linkTo "../away/inner" (tmp / "p" / "Inner")
  belongs "a project that only links to it does not include it" "p/Inner/Client.lean" "p/Inner"
    "away/inner"
  -- a packages folder that two copies of one project share
  for d in ["main", "wt"] do project (tmp / d) #[("Main", false)] #[("Main.lean", "")]
  project (tmp / "main" / ".lake" / "packages" / "q") #[("Q", false)] #[("Q.lean", "")]
  IO.FS.createDirAll (tmp / "wt" / ".lake")
  linkTo "../../main/.lake/packages" (tmp / "wt" / ".lake" / "packages")
  belongs "a package of the project's own folder" "main/.lake/packages/q/Q.lean" "main"
  belongs "the packages folder of another copy, by a link" "wt/.lake/packages/q/Q.lean" "wt"
  let asked (p : String) : IO (Array (String × TrustSubjectKind)) :=
    return (← Trust.codeSubjects (tmp / p)).map fun (d, k) =>
      ((d.toString.drop (tmp.toString.length + 1)).toString, k)
  check "trust: a package in the project's own folder asks no second question"
    ((← asked "main/.lake/packages/q/Q.lean") == #[("main", .lakeRoot)])
    s!"{repr (← asked "main/.lake/packages/q/Q.lean")}"
  check "trust: a package of another copy asks about that copy too"
    ((← asked "wt/.lake/packages/q/Q.lean") == #[("wt", .lakeRoot), ("main", .linkedProject)])
    s!"{repr (← asked "wt/.lake/packages/q/Q.lean")}"
  check "trust: a package behind a link asks about the package too"
    ((← asked "outer/inner/Client.lean") ==
      #[("outer", .lakeRoot), ("away/inner", .linkedProject)])
    s!"{repr (← asked "outer/inner/Client.lean")}"
  -- the number of the settings, when a link moves to an equal project
  IO.FS.createDirAll (tmp / "copy")
  for f in ["lakefile.toml", "lean-toolchain", "Main.lean"] do
    IO.FS.hardLink (tmp / "main" / f) (tmp / "copy" / f)
  Ideil.Rt.IO.removeAll (tmp / "main" / ".lake")
  linkTo "main" (tmp / "way")
  let token := Ideil.UI.EngineBridge.settingsToken (tmp / "way" / "Main.lean")
  let before ← token
  let again ← token
  linkTo "copy" (tmp / "way")
  check "settings: a link that leads to an equal project gives other settings"
    (before == again && (← token) != before) ""

/-! ## 5. Sizes -/

/-- Builds `Dimensions` with the real Lake in each of `dirs`. -/
def buildDimensions (tmp : System.FilePath) (dirs : List String) : IO Unit := do
  for d in dirs do
    let some ws ← engineWorkspace? (tmp / d / "lakefile.toml")
      | throw (IO.userError s!"no workspace in {d}")
    let r ← IO.Process.output { cmd := (← lakeFor ws).toString, args := #["build", "Dimensions"],
                                cwd := some (tmp / d) }
    unless r.exitCode == 0 do throw (IO.userError s!"lake build Dimensions: {r.stderr}")

/-- The height of the one solid of `file` in the scene that the CAD view gets from its worker, or
the reason why there is no scene. -/
def cadHeight (file : System.FilePath) : IO (Except String Float) := do
  let s ← CadWorker.Session.openFor file 0 (← IO.FS.readFile file) none
    (Ideil.UI.EngineBridge.engineGate file)
  try
    let decl ← match ← s.solids with
      | .ok (_, #[solid]) => pure solid.decl
      | .ok (_, solids) => return .error s!"{solids.size} solids"
      | .error e => return .error e
    match ← s.fetch (.scene decl CadWorker.sceneDivisions) with
    | .error e => return .error e
    | .ok answer => return answer.scene.map fun scene =>
        let box := scene.tightBox
        box.hi.z - box.lo.z
  finally s.close

/-- The block of each file of `files` has its height, in each way in which a file runs: the
engines of the editor state its volume and its area, and the worker of the CAD view draws it. -/
def sizes (check : Check) (tmp : System.FilePath) (what : String) (files : List (String × Nat)) :
    IO Unit := do
  for (name, kind) in [("embedded", EngineKind.embedded), ("supervised", .supervised)] do
    for (f, n) in files do
      let ms ← editorShows kind (tmp / f)
      check s!"{name}: {what}: {f} has the height {n}" (measured ms n && !measured ms (9 - n))
        s!"{ms}"
  for (f, n) in files do
    let height ← cadHeight (tmp / f)
    check s!"CAD view: {what}: {f} has the height {n}"
      (height.toOption.any fun h => (h - n.toFloat).abs < 0.001) s!"{repr height}"

/-- One file on disk that two projects reach, with the dependencies of each. -/
def sharedSizes (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  shared tmp
  buildDimensions tmp ["p", "p2"]
  sizes check tmp "a folder that two projects link to"
    [("p/Shared/Foo.lean", 4), ("p2/Shared/Foo.lean", 5), ("p/Shared/Foo.lean", 4)]

/-- A path dependency that lies outside the project. -/
def packageSizes (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  twoHeights tmp
  IO.FS.createDirAll (tmp / "away")
  IO.FS.rename (tmp / "outer" / "inner") (tmp / "away" / "inner")
  linkTo "../away/inner" (tmp / "outer" / "inner")
  buildDimensions tmp ["outer", "away/inner"]
  sizes check tmp "a package behind a link"
    [("outer/inner/Client.lean", 4), ("away/inner/Client.lean", 5)]

/-- A fetched package `q` whose dependency only the project has, with the packages folder of the
project behind a link. -/
def fetchedSizes (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  twoHeights tmp
  let block ← IO.FS.readFile (tmp / "outer" / "inner" / "Client.lean")
  -- (no fetch leaves the disk, and no file of the user's git counts)
  let env := #[("GIT_ALLOW_PROTOCOL", some "file"), ("GIT_CONFIG_GLOBAL", some "/dev/null"),
    ("GIT_CONFIG_NOSYSTEM", some "1")]
  let run (dir : System.FilePath) (cmd : String) (args : Array String) : IO Unit := do
    let r ← IO.Process.output { cmd, args, cwd := some dir, env }
    unless r.exitCode == 0 do throw (IO.userError s!"{cmd} {args}: {r.stderr}")
  let require (name : String) (dir : System.FilePath) :=
    s!"\n[[require]]\nname = \"{name}\"\ngit = \"{dir}\"\nrev = \"main\"\n"
  let lib (name : String) := s!"\n[[lean_lib]]\nname = \"{name}\"\n"
  project (tmp / "q") #[]
    #[("Q.lean", block), ("Plain.lean", "import Dimensions\n#eval 2 * height\n")]
  IO.FS.writeFile (tmp / "q" / "lakefile.toml")
    ("name = \"q\"\n" ++ require "dims" (tmp / "four") ++ lib "Q")
  for d in ["four", "q"] do
    run (tmp / d) "git" #["init", "-q", "-b", "main", "."]
    run (tmp / d) "git" #["add", "-A"]
    run (tmp / d) "git" #["-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q",
      "-m", "x"]
  project (tmp / "top") #[("Top", false)] #[("Top.lean", "")]
  IO.FS.writeFile (tmp / "top" / "lakefile.toml")
    ("name = \"top\"\n" ++ require "q" (tmp / "q") ++ lib "Top")
  let some ws ← engineWorkspace? (tmp / "top" / "Top.lean")
    | throw (IO.userError "no workspace found")
  run (tmp / "top") (← lakeFor ws).toString #["update"]
  let asked : IO (Array (System.FilePath × TrustSubjectKind)) :=
    Trust.codeSubjects (tmp / "top/.lake/packages/q/Q.lean")
  check "trust: a fetched package in the project's own packages folder asks no second question"
    ((← asked) == #[(tmp / "top", .lakeRoot)]) s!"{repr (← asked)}"
  IO.FS.rename (tmp / "top/.lake/packages") (tmp / "packages")
  linkTo "../../packages" (tmp / "top/.lake/packages")
  buildDimensions tmp ["top"]
  let both := #[(tmp / "top", TrustSubjectKind.lakeRoot), (tmp / "packages", .linkedFolder)]
  check "trust: a shared packages folder is asked about one time for all its packages"
    ((← asked) == both &&
      (← Trust.codeSubjects (tmp / "top/.lake/packages/dims/Dimensions.lean")) == both)
    s!"{repr (← asked)}"
  for (way, shows) in ways do
    let ms ← shows (tmp / "top/.lake/packages/q/Plain.lean")
    check s!"{way}: a file of a package in a linked packages folder has the project's dependencies"
      (ms.size == 1 && mentions ms "8") s!"{ms}"
  sizes check tmp "a linked packages folder" [("top/.lake/packages/q/Q.lean", 4)]
  trusting (tmp / "store") #[tmp / "top"] do
    for (way, shows) in ways do
      let ms ← shows (tmp / "top/.lake/packages/q/Plain.lean")
      check s!"trust: {way}: the project alone does not run a shared packages folder"
        (ms == refusal) s!"{ms}"

/-! ## 6. Notes -/

/-- The note beside an import that fails behind a link. -/
def notes (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  project (tmp / "mono") #[("Mono", false)] #[("Mono.lean", "")]
  project (tmp / "mono" / "p") #[("P", false)] #[("P.lean", "")]
  IO.FS.createDirAll (tmp / "mono" / "shared")
  for (f, t) in [("Foo.lean", "import P\n"), ("Fine.lean", "#eval 6 * 7\n")] do
    IO.FS.writeFile (tmp / "mono" / "shared" / f) t
  linkTo "../shared" (tmp / "mono" / "p" / "Shared")
  linkTo "mono" (tmp / "door")
  let through := tmp / "mono" / "p" / "Shared"
  let note := s!"the path of this file goes through the link {through}, which leads to \
    {tmp / "mono" / "shared"}. The file has the settings of the project {tmp / "mono"}, where that \
    folder lies, and not those of {tmp / "mono" / "p"}. An import finds the modules of \
    {tmp / "mono"} and of its dependencies only"
  check "note: it names the link, where it leads, and the two projects"
    ((← linkNote? (through / "Foo.lean")) == some note) s!"{← linkNote? (through / "Foo.lean")}"
  for p in ["mono/shared/Foo.lean", "door/shared/Foo.lean", "door/p/P.lean", "mono/p/P.lean"] do
    check s!"note: none for {p}" ((← linkNote? (tmp / p)).isNone) s!"{← linkNote? (tmp / p)}"
  let external : String × (System.FilePath → IO (Engine × ProjectInfo)) :=
    ("external", fun f => do createExternal (← permit .engine) f)
  for (kind, make) in kinds.push external do
    let open' (eng : Engine) (f : System.FilePath) : IO (Array String) := do
      eng.openDoc f (← IO.FS.readFile f)
      settled eng
    withEngine make (through / "Foo.lean") fun eng _ => do
      let ms ← open' eng (through / "Foo.lean")
      check s!"{kind}: an import that fails behind a link has the note"
        (mentions ms "unknown module prefix 'P'" && ms.contains note) s!"{ms}"
      let ms ← open' eng (through / "Fine.lean")
      check s!"{kind}: a file whose imports are found has no note" (!ms.contains note) s!"{ms}"
      let ms ← open' eng (tmp / "mono" / "shared" / "Foo.lean")
      check s!"{kind}: the same file by its own path has no note"
        (mentions ms "unknown module prefix 'P'" && !ms.contains note) s!"{ms}"

/-! ## 7. Kept engines -/

open Ideil.UI in
/-- What the editor keeps for the tabs of a file that two projects link to. The engines are
stand-ins, and the log names each one that starts and stops. -/
def keptTabs (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  shared tmp
  let tabs ← #["p/Shared/Foo.lean", "p2/Shared/Foo.lean", "p/P.lean"].mapM
    fun (f : String) => LeanTests.KeptEngines.load (tmp / f)
  let state (docs : Array EditorDoc) : State :=
    { docs, active := 0, cols := 120, rows := 30, tree := { root := tmp } }
  let calls ← IO.mkRef #[]
  let within (kind : EngineKind) (s : State)
      (act : EngineBridge.Bridge → Hooks → IO (Array String) → IO Unit) : IO Unit := do
    let log ← IO.mkRef #[]
    let spawn (_ : EngineKind) (f : System.FilePath) : IO (Engine × ProjectInfo) := do
      let some ws ← engineWorkspace? f | throw (IO.userError "no workspace found")
      let name := ws.root.fileName.getD ""
      log.modify (·.push s!"start {name}")
      let eng := LeanTests.KeptEngines.textEngine calls (← IO.mkRef "") s!"{name}: "
      return ({ eng with shutdown := log.modify (·.push s!"stop {name}") }, { ws? := some ws })
    let br ← EngineBridge.new { kind, checker := .off, spawn? := some spawn } s.doc.path
    let hk := EngineBridge.hooks br
    try
      hk.onOpen s
      act br hk log.get
    finally hk.onQuit
  let seen ← IO.mkRef {}
  -- one engine for each document: the other project's engine for the same file is not used
  let one := state (tabs.extract 0 1)
  -- (with an edit that is not saved, so an engine that is used again would get this text)
  let two := LeanTests.KeptEngines.withText (state (tabs.extract 1 2)) "#eval 6 * 7\n"
  within .supervised one fun br hk log => do
    LeanTests.KeptEngines.pollN hk br one 6 seen
    let roots : IO (Array (Option System.FilePath)) :=
      return (← br.sh.pool.get).members.map (·.state.root)
    calls.set #[]
    hk.onDocSwitched two
    -- (later polls compare the settings of the projects too, so the first one is read by itself)
    LeanTests.KeptEngines.pollN hk br two 1 seen
    let first ← roots
    check "kept engine: a file opened from another project has the engine of that one at once"
      (first == #[some (tmp / "p2")]) s!"{first}"
    LeanTests.KeptEngines.pollN hk br two 12 seen
    let l ← log
    check "kept engine: a file opened from another project does not use the engine of the first"
      (l.filter (·.startsWith "start") == #["start p", "start p2"] && l.contains "stop p" &&
        (← roots) == #[some (tmp / "p2")]) s!"{l}"
    let sent := (← calls.get).filter fun c => !c.contains "parked"
    check "kept engine: the engine of the first project gets no text of a file opened from another"
      (sent == #["p2: openDoc"]) s!"{sent}"
  -- one server for a project: a tab of a file outside the project's folder keeps it
  within .external one fun br hk log => do
    LeanTests.KeptEngines.pollN hk br one 30 seen
    check "kept server: it stays for a tab whose file lies outside the project's folder"
      ((← log) == #["start p"] && (← br.sh.pool.get).size == 1 &&
        (← br.sh.pool.get).members.all (!·.parked)) s!"{← log}"
    let none' := { one with docs := #[] }
    LeanTests.KeptEngines.pollN hk br none' 12 seen
    check "kept server: it stops with that tab" ((← log) == #["start p", "stop p"]) s!"{← log}"

/-- `act` with the scenes of the CAD view's workers in a temporary folder, and not in the cache
folder of `HOME`. -/
def withScenes (act : Check → IO Unit) (check : Check) : IO Unit := withTempDir fun tmp => do
  discard <| IO.ofExcept (← CadWorker.hold (tmp / "cad-scenes"))
  try act check finally CadWorker.closeAll

/-- Every check. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check [
    ("runs", withScenes runs), ("moves", withScenes moves),
    ("shared sizes", withScenes sharedSizes), ("package sizes", withScenes packageSizes),
    ("fetched sizes", withScenes fetchedSizes), ("notes", notes)]
  subjects check
  commands check
  projects check
  keptTabs check

end LeanTests.LinkedFolders
