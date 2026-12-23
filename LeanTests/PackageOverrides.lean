/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadWorker
import LeanTests.DocumentIdentity
import LeanTests.Support.Parts

/-!
# Lake's package overrides

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--package-overrides`).
The file `.lake/package-overrides.json` of a project says where Lake takes a package from, in place
of what the manifest says. Thus it is one of the settings files of the project:

1. **Packages** (`packages`): which folder each package has, from the texts of the manifest and of
   the overrides (`manifestEntries`).
2. **Settings** (`settings`): the file is in the list of the settings files, also when it is not
   there, with the folders that it names (`settingsScan`). When it appears, changes or is removed,
   the number that an engine is created for and the key of the kept answers of Lake move.
3. **Bounds** (`bounds`): a file that is too large, that is not a regular file or that holds no JSON
   object is refused with the reason, and no Lake runs for the project then.
4. **Users** (`users`): the packages that are not downloaded, the folders of the compiled modules,
   and the project of a file in a package that an override moves.
5. **Engines** (`changed`, `notTaken`): the file appears, changes and is removed while a file that
   measures a solid is open, in the embedded engine and in the supervised one. An engine that has
   the old settings does not measure again, and a new one has the new size.
6. **CAD view** (`cadView`): the same for the worker of the view. The scene that is shown is no
   longer current, and the next one has the new size.

The projects of the last two parts have modules to build, with the real `lake`. The checks with an
embedded engine run in processes of their own (`LeanTests.Support.runParts`).
-/

namespace LeanTests.PackageOverrides

open Ideil.Engine Ideil.Project Ideil.UI
open LeanTests.DocumentIdentity (kinds linkTo measured mentions refused settled)
open LeanTests.Support (Check permit runParts withTempDir)

/-! ## Files -/

/-- An entry for the path package `name` in the folder `dir`. -/
def path (name dir : String) : String :=
  s!"\{\"type\": \"path\", \"name\": \"{name}\", \"dir\": \"{dir}\", \"inherited\": false}"

/-- An entry for the Git package `name`. -/
def git (name : String) : String :=
  s!"\{\"type\": \"git\", \"name\": \"{name}\", \"url\": \"https://example.org/{name}\", \
    \"rev\": \"0\", \"inherited\": false}"

/-- The text of a manifest or of package overrides with the entries `entries`. -/
def manifest (entries : List String) : String :=
  "{\"version\": \"1.1.0\", \"packages\": [" ++ ", ".intercalate entries ++ "]}\n"

/-- Writes `text` to the package overrides of the project at `root`. -/
def override (root : System.FilePath) (text : String) : IO Unit := do
  IO.FS.createDirAll (root / ".lake")
  IO.FS.writeFile (overridesFile root) text

/-- A package at `dir` with the libraries `libs` that requires each `(name, path)` of `needs`. -/
def makePackage (dir : System.FilePath) (name : String) (libs : List String)
    (needs : List (String × String) := []) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "lean-toolchain") s!"{ideilToolchain}\n"
  IO.FS.writeFile (dir / "lakefile.toml") <| s!"name = \"{name}\"\n" ++
    String.join (needs.map fun (n, p) => s!"\n[[require]]\nname = \"{n}\"\npath = \"{p}\"\n") ++
    String.join (libs.map fun l => s!"\n[[lean_lib]]\nname = \"{l}\"\n")

/-- The project of the files under `root`, which must have one. -/
def workspace (root : System.FilePath) : IO Workspace := do
  let some ws ← engineWorkspace? (root / "Client.lean")
    | throw (IO.userError s!"no project found in {root}")
  return ws

/-- The file that measures a block of the sides 2, 3 and the height that the package `dims` has. -/
def client : String :=
  "import CadView\nimport Dimensions\nopen LeanKernel Solid\n\
    #cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (height : Rat)))\n"

/-- The project `tmp/p` with the file `Client.lean` (`client`), which takes `dims` from `tmp/four`.
The packages `tmp/four`, `tmp/five` and `tmp/six` have the name `dims` and the height that they are
called after. All of them are built. The value is the path of the file. -/
def heights (tmp : System.FilePath) : IO System.FilePath := do
  let root := tmp / "p"
  makePackage root "p" ["Client"] [("dims", "../four")]
  IO.FS.writeFile (root / "Client.lean") client
  for (dir, height) in [("four", 4), ("five", 5), ("six", 6)] do
    makePackage (tmp / dir) "dims" ["Dimensions"]
    IO.FS.writeFile (tmp / dir / "Dimensions.lean") s!"def height : Nat := {height}\n"
  let lake ← lakeFor (← workspace root)
  -- (the project builds `four`, and writes its manifest)
  for dir in ["p", "five", "six"] do
    let r ← IO.Process.output
      { cmd := lake.toString, args := #["build", "Dimensions"], cwd := some (tmp / dir) }
    unless r.exitCode == 0 do throw (IO.userError s!"lake build Dimensions: {r.stderr}")
  return root / "Client.lean"

/-- What happens to the overrides of the project of `heights`, one after the other: the name, the
change, and the height that the file has then. It has the height 4 before the first. -/
def changes (root : System.FilePath) : List (String × IO Unit × Nat) := [
  ("the overrides appear", override root (manifest [path "dims" "../five"]), 5),
  ("the overrides change", override root (manifest [path "dims" "../six"]), 6),
  ("the overrides are removed", IO.FS.removeFile (overridesFile root), 4)]

/-! ## 1. Packages -/

/-- The folder of each package, from the two texts. -/
def packages (check : Check) : IO Unit := do
  let root : System.FilePath := "/w"
  let texts (m o : String) : List String :=
    (manifestPackageDirs root m o).toList.map (·.toString)
  let dirs (m o : List String) : List String := texts (manifest m) (manifest o)
  let is (what : String) (got want : List String) : IO Unit :=
    check s!"packages: {what}" (got == want) s!"{got}"
  is "without overrides, those of the manifest" (dirs [path "a" "a", git "g"] [])
    ["/w/a", "/w/.lake/packages/g"]
  is "an override takes the place of the entry with its name"
    (dirs [path "a" "a", git "g"] [path "g" "../g"]) ["/w/../g", "/w/a"]
  is "an override with a new name is added" (dirs [path "a" "a"] [git "n"])
    ["/w/.lake/packages/n", "/w/a"]
  is "the last of two overrides with one name counts"
    (dirs [path "a" "a"] [path "a" "x", path "b" "b", path "a" "y"]) ["/w/b", "/w/y"]
  is "a name in quotes is that without them" (dirs [path "a-b" "a"] [path "«a-b»" "b"]) ["/w/b"]
  is "a name of one part with a dot and a name of two parts are two packages"
    (dirs [] [path "a.b" "x", path "«a.b»" "y"]) ["/w/x", "/w/y"]
  is "an entry of the type git is a clone, also when it names a folder"
    (texts (manifest []) (manifest ["{\"type\": \"git\", \"name\": \"g\", \"dir\": \"../x\", \
      \"url\": \"u\", \"rev\": \"0\"}"])) ["/w/.lake/packages/g"]
  check "packages: and Lake fetches it when it is not there"
    ((manifestEntries root (manifest ["{\"type\": \"git\", \"name\": \"g\", \"dir\": \"../x\", \
      \"url\": \"u\", \"rev\": \"0\"}"])).map (·.fetched) == #[true]) ""
  is "a full path stays" (dirs [path "a" "a"] [path "a" "/other/a"]) ["/other/a"]
  let clones (dir : String) (entries : String) : String :=
    s!"\{\"version\": \"1.1.0\", \"packagesDir\": \"{dir}\", \"packages\": [{entries}]}"
  is "the folder of the clones is that of the manifest, not that of the overrides"
    (texts (clones "P" "") (clones "Q" (git "g"))) ["/w/P/g"]
  let copied := "{\"type\": \"path\", \"name\": \"a\", \"dir\": \"../a\", \"copy\": true}"
  check "packages: a path package that Lake copies has the folder of the copy, then its own"
    ((manifestEntries root (manifest []) (manifest [copied])).map (·.dirs.map (·.toString)) ==
      #[#["/w/.lake/packages/a", "/w/../a"]]) ""
  let old := "{\"version\": 6, \"packages\": [{\"path\": {\"name\": \"a\", \"dir\": \"b\"}}, \
    {\"git\": {\"name\": \"g\", \"url\": \"u\", \"rev\": \"0\", \"subDir?\": \"s\"}}]}"
  is "entries in the form of the old versions"
    (texts (manifest [path "a" "a"]) old) ["/w/b", "/w/.lake/packages/g/s"]
  is "overrides count when the manifest does not read"
    (texts "no JSON" (manifest [path "a" "b"])) ["/w/b"]
  is "overrides that do not read name nothing"
    (texts (manifest [path "a" "a"]) "no JSON") ["/w/a"]

/-! ## 2. Settings -/

/-- The list of the settings files, and what moves with the overrides. -/
def settings (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "p"
  makePackage root "p" ["Client"] [("dims", "../four")]
  makePackage (tmp / "four") "dims" ["D"]
  makePackage (tmp / "five") "dims" ["D"] [("deep", "../deep")]
  makePackage (tmp / "deep") "deep" ["E"]
  IO.FS.writeFile (root / "lake-manifest.json") (manifest [path "dims" "../four"])
  let ws ← workspace root
  let file := root / "Client.lean"
  let lists (p : System.FilePath) : IO Bool := do
    let p ← Ideil.Rt.IO.physicalPath p
    (← settingsScan root).files.anyM fun f => return (← Ideil.Rt.IO.physicalPath f.path) == p
  check "settings: the overrides of the project are listed before they are there"
    ((← lists (overridesFile root)) && !(← lists (overridesFile (tmp / "four")))) ""
  let mut token ← EngineBridge.settingsToken file
  let mut stamp ← stampOf root
  for (what, act, height) in changes root do
    putRecord { root, realRoot := ws.realRoot, stamp, leanPath := #["/l/a"], srcPath := #[],
                precompiled := false }
    let kept := (← record? ws).isSome
    act
    let now ← EngineBridge.settingsToken file
    let next ← stampOf root
    check s!"settings: {what}: the number of an engine and the key of the kept answers move"
      (now != token && next != stamp) s!"{token} {now}"
    check s!"settings: {what}: the answers that were kept serve no file"
      (kept && (← record? ws).isNone) s!"kept before: {kept}"
    if height == 5 then
      check "settings: the package in its new folder is looked at, with those that it requires"
        (← [tmp / "five", tmp / "deep"].allM fun d => lists (d / "lakefile.toml")) ""
      IO.FS.writeFile (tmp / "five" / "lean-toolchain") "leanprover/lean4:v4.35.0\n"
      check "settings: so does a change in the new folder"
        ((← EngineBridge.settingsToken file) != now && (← stampOf root) != next) ""
    token ← EngineBridge.settingsToken file
    stamp ← stampOf root
  -- a lakefile with a name of its own
  let own := "{\"type\": \"path\", \"name\": \"dims\", \"dir\": \"../four\", \
    \"configFile\": \"other.lean\"}"
  IO.FS.writeFile (tmp / "four" / "other.lean") "-- one\n"
  override root (manifest [own])
  let before ← stampOf root
  IO.FS.writeFile (tmp / "four" / "other.lean") "-- two\n"
  check "settings: a lakefile that an entry names under another name is one of them"
    ((← lists (tmp / "four" / "other.lean")) && (← stampOf root) != before) ""
  invalidate root

/-! ## 3. Bounds -/

/-- Overrides that IDEiL does not take: the name, how they are made in the project at `root`, and a
part of the reason. -/
def bad (root : System.FilePath) : List (String × IO Unit × String) := [
  ("a file over the limit", override root (manifest [path "dims" "../five"] ++
    String.ofList (List.replicate manifestProbeBytes ' ')), "is over 1 MiB"),
  ("a file that is not JSON", override root "{\"packages\": [", "does not read as JSON"),
  ("a file with too much nesting", override root
    (String.ofList (List.replicate 20000 '[')), "does not read as JSON"),
  ("a file without an object", override root "[]\n", "holds no JSON object"),
  ("a folder", IO.FS.createDirAll (overridesFile root), ""),
  ("a named pipe", do
    IO.FS.createDirAll (root / ".lake")
    discard <| IO.Process.run
      { cmd := "/usr/bin/mkfifo", args := #[(overridesFile root).toString] }, "")]

/-- Removes the overrides of the project at `root`, whatever they are. -/
def clear (root : System.FilePath) : IO Unit := Ideil.Rt.IO.removeAll (overridesFile root)

/-- What IDEiL does with overrides that it does not take, and with a link to some that it takes. -/
def bounds (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "p"
  makePackage root "p" ["Client"] [("dims", "../four")]
  makePackage (tmp / "four") "dims" ["D"]
  makePackage (tmp / "five") "dims" ["D"]
  IO.FS.writeFile (root / "lake-manifest.json") (manifest [path "dims" "../four"])
  let ws ← workspace root
  let problem : IO (Option String) := do
    lakeRequestProblem? (← permit .lake) ws (← lakeFor ws)
  check "bounds: a request to Lake runs without overrides" ((← problem).isNone) s!"{← problem}"
  for (what, make, why) in bad root do
    make
    let p ← problem
    check s!"bounds: {what}: Lake is not asked, with the reason"
      (p.any fun p => p.startsWith
        s!"cannot use Lake's package overrides: {overridesFile root} {why}") s!"{p}"
    check s!"bounds: {what}: the reason is not that a package is missing"
      ((← missingDeps ws).isEmpty) s!"{← missingDeps ws}"
    let scan ← settingsScan root
    check s!"bounds: {what}: it is still one of the settings files"
      (scan.files.any fun f => f.path == overridesFile root && f.stamp.isSome) ""
    clear root
  -- a file of just the limit is taken
  let text := manifest [path "dims" "../five"]
  let blanks := List.replicate (manifestProbeBytes - text.utf8ByteSize) ' '
  override root (text ++ String.ofList blanks)
  check "bounds: a file of 1 MiB is taken"
    ((← problem).isNone && (← packageDirs root) == #[root / "../five"]) s!"{← problem}"
  -- a link that leads to nothing is no file
  clear root
  linkTo "../../gone.json" (overridesFile root)
  check "bounds: a link that leads to nothing is taken for no file, as Lake does it"
    ((← problem).isNone) s!"{← problem}"
  clear root
  override root text
  -- a link: Lake follows it
  IO.FS.rename (overridesFile root) (tmp / "o.json")
  linkTo "../../o.json" (overridesFile root)
  check "bounds: a link to a file is followed, as Lake does it"
    ((← problem).isNone && (← packageDirs root) == #[root / "../five"]) s!"{← problem}"
  let gap? := (← settingsScan root).gap?
  check "bounds: the list of the settings files says that it did not read the link"
    (gap?.any (·.startsWith ".lake/package-overrides.json is a symbolic link")) s!"{gap?}"

/-! ## 4. Users -/

/-- The packages not downloaded, the folders of the compiled modules, and the project of a file. -/
def users (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "p"
  makePackage root "p" ["Client"] [("dims", "../four")]
  makePackage (tmp / "four") "dims" ["D"]
  makePackage (tmp / "five") "dims" ["D"]
  makePackage (root / "in") "in" ["I"]
  IO.FS.writeFile (root / "lake-manifest.json")
    (manifest [path "dims" "../four", git "far", path "in" "in"])
  let ws ← workspace root
  let missing (what : String) (overrides : List String) (want : Array String) : IO Unit := do
    override root (manifest overrides)
    let got ← missingDeps ws
    check s!"not downloaded: {what}" (got == want) s!"{got}"
  missing "a package of the manifest, as without overrides" [] #["far"]
  missing "a package that an override moves to a folder is there" [path "far" "../five"] #[]
  missing "an override with a clone that is not there" [path "far" "../five", git "dims"] #["dims"]
  missing "one for a package that nothing requires has no effect"
    [path "far" "../five", git "stray"] #[]
  missing "Lake reports the folder of a path package that is not there"
    [path "far" "../five", path "dims" "../gone"] #[]
  IO.FS.writeFile (tmp / "five" / "lakefile.toml")
    "name = \"far\"\n\n[[require]]\nname = \"stray\"\ngit = \"https://example.org/stray\"\n"
  missing "one for a package that a moved package requires"
    [path "far" "../five", git "stray"] #["stray"]
  -- the compiled modules
  for d in ["four", "five"] do
    IO.FS.createDirAll (tmp / d / ".lake" / "build" / "lib" / "lean")
  override root (manifest [path "dims" "../five"])
  let dirs ← (← projectLibDirs ws).mapM Ideil.Rt.IO.physicalPath
  check "compiled modules: they are those of the new folder"
    (dirs == #[tmp / "five" / ".lake" / "build" / "lib" / "lean"]) s!"{dirs}"
  -- the project of a file in a package that lies in the folder of the project
  let place : IO (Option System.FilePath) :=
    return (← engineWorkspace? (root / "in" / "I.lean")).map (·.root)
  IO.FS.removeFile (overridesFile root)
  check "place: a package in the project belongs to it" ((← place) == some root) s!"{← place}"
  override root (manifest [path "in" "../else"])
  check "place: it does not when an override moves the package" ((← place) == some (root / "in"))
    s!"{← place}"
  makePackage (root / "new") "new" ["N"]
  override root (manifest [path "new" "./new"])
  let new := (← engineWorkspace? (root / "new" / "N.lean")).map (·.root)
  check "place: a package that an override brings into the project belongs to it"
    (new == some root) s!"{new}"

/-! ## 5. Engines -/

/-- `act` with a new engine that `make` gives for the file `file` of `heights`, and with the
messages of the file. -/
def withNew (make : System.FilePath → IO (Engine × ProjectInfo)) (file : System.FilePath)
    (act : Engine → ProjectInfo → Array String → IO Unit) : IO Unit := do
  let (eng, info) ← make file
  try
    eng.openDoc file client
    act eng info (← settled eng)
  finally eng.shutdown

/-- The change `step` of `changes` (from 0), after those before it, while the file is open: the
overrides appear, change or are removed. The kept answers of Lake are not dropped by the test: they
must not serve. -/
def changed (step : Nat) (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let file ← heights tmp
  let root := tmp / "p"
  let some (what, act, next) := (changes root)[step]? | throw (IO.userError "no such change")
  let before := (changes root).take step
  let h := (before.getLast?.map (·.2.2)).getD 4
  for (kind, make) in kinds do
    for (_, act, _) in before do act
    withNew make file fun eng info ms => do
      check s!"{kind}: before {what}, the file has the height {h}" (measured ms h) s!"{ms}"
      check s!"{kind}: before {what}, the settings are current"
        ((← info.settingsWarning? file (some eng)).isNone) ""
      let token ← EngineBridge.settingsToken file
      act
      check s!"{kind}: {what}: the editor has another number for the file"
        ((← EngineBridge.settingsToken file) != token) ""
      let w ← info.settingsWarning? file (some eng)
      check s!"{kind}: {what}: the check is not confirmed"
        (w == some "the project settings changed during the check") s!"{w}"
      eng.update 1 ("import CadView.Scene.Basic\n" ++ client)
      let ms ← settled eng
      check s!"{kind}: {what}: the engine does not measure again" (refused ms) s!"{ms}"
      eng.restart
      let ms ← settled eng
      check s!"{kind}: {what}: a restart of it does not either" (refused ms) s!"{ms}"
    withNew make file fun _ _ ms =>
      check s!"{kind}: {what}: a new engine has the height {next}"
        (measured ms next && !measured ms h) s!"{ms}"
    -- (the next engine starts from the project without overrides)
    if ← (overridesFile root).pathExists then clear root

/-- Overrides that are not taken, and the file after them. -/
def notTaken (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let file ← heights tmp
  let root := tmp / "p"
  for (kind, make) in kinds do
    for (what, act, why) in (bad root).take 2 do
      act
      withNew make file fun _ _ ms =>
        check s!"{kind}: {what}: no size, and the reason"
          (mentions ms s!"{overridesFile root} {why}" && !mentions ms "volume") s!"{ms}"
      clear root
    withNew make file fun _ _ ms =>
      check s!"{kind}: without them, the file has its height again" (measured ms 4) s!"{ms}"

/-! ## 6. CAD view -/

/-- The same for the worker of the view, which the session replaces by itself. -/
def cadView (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let file ← heights tmp
  let root := tmp / "p"
  -- (the scenes are written here, and not to the cache folder of `HOME`)
  discard <| IO.ofExcept (← CadWorker.hold (tmp / "cad-scenes"))
  let s ← CadWorker.Session.openFor file 0 client none fun _ => permit .engine
  let scene : IO (Except String CadWorker.Answer) := do
    match ← s.solids with
    | .error e => return .error e
    | .ok (_, solids) =>
      let some solid := solids[0]? | return .error "no solid"
      s.fetch (.scene solid.decl CadWorker.sceneDivisions)
  let hasHeight (a : CadWorker.Answer) (h : Nat) : Bool :=
    match a.scene with
    | .ok sc => (sc.box.hi.z - h.toFloat).abs < 1e-6
    | .error _ => false
  try
    let mut height := 4
    for (what, act, next) in changes root do
      let old ← IO.ofExcept (← scene)
      check s!"CAD view: before {what}, the scene has the height {height}"
        (hasHeight old height && (← s.isCurrent old)) ""
      let starts ← s.starts.get
      act
      check s!"CAD view: {what}: the scene that is shown is not current" (!(← s.isCurrent old)) ""
      match ← scene with
      | .error e => check s!"CAD view: {what}: the next scene" false e
      | .ok a =>
        check s!"CAD view: {what}: the next scene has the height {next}, from a new worker"
          (hasHeight a next && (← s.isCurrent a) && (← s.starts.get) > starts) ""
        check s!"CAD view: {what}: the old scene does not become current again"
          (!(← s.isCurrent old)) ""
      height := next
    for (what, act, why) in (bad root).take 2 do
      act
      match ← scene with
      | .ok _ => check s!"CAD view: {what}: no scene" false ""
      | .error e =>
        check s!"CAD view: {what}: no scene, and the reason"
          (mentions #[e] s!"{overridesFile root} {why}") e
      clear root
  finally
    s.close
    CadWorker.closeAll

/-- Every check. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check [
    ("change 1", changed 0), ("change 2", changed 1), ("change 3", changed 2),
    ("not taken", notTaken)]
  packages check
  settings check
  bounds check
  users check
  cadView check

end LeanTests.PackageOverrides
