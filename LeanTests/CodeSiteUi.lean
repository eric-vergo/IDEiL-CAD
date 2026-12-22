/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.TrustPrompt
import Ideil.Project.CodeSite
import LeanTests.BlueprintFolders

/-!
# The generated blueprint site, in the reducer and the shell

Run from `LeanTests/Gui.lean`'s `main` (`ideil-gui-test`):

1. **The model**: generating is a blueprint run (it reads the project's environment), serving a
   site; both are refused in restricted mode with an answer; the check runs nothing.
2. **The data**: the auto-blueprint's entries in the verso-blueprint fork's input format, the
   written names without a tag-like sequence (a property over pseudo-random names); a challenge
   that was not built is passed to the generator with the reason (`--challenge-not-built`).
3. **The shell's helpers**: a Verso blueprint is a generator file or `VersoBlueprint` in the
   manifest, not a `blueprint/` folder alone; the freshness record: fresh, stale when the stats
   page's files change, the built modules do, a file the statements were read from or the
   generator does, missing with no site or with a record of the earlier format; a path package
   inside a workspace has the workspace's site (one root, one cache folder, its keys and inputs);
   one generation at a time per project (the lock in its cache folder names its holder; one left
   by a process that ended is free at once).
4. **The reducer**: Blueprint: Open on a project without a Verso blueprint looks for a generated
   site, generates one, serves and opens it; a generated site is shown at once and generated
   again when stale (only while shown), its pages get the banner meanwhile, and the tabs reload
   when that ends; a Rebuild (force) during a generation runs forced after it, also after a
   failure; a Lake build's end asks for a check, and so does a saved file of the project that is
   not a Lean file or is the Comparator challenge's source (debounced); a generation that waits
   for another one says for whom, is asked
   again, and Build: Cancel stops the wait;
   Build and Rebuild (force) generate; Reveal finds the node; a Verso blueprint keeps its own
   path; a detected folder that is not a Verso blueprint gets the generated site; restricted mode
   opens the trust prompt and **Trust** runs the open; the shell's refusal leads to the prompt.
5. **The shell's jobs** (`runJob`, the real trust store): refused in a restricted folder with
   their answers; the check of a folder without a build answers that there is no site.
6. **Blueprint folders** (`LeanTests.BlueprintFolders`): Verso and LaTeX blueprints told apart,
   the LaTeX one named in the Blueprint commands, failed runs that quote their error line.
-/

namespace LeanTests.CodeSiteUi

open LeanTests.Support (Check withTempDir evs cmd hasJob keys)
open LeanTests.TrustPrompt (base answered pressButton runJobs)
open Ideil.UI
open Lean

/-- A trusted workspace `/w/proj` without a Verso blueprint (trust off: everything runs). -/
def plain : State := base false

/-- A stale reason of the tests: a module built again. -/
def rebuiltX : Option SiteStale := some (.rebuilt "x")

/-- The words of `Ideil.Project.CodeSite.check`'s answer (`SiteStale.text`). -/
def checkText (root : System.FilePath) (folder? : Option System.FilePath := none)
    (gen? : Option Ideil.Project.SiteGenerator.Generator := none) : IO (Option String) :=
  return (← Ideil.Project.CodeSite.check root folder? gen?).map (·.text)

/-- `s` after the shell answered that `/w/proj` has a generated site at `dir` (stale or not). -/
def checked (s : State) (dir? : Option System.FilePath) (stale? : Option SiteStale := none)
    (verso := false) : State × Array Cmd :=
  evs s [.app (.codeSiteChecked "/w/proj" verso dir? stale?)]

/-- The generated site's pages in these tests. -/
def siteDir : System.FilePath := "/cache/autobp/0123/site/html-multi"

/-- The generated site served and shown in a web tab. -/
def shown : State :=
  let (s, _) := cmd plain .blueprintOpen
  let (s, _) := checked s (some siteDir)
  let (s, _) := evs s [.app (.siteServed siteDir (some "http://127.0.0.1:8200/") "")]
  s

private def model (check : Check) : IO Unit := do
  let gen : AppJob := .codeSite "/w/proj" false
  let srv : AppJob := .serveCodeSite "/w/proj" siteDir
  let chk : AppJob := .codeSiteCheck "/w/proj"
  check "codesite jobs: generating is a blueprint run, serving a site; refused with answers"
    (gen.effect == .blueprint && srv.effect == .site && chk.effect == .inProcess &&
      !allowed .restricted (.io gen) && !allowed .restricted (.io srv) &&
      allowed .restricted (.io chk) &&
      gen.refusedAnswer ==
        some (.codeSiteDone "/w/proj" false true (Trust.refusal .blueprint) none) &&
      srv.refusedAnswer == some (.siteServed siteDir none (Trust.refusal .site))) ""

private def data (check : Check) : IO Unit := do
  let node : Ideil.Project.AutoBlueprintCore.Node := {
    name := `A.t, display := `A.t, kind := "theorem", signature := "theorem A.t : True"
    status := "proved", axioms := #[{ name := `propext, «class» := "standard" }]
    uses := #[{ name := `A.d, kind := "statement" }] }
  let e : Ideil.Project.AutoBlueprint.Entry := {
    key := "k", module := `A, package := "", source := "A.lean",
    data := { module := `A, nodes := #[node] }, refs := #[] }
  let s : Ideil.Project.AutoBlueprint.Summary := {
    ok := true, message := "", root := "/w/proj", unbuilt := #[`B], skipped := #[(`C, "twin")] }
  let j := Ideil.Project.CodeSite.dataJson "leanprover/lean4:v4.36.0" s #[e]
  let decl := (j.getObjValD "modules").getArrVal? 0 |>.toOption |>.map
    (fun m => ((m.getObjValD "declarations").getArrVal? 0).toOption.getD .null) |>.getD .null
  check "codesite data: the fork's format, a module's declarations, axioms as names"
    ((j.getObjValAs? String "format").toOption == some "verso-blueprint-code-1" &&
      (decl.getObjValAs? String "signature").toOption == some "theorem A.t : True" &&
      (decl.getObjValAs? (Array String) "axioms").toOption == some #["propext"] &&
      (j.getObjValAs? (Array String) "unbuilt").toOption == some #["B"] &&
      (((j.getObjValD "skipped").getArrVal? 0).toOption.bind
        (·.getObjValAs? String "reason" |>.toOption)) == some "twin") j.compress
  -- the source excerpts' highlighting: occurrences per declaration, each constant's hover once
  let occ : Ideil.Project.AutoBlueprintCore.Occurrence :=
    { range := ⟨⟨0, 10⟩, ⟨0, 14⟩⟩, name := `True }
  let hov : Ideil.Project.AutoBlueprintCore.Hover :=
    { name := `True, signature := "True : Prop", doc := some "The true proposition." }
  let e1 := { e with data := { module := `A, nodes := #[{ node with occurrences := #[occ] }],
                                hovers := #[hov] } }
  let e2 := { e with module := `A2, data := { module := `A2, nodes := #[], hovers := #[hov] } }
  let j2 := Ideil.Project.CodeSite.dataJson "leanprover/lean4:v4.36.0" s #[e1, e2]
  let decl2 := (j2.getObjValD "modules").getArrVal? 0 |>.toOption |>.map
    (fun m => ((m.getObjValD "declarations").getArrVal? 0).toOption.getD .null) |>.getD .null
  let hovers := (j2.getObjValAs? (Array Json) "hovers").toOption.getD #[]
  check "codesite data: each declaration's occurrences, the hovers once for the project"
    (hovers.size == 1 &&
      (hovers[0]!.getObjValAs? String "signature").toOption == some "True : Prop" &&
      ((decl2.getObjValAs? (Array Json) "occurrences").toOption.map (·.size)) == some 1 &&
      (((decl2.getObjValD "occurrences").getArrVal? 0).toOption.bind
        (·.getObjValAs? String "name" |>.toOption)) == some "True") j2.compress

/-- Every declaration of the data carries its status, a proved one too: the generator reads a
declaration without one as unverified, never as proved. -/
private def statusAlways (check : Check) : IO Unit := do
  let mk (n : Lean.Name) (st : String) : Ideil.Project.AutoBlueprintCore.Node :=
    { name := n, display := n, kind := "theorem", status := st }
  let e : Ideil.Project.AutoBlueprint.Entry := {
    key := "k", module := `A, package := "", source := "A.lean",
    data := { module := `A, nodes := #[mk `A.p "proved", mk `A.s "sorry-here"] }, refs := #[] }
  let s : Ideil.Project.AutoBlueprint.Summary := { ok := true, message := "", root := "/w/proj" }
  let j := Ideil.Project.CodeSite.dataJson "leanprover/lean4:v4.36.0" s #[e]
  let decls := ((j.getObjValD "modules").getArrVal? 0 |>.toOption |>.bind
    fun m => (m.getObjValAs? (Array Json) "declarations").toOption).getD #[]
  let statuses := decls.map fun d => (d.getObjValAs? String "status").toOption
  check "codesite data: every declaration carries its status, a proved one too"
    (statuses == #[some "proved", some "sorry-here"]) s!"{statuses}"

/-- A site without a record, or one another generator wrote, is not served while it is generated
again: its words and marks come from a generator whose rules for "proved" may be another's. Any
other stale site is served with the regenerating banner. -/
private def unserved (check : Check) : IO Unit := do
  let (s, _) := cmd plain .blueprintOpen
  let serves (cs : Array Cmd) := hasJob cs (· matches .serveCodeSite ..)
  let gens (cs : Array Cmd) := hasJob cs (· matches .codeSite ..)
  let (_, gen) := checked s (some siteDir) (some .generatorChanged)
  let (_, none') := checked s (some siteDir) (some .noRecord)
  let (_, rebuilt) := checked s (some siteDir) (some (.rebuilt "A"))
  -- decided by the reason's constructor: the same words under another reason are served
  let (_, failedLikeGen) :=
    checked s (some siteDir) (some (.checkFailed "the site generator changed"))
  check "codesite open: a site of another generator, or without a record, waits for its generation"
    (!serves gen && gens gen && !serves none' && gens none' && serves rebuilt && gens rebuilt &&
      SiteStale.generatorChanged.unserved && SiteStale.noRecord.unserved &&
      !(SiteStale.rebuilt "A").unserved && serves failedLikeGen) ""

/-- Whether `s` holds `<` followed by an ASCII letter, `/` or `!` (a tag-like sequence). -/
def tagLike (s : String) : Bool :=
  let cs := s.toList.toArray
  (List.range cs.size).any fun i =>
    cs[i]! == '<' && match cs[i + 1]? with
      | some c => c.isAlpha || c == '/' || c == '!'
      | none => false

/-- The written names in the generator's input never hold a tag-like sequence, whatever the
declaration's name (a property over pseudo-random names of `<`, letters, `/`, `!` and other
characters, as components of `«…»` names); the data's `name` stays the declaration's own. -/
private def shownNames (check : Check) : IO Unit := do
  let alphabet := "<</!aZ.x «»".toList.toArray
  let mut seed : Nat := 7
  let mut bad : Array String := #[]
  let mut same := true
  for _ in [0:2000] do
    let mut parts : Array String := #[]
    for _ in [0:3] do
      let mut t := ""
      for _ in [0:6] do
        seed := (seed * 1103515245 + 12345) % 2147483648
        t := t.push alphabet[(seed / 65536) % alphabet.size]!
      parts := parts.push t
    let n : Lean.Name := parts.foldl (fun acc p => .str acc p) .anonymous
    let node : Ideil.Project.AutoBlueprintCore.Node :=
      { name := n, display := n, kind := "def", status := "proved" }
    let e : Ideil.Project.AutoBlueprint.Entry := {
      key := "k", module := `A, package := "", source := "A.lean",
      data := { module := `A, nodes := #[node] }, refs := #[] }
    let j := Ideil.Project.CodeSite.dataJson "t" { ok := true, message := "", root := "/w" } #[e]
    let decl := ((j.getObjValD "modules").getArrVal? 0).toOption.bind
      (fun m => ((m.getObjValD "declarations").getArrVal? 0).toOption) |>.getD .null
    let shown := (decl.getObjValAs? String "display").toOption.getD ""
    if tagLike shown then bad := bad.push shown
    if (decl.getObjValAs? String "name").toOption != some (toString n) then same := false
  let plain := Ideil.Project.CodeSite.shownName `Comparator.Challenge.rho
  check "codesite data: no written name holds a tag-like sequence; the name stays its own"
    (bad.isEmpty && same && plain == `Comparator.Challenge.rho &&
      Ideil.Project.CodeSite.shownName (.str .anonymous "a<b") == .str .anonymous "a<\u2060b")
    s!"{bad.extract 0 5}"

private def notCompared (check : Check) : IO Unit := do
  let args (c : Ideil.Project.CodeSite.Comparison) :=
    Ideil.Project.CodeSite.generatorArgs "/p" "/p/d.json" "/o" c
  let base :=
    #["code-site", "--data", "/p/d.json", "--root", "/p", "--output", "/o", "--reproducible"]
  check "codesite headline not compared: the generator is told why, or to leave it out"
    (args .compare == base &&
      args (.notBuilt "Comparator.Challenge: lake build failed: <x> & y") ==
        base ++ #["--challenge-not-built", "Comparator.Challenge: lake build failed: <x> & y"] &&
      args .off == base.push "--no-comparator") ""

private def helpers (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let mk (d : String) : IO System.FilePath := do IO.FS.createDirAll (tmp / d); pure (tmp / d)
  let gen ← mk "gen"
  IO.FS.writeFile (gen / "BlueprintMain.lean") "def main : IO Unit := pure ()\n"
  let man ← mk "man"
  IO.FS.writeFile (man / "lake-manifest.json") "{\"packages\": [{\"name\": \"VersoBlueprint\"}]}"
  let latex ← mk "latex"
  IO.FS.createDirAll (latex / "blueprint" / "src")
  IO.FS.writeFile (latex / "blueprint" / "src" / "web.tex") "\\lean{A.t}\n"
  IO.FS.writeFile (latex / "lake-manifest.json") "{\"packages\": []}"
  check "codesite: a Verso blueprint is a generator file or the manifest's VersoBlueprint"
    ((← Ideil.Project.CodeSite.versoBlueprint gen) && (← Ideil.Project.CodeSite.versoBlueprint man)
      && !(← Ideil.Project.CodeSite.versoBlueprint latex)) ""
  -- freshness against the record
  let root ← mk "proj"
  IO.FS.writeFile (root / "README.md") "# Demo\n"
  IO.FS.writeFile (root / "A.lean") "theorem t : True := trivial\n"
  let folder := tmp / "cache"
  let none1 ← checkText root (some folder)
  let site := Ideil.Project.CodeSite.siteDir folder
  IO.FS.createDirAll site
  IO.FS.writeFile (site / "index.html") "<html></html>"
  let generator ← Ideil.Project.CodeSite.currentGenerator root
  let rec_ : Ideil.Project.CodeSite.Record :=
    { keys := #[], inputs := ← Ideil.Project.CodeSite.inputsOf root, generator }
  IO.FS.writeFile (folder / "site.json") (toJson rec_).compress
  let fresh ← checkText root (some folder)
  IO.sleep 20
  IO.FS.writeFile (root / "README.md") "# Demo, described\n"
  let readme ← checkText root (some folder)
  let rec2 : Ideil.Project.CodeSite.Record :=
    { keys := #[("A", "k")], inputs := ← Ideil.Project.CodeSite.inputsOf root, generator }
  IO.FS.writeFile (folder / "site.json") (toJson rec2).compress
  let mods ← checkText root (some folder)
  check "codesite check: no site, fresh, the stats page's files, the built modules"
    (none1 == some "not generated yet" && fresh == none &&
      readme == some "the README, licence or Lean files changed" &&
      mods == some "the built modules changed" &&
      (← Ideil.Project.CodeSite.existing? root (some folder)) == some site)
    s!"{none1} {fresh} {readme} {mods}"
  -- the statements' sources and the generator: a TeX statement edited, a Verso blueprint built
  -- since, another generator; a record of the earlier format
  let tex := root / "content.tex"
  IO.FS.writeFile tex "\\lean{t} old\n"
  let manifest := root / "blueprint-manifest.json"
  let stamps (ps : Array System.FilePath) : IO (Array (String × String)) :=
    ps.mapM fun p => return (p.toString, ← Ideil.Project.CodeSite.stampOf p)
  let rec3 : Ideil.Project.CodeSite.Record :=
    { keys := #[], inputs := ← Ideil.Project.CodeSite.inputsOf root, generator,
      statements := ← stamps #[tex, manifest] }
  IO.FS.writeFile (folder / "site.json") (toJson rec3).compress
  let fresh3 ← checkText root (some folder)
  IO.sleep 20
  IO.FS.writeFile tex "\\lean{t} new\n"
  let texEdit ← checkText root (some folder)
  let rec4 := { rec3 with statements := ← stamps #[tex, manifest] }
  IO.FS.writeFile (folder / "site.json") (toJson rec4).compress
  IO.FS.writeFile manifest "{}"
  let built ← checkText root (some folder)
  let rec5 := { rec4 with statements := ← stamps #[tex, manifest] }
  IO.FS.writeFile (folder / "site.json") (toJson rec5).compress
  let other : Ideil.Project.SiteGenerator.Generator := { cmd := root / "vbp", origin := .project }
  let gen ← checkText root (some folder) (gen? := some other)
  IO.FS.writeFile (folder / "site.json")
    ((toJson rec5).compress.replace Ideil.Project.CodeSite.recordTag "ideil-code-site-1")
  let oldTag ← checkText root (some folder)
  check "codesite check: the statements' sources and the generator; an older record"
    (fresh3 == none &&
      texEdit == some "the informal statements' source changed: content.tex" &&
      built == some "the informal statements' source changed: blueprint-manifest.json" &&
      gen == some "the site generator changed" &&
      oldTag == some "no record of the last generation")
    s!"{fresh3} {texEdit} {built} {gen} {oldTag}"

/-- Fake build output for module `m` of the package at `pkg` (what `AutoBlueprint.keysOf` reads):
an `.olean` and an `.ilean`, each with its `.hash` file, that of the `.olean` holding `key`. -/
private def fakeBuilt (pkg : System.FilePath) (m key : String) : IO Unit := do
  let lib := pkg / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll lib
  IO.FS.writeFile (lib / s!"{m}.ilean") ("{\"decls\":{},\"directImports\":[[\"Init\"," ++
    s!"false,false,false]],\"module\":\"{m}\",\"references\":" ++ "{},\"version\":5}")
  IO.FS.writeFile (lib / s!"{m}.olean") ""
  IO.FS.writeFile (lib / s!"{m}.olean.hash") key
  IO.FS.writeFile (lib / s!"{m}.ilean.hash") "0"

/-- A folder that is a path package inside a workspace (a copy of `tests/fixtures/nestedpkg`,
opened at `Sub/`): its generated site is the workspace's, written, found and checked under one
cache folder and one set of keys and inputs. -/
private def nested (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "nest"
  let o ← IO.Process.output
    { cmd := "cp", args := #["-R", "tests/fixtures/nestedpkg/.", root.toString] }
  if o.exitCode != 0 then throw (IO.userError s!"cp: {o.stderr}")
  let sub := root / "Sub"
  fakeBuilt root "Root" "1"
  fakeBuilt sub "Sub" "2"
  let cache := tmp / "cache"
  let pr ← Ideil.Project.AutoBlueprint.projectRoot sub
  let fSub ← Ideil.Project.CodeSite.folderIn cache sub
  let fRoot ← Ideil.Project.CodeSite.folderIn cache root
  check "codesite nested package: one project root and one cache folder for both folders"
    (pr == root && fSub == fRoot) s!"{pr} {fSub} {fRoot}"
  -- the record a generation of the workspace writes (its keys and inputs), its site
  let site := Ideil.Project.CodeSite.siteDir fRoot
  IO.FS.createDirAll site
  IO.FS.writeFile (site / "index.html") "<html></html>"
  let rec_ : Ideil.Project.CodeSite.Record :=
    { keys := ← Ideil.Project.CodeSite.keysOf root,
      inputs := ← Ideil.Project.CodeSite.inputsOf root,
      generator := ← Ideil.Project.CodeSite.currentGenerator root }
  IO.FS.writeFile (fRoot / "site.json") (toJson rec_).compress
  let fresh ← checkText sub (some fSub)
  fakeBuilt root "Root" "3"
  let stale ← checkText sub (some fSub)
  check "codesite nested package: fresh from the path package, stale once the workspace rebuilds"
    (fresh == none && stale == some "rebuilt: Root" && rec_.keys.size == 2)
    s!"{fresh} {stale} {rec_.keys}"
  -- a module without a hash cannot be compared: the site is not taken for a current one
  IO.FS.removeFile (root / ".lake" / "build" / "lib" / "lean" / "Root.ilean.hash")
  let unknown ← checkText sub (some fSub)
  IO.FS.writeFile (fRoot / "site.json")
    (toJson { rec_ with keys := ← Ideil.Project.CodeSite.keysOf root }).compress
  let still ← checkText sub (some fSub)
  check "codesite nested package: stale while a module has no build hash, also in its record"
    (unknown == some "build record incomplete: Root" && still == unknown)
    s!"{unknown} {still}"

/-- One generation at a time per project: the lock is taken and given back, its holder named
while it is held; a lock left by a generation whose process ended is taken at once; a lock a
running generation holds makes the next one wait and give up, or answer at once naming the holder;
two at once never overlap. -/
private def lock (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let folder := tmp / "proj-cache"
  let ownerFile := folder / Ideil.Project.CodeSite.ownerName
  let ran ← IO.mkRef 0
  let named ← IO.mkRef (none : Option Ideil.Project.CodeSite.Owner)
  let act : IO Ideil.Project.CodeSite.Result := do
    ran.modify (· + 1)
    named.set (← Ideil.Project.CodeSite.ownerOf? folder)
    return { ok := true, message := "done" }
  let me ← Ideil.Project.CodeSite.selfOwner
  let r1 ← Ideil.Project.CodeSite.withGenerationLock folder act (some 400)
  check "codesite generation lock: taken, its holder named, given back"
    (r1.ok && (← named.get) == some me && !me.started.isEmpty && !(← ownerFile.pathExists))
    s!"{repr (← named.get)} {repr me}"
  -- left by a generation whose process ended: the file names a process that no longer runs
  let gone ← IO.Process.spawn { cmd := "/usr/bin/true" }
  let gonePid := gone.pid.toNat
  discard <| gone.wait
  let dead : Ideil.Project.CodeSite.Owner :=
    { pid := gonePid, started := "Thu Jan  1 00:00:00 2026", program := "ideil-engine" }
  IO.FS.writeFile ownerFile (toJson dead).compress
  let told ← IO.mkRef false
  let (r2, took) ← LeanTests.Support.timeOf <|
    Ideil.Project.CodeSite.withGenerationLock folder act (some 60000)
      (onBusy := fun _ => do told.set true; pure true)
  check "codesite generation lock: one left by a process that ended is taken without waiting"
    (r2.ok && !(← told.get) && !(← dead.alive) && (← me.alive)) ""
  LeanTests.Support.loadBoundTime check
    "codesite generation lock: one left by a process that ended is taken at once (within 2 s)"
    took (.ofMs 2000) (strict := true)
  -- held by a running generation (another open of the lock file, as another process has)
  let h ← IO.FS.Handle.mk (folder / Ideil.Project.CodeSite.lockName) .append
  let held ← h.tryLock
  let other : Ideil.Project.CodeSite.Owner := { me with program := "other-window" }
  IO.FS.writeFile ownerFile (toJson other).compress
  let r3 ← Ideil.Project.CodeSite.withGenerationLock folder act (some 400)
  let seen ← IO.mkRef (none : Option Ideil.Project.CodeSite.Owner)
  let (r4, quick) ← LeanTests.Support.timeOf <|
    Ideil.Project.CodeSite.withGenerationLock folder act (some 60000)
      (onBusy := fun o => do seen.set o; pure false)
  h.unlock
  let r5 ← Ideil.Project.CodeSite.withGenerationLock folder act (some 400)
  check "codesite generation lock: held by a running generation, waits and gives up, or answers"
    (held && !r3.ok && (r3.message.splitOn "still running").length == 2 && !r4.ok &&
      r4.busy? == some s!"process {me.pid} (other-window)" && (← seen.get) == some other &&
      r5.ok && (← ran.get) == 3)
    s!"{repr r3} {repr r4} {← ran.get}"
  LeanTests.Support.loadBoundTime check
    "codesite generation lock: held by a running generation, the answer that names it at once \
      (within 2 s)" quick (.ofMs 2000) (strict := true)
  let inside ← IO.mkRef 0
  let most ← IO.mkRef 0
  let slow : IO Ideil.Project.CodeSite.Result := do
    let n ← inside.modifyGet fun n => (n + 1, n + 1)
    most.modify (max · n)
    IO.sleep 300
    inside.modify (· - 1)
    return { ok := true, message := "slow" }
  let t1 ← IO.asTask (Ideil.Project.CodeSite.withGenerationLock folder slow (some 5000))
  let t2 ← IO.asTask (Ideil.Project.CodeSite.withGenerationLock folder slow (some 5000))
  let both := [← IO.wait t1, ← IO.wait t2].all fun | .ok r => r.ok | .error _ => false
  check "codesite generation lock: two generations of one project never run at once"
    (both && (← most.get) == 1) s!"{← most.get}"

private def reducer (check : Check) : IO Unit := do
  -- Open: look for a site, generate it, serve it, open it
  let (s1, c1) := cmd plain .blueprintOpen
  check "codesite Open, no Verso blueprint: the shell is asked for a generated site"
    (hasJob c1 (· == .codeSiteCheck "/w/proj") && s1.codeSite.pending?.isSome &&
      !hasJob c1 (· matches .serveSite ..)) s!"{repr c1}"
  let (s2, c2) := checked s1 none
  check "codesite Open, no site yet: it is generated"
    (hasJob c2 (· == .codeSite "/w/proj" false) && s2.codeSite.generating) s!"{repr c2}"
  let (s3, c3) :=
    evs s2 [.app (.codeSiteDone "/w/proj" true false "Blueprint generated" (some siteDir))]
  check "codesite generated: served (the project is the trust subject)"
    (hasJob c3 (· == .serveCodeSite "/w/proj" siteDir) && !s3.codeSite.generating &&
      s3.codeSite.dir == siteDir.toString) s!"{repr c3}"
  let (s4, c4) := evs s3 [.app (.siteServed siteDir (some "http://127.0.0.1:8200/") "")]
  check "codesite served: opened in a web tab"
    (c4.contains .docSwitched && (s4.curWeb?.map (·.url)) == some "http://127.0.0.1:8200/") ""
  -- an existing site: shown at once, generated again when stale, tabs reloaded at the end
  let (e1, ce1) := checked (cmd plain .blueprintOpen).1 (some siteDir) (some (.rebuilt "A"))
  check "codesite Open, a stale site: served at once and generated again"
    (hasJob ce1 (· == .serveCodeSite "/w/proj" siteDir) && hasJob ce1 (· matches .codeSite ..) &&
      e1.codeSite.stale? == some (.rebuilt "A")) s!"{repr ce1}"
  let (_, cb) :=
    evs shown [.app (.codeSiteChecked "/w/proj" false (some siteDir) (some (.rebuilt "A")))]
  check "codesite stale while shown: the banner and a generation"
    (hasJob cb (· matches .codeSite ..) &&
      hasJob cb fun | .webTabEval _ t _ => t == "banner-building" | _ => false) s!"{repr cb}"
  let (g, _) := evs shown [.app (.codeSiteChecked "/w/proj" false (some siteDir) rebuiltX)]
  let (_, cr) := evs g [.app (.codeSiteDone "/w/proj" true false "done" (some siteDir))]
  check "codesite generated again: the site's tabs reload where they were"
    (hasJob cr fun | .webTabEval _ t _ => t == "keep-reload" | _ => false) s!"{repr cr}"
  let (r2, _) := evs g [.app (.codeSiteDone "/w/proj" true false "done" (some siteDir))]
  let tabId := (r2.codeSiteTabs[0]?.map (·.id)).getD 0
  let (_, cl) := evs r2 [.app (.webEvent "done" tabId "")]
  check "codesite reloaded tab: its scroll put back, no Verso blueprint banner on it"
    ((hasJob cl fun | .webTabEval _ t _ => t == "restore-scroll" | _ => false) &&
      !(hasJob cl fun | .webTabEval _ t _ => t.startsWith "banner-" | _ => false) &&
      r2.bpTabs.isEmpty) s!"{repr cl}"
  -- a check's answer while the site is not shown regenerates nothing
  let hidden : State := { plain with codeSite := { root := "/w/proj", dir := siteDir.toString } }
  let (_, ch) := evs hidden [.app (.codeSiteChecked "/w/proj" false (some siteDir) rebuiltX)]
  check "codesite: a stale site that is not shown is not regenerated by a check's answer"
    (!hasJob ch (· matches .codeSite ..)) s!"{repr ch}"
  -- Rebuild (force) while a generation runs: kept, forced, also after a failure
  let (b1, _) := cmd shown .blueprintBuild
  let (b2, cq) := cmd b1 .blueprintRebuildForce
  let (_, cok) := evs b2 [.app (.codeSiteDone "/w/proj" true false "done" (some siteDir))]
  let (_, cfail) := evs b2 [.app (.codeSiteDone "/w/proj" false false "boom" none)]
  check "codesite Rebuild (force) during a generation: said, kept and forced, also after a failure"
    (!hasJob cq (· matches .codeSite ..) && (b2.message.splitOn "Rebuild (force)").length == 2 &&
      hasJob cok (· == .codeSite "/w/proj" true) && hasJob cfail (· == .codeSite "/w/proj" true))
    s!"{repr cok} {repr cfail}"
  -- a page of a stale site that loads while it is generated again gets the banner
  let (st, _) := evs shown [.app (.codeSiteChecked "/w/proj" false (some siteDir) rebuiltX)]
  let stTab := (st.codeSiteTabs[0]?.map (·.id)).getD 0
  let (_, cld) := evs st [.app (.webEvent "done" stTab "http://127.0.0.1:8200/A/")]
  check "codesite: a page loaded while the stale site is generated again gets the banner"
    (st.codeSite.generating &&
      hasJob cld fun | .webTabEval _ t _ => t == "banner-building" | _ => false) s!"{repr cld}"
  -- a Lake build's end while shown asks whether it is stale
  let building := { shown with build := { shown.build with data := { running := true } } }
  let (b1, _) := evs building [.tick 1]
  let (_, cb2) := evs { b1 with build := { b1.build with data := { running := false } } } [.tick 2]
  check "codesite: the end of a Lake build while the site is shown asks for a check"
    (hasJob cb2 (· == .codeSiteCheck "/w/proj")) s!"{repr cb2}"
  -- another generation holds the project's lock: said, asked again, Build: Cancel stops waiting
  let (w1, _) := cmd shown .blueprintRebuildForce
  let (w2, _) := evs w1 [.app (.codeSiteBusy "/w/proj" "process 42 (ideil-engine)")]
  let (_, cw3) := evs w2 [.tick (w2.codeSite.retryAt - 500)]
  let (w4, cw4) := evs w2 [.tick (w2.codeSite.retryAt + 500)]
  let (w5, cw5) := cmd w2 .buildCancel
  let (_, cw6) := evs w5 [.tick (w2.codeSite.retryAt + 5000)]
  check "codesite: waiting for another generation: said, asked again, Build: Cancel stops it"
    ((w2.message.splitOn "process 42 (ideil-engine)").length == 2 &&
      (w2.message.splitOn "Build: Cancel stops waiting").length == 2 && w2.codeSite.generating &&
      !hasJob cw3 (· matches .codeSite ..) && hasJob cw4 (· == .codeSite "/w/proj" true) &&
      w4.codeSite.waiting?.isNone && !w5.codeSite.generating && w5.codeSite.waiting?.isNone &&
      (w5.message.splitOn "stopped waiting").length == 2 && !hasJob cw5 (· matches .codeSite ..) &&
      !hasJob cw6 (· matches .codeSite ..)) s!"{w2.message} {repr cw4} {w5.message}"
  -- a running generation: the kernel replay's lines on the message line; Build: Cancel stops it
  -- (a Build asked for meanwhile does not run), and its answer ends the generation
  let (k1, _) := cmd shown .blueprintRebuildForce
  let (k2, _) := evs k1 [.app (.codeSiteProgress "/w/proj"
    "Kernel replay: accepted M (3 of 17)")]
  let (kOther, _) := evs k1 [.app (.codeSiteProgress "/w/other" "Kernel replay: x")]
  let (k3, _) := cmd k2 .blueprintBuild
  let (k4, ck4) := cmd k3 .buildCancel
  let (k5, ck5) := evs k4 [.app (.codeSiteDone "/w/proj" false false
    "Blueprint: generating the site failed: cancelled (Build: Cancel)" none)]
  let (kIdle, _) := evs shown [.app (.codeSiteProgress "/w/proj" "Kernel replay: x")]
  check "codesite: the kernel replay on the message line while it runs; Build: Cancel stops it"
    ((k2.message.splitOn "Kernel replay: accepted M (3 of 17)").length == 2 &&
      kOther.message == k1.message && kIdle.message == shown.message &&
      hasJob ck4 (· == .codeSiteCancel "/w/proj") && k4.codeSite.generating &&
      !k4.codeSite.again && !hasJob ck5 (· matches .codeSite ..) && !k5.codeSite.generating &&
      (k5.message.splitOn "cancelled").length == 2) s!"{k2.message} {repr ck4} {k5.message}"
  -- a file of the project saved while the site is shown: a non-Lean one asks for a check once the
  -- saves settle (a TeX statement), a Lean one does not (it counts once built)
  let docAt (p : System.FilePath) : State :=
    let d : EditorDoc :=
      ({ doc := { path := p }, buf := Ideil.Core.Buffer.ofString "x\n" } : EditorDoc).withLang
    { LeanTests.Support.guiDocs #[d] (tree := FileTree.ofRoot "/w/proj" "/") with
      site := shown.site, webTabs := shown.webTabs, codeSite := shown.codeSite, nowMs := 1000 }
  let (t1, ct1) := (docAt "/w/proj/blueprint/src/content.tex").codeSiteKick (.tick 1) #[.save]
  let (_, ct2) := { t1 with nowMs := 2500 }.codeSiteKick (.tick 2)
  let (t3, ct3) := { t1 with nowMs := 3100 }.codeSiteKick (.tick 3)
  let (l1, _) := (docAt "/w/proj/A.lean").codeSiteKick (.tick 1) #[.save]
  let (o1, _) := (docAt "/elsewhere/notes.tex").codeSiteKick (.tick 1) #[.save]
  check "codesite: a saved statements source while the site is shown asks for a check, debounced"
    (t1.codeSite.saveCheckAt? == some 3000 && !hasJob ct1 (· matches .codeSiteCheck ..) &&
      !hasJob ct2 (· matches .codeSiteCheck ..) && hasJob ct3 (· == .codeSiteCheck "/w/proj") &&
      t3.codeSite.saveCheckAt?.isNone && l1.codeSite.saveCheckAt?.isNone &&
      o1.codeSite.saveCheckAt?.isNone && !shown.codeSiteTabs.isEmpty)
    s!"{repr t1.codeSite.saveCheckAt?} {repr ct3}"
  -- the Comparator challenges' sources are the exception: no build the user runs rebuilds them,
  -- and each headline's verdict and statement come from its challenge, so a save of either asks
  -- for a check too
  let chal := "/w/proj/Comparator/Main/Challenge.lean"
  let chal2 := "/w/proj/Comparator/Second/Challenge.lean"
  let (cs, _) := evs shown [.app (.codeSiteChecked "/w/proj" false (some siteDir) none
    #[chal, chal2])]
  let withChallenge (p : System.FilePath) : State :=
    { docAt p with codeSite := cs.codeSite }
  let (c1, _) := (withChallenge chal).codeSiteKick (.tick 1) #[.save]
  let (_, cc3) := { c1 with nowMs := 3100 }.codeSiteKick (.tick 3)
  let (c2, _) := (withChallenge chal2).codeSiteKick (.tick 1) #[.save]
  let (s1, _) :=
    (withChallenge "/w/proj/Comparator/Main/Solution.lean").codeSiteKick (.tick 1) #[.save]
  check "codesite: a saved Comparator challenge, either of two, while the site is shown asks for a \
      check"
    (cs.codeSite.challengeSrcs == #[chal, chal2] &&
      c1.codeSite.saveCheckAt? == some 3000 && hasJob cc3 (· == .codeSiteCheck "/w/proj") &&
      c2.codeSite.saveCheckAt? == some 3000 && s1.codeSite.saveCheckAt?.isNone)
    s!"{repr c1.codeSite.saveCheckAt?} {repr cc3}"
  -- Build / Rebuild (force) / Reveal
  let (_, cbld) := cmd shown .blueprintBuild
  let (_, cfor) := cmd shown .blueprintRebuildForce
  check "codesite Build / Rebuild (force): generated again (force reads every module)"
    (hasJob cbld (· == .codeSite "/w/proj" false) && hasJob cfor (· == .codeSite "/w/proj" true))
    s!"{repr cbld} {repr cfor}"
  -- the identifier at the cursor (no outline symbols in this state)
  let src := Ideil.Core.Buffer.ofString "tt\n"
  let d : EditorDoc := ({ doc := { path := "/w/proj/A.lean" }, buf := src } : EditorDoc).withLang
  let onDecl : State :=
    { LeanTests.Support.guiDocs #[d] (tree := FileTree.ofRoot "/w/proj" "/") with
    codeSite := { root := "/w/proj", dir := siteDir.toString } }
  let (rv, crv) := cmd onDecl .blueprintReveal
  let (_, crv2) := evs rv [.app (.revealFound "tt" (some ("A/index.html", "tt")))]
  check "codesite Reveal: the node in the generated site"
    (hasJob crv (· == .findNode siteDir "tt") && rv.codeSite.revealing &&
      (crv2.any fun | .io (.webTabEval ..) => false | _ => true)) s!"{repr crv} {repr crv2}"
  -- a Verso blueprint keeps its path; a detected folder that is not one gets the generated site
  let verso : State := { plain with
    blueprint := { detected := true, outDir := "/w/proj/_out/site/html-multi", outExists := true } }
  let (_, cv) := cmd verso .blueprintOpen
  check "codesite: a built Verso blueprint opens as before"
    (hasJob cv (· matches .serveSite ..) && !hasJob cv (· matches .codeSiteCheck ..)) s!"{repr cv}"
  let latex : State :=
    { plain with blueprint := { detected := true, outDir := "/w/proj/_out/site/html-multi" } }
  let (l1, cl1) := evs latex [.tick 1]
  let (l2, _) := checked l1 none (verso := false)
  let (_, cl3) := cmd l2 .blueprintOpen
  check "codesite: a detected folder that is not a Verso blueprint gets the generated site"
    (hasJob cl1 (· == .codeSiteCheck "/w/proj") && l2.noVersoBlueprint &&
      hasJob cl3 (· == .codeSiteCheck "/w/proj")) s!"{repr cl1} {repr cl3}"
  let (f1, cf1) := cmd verso .blueprintCodeSite
  let (_, cf2) := checked f1 none (verso := true)
  check "codesite: Open Site Generated from Code in a Verso project generates it all the same"
    (hasJob cf1 (· == .codeSiteCheck "/w/proj") && hasJob cf2 (· == .codeSite "/w/proj" false) &&
      !hasJob cf2 (· matches .serveSite ..)) s!"{repr cf1} {repr cf2}"
  let (v2, _) := checked l1 none (verso := true)
  check "codesite: a detected Verso blueprint without a site stays the Verso blueprint's"
    (!v2.noVersoBlueprint) ""
  -- workspace trust
  let (r, _) := answered (evs (base) [.focus false]).1
  let (r, _) := keys r [.esc]  -- Stay restricted
  let (r, cr1) := cmd r .blueprintOpen
  check "codesite Open, restricted: nothing sent, the prompt opens, the open waits"
    (!hasJob cr1 (· matches .codeSite .. | .codeSiteCheck .. | .serveCodeSite ..) &&
      r.codeSite.afterTrust?.isSome &&
      r.dialog?.any (·.body.extract 0 3 == State.codeSiteWhy)) s!"{repr cr1}"
  let (r2, cs) := pressButton r "Trust"
  let (_, cs2) := evs r2 [.app (.trustGranted #["/w/proj"] true)]
  check "codesite Open, Trust: the kept open runs"
    (hasJob cs (· matches .grantTrust ..) && hasJob cs2 (· == .codeSiteCheck "/w/proj"))
    s!"{repr cs2}"
  let (t, _) := evs (base) [.focus false]
  let (t, _) := cmd t .blueprintBuild
  let (t, _) := evs t [.app (.codeSiteDone "/w/proj" false true (Trust.refusal .blueprint) none)]
  let (t, _) := answered t
  check "codesite: the shell's refusal leads to the prompt, the open kept"
    (t.codeSite.afterTrust?.isSome && t.dialog?.isSome) s!"{repr t.dialog?}"

private def shell (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "proj"
  IO.FS.createDirAll proj
  let empty := tmp / "trust-empty"
  IO.FS.writeFile empty ""
  let refused ←
    runJobs empty #[.io (.codeSite proj false), .io (.serveCodeSite proj (tmp / "site"))]
  check "codesite runJob, restricted: nothing starts; the refusals are the answers"
    (refused == #[.app (.codeSiteDone proj false true (Trust.refusal .blueprint) none),
                  .app (.siteServed (tmp / "site") none (Trust.refusal .site))]) s!"{repr refused}"
  let f := tmp / "trust"
  IO.FS.writeFile f s!"{proj}\n"
  let ok ← runJobs f #[.io (.codeSiteCheck proj)]
  check "codesite runJob, a folder without a build: no Verso blueprint, no site"
    (ok == #[.app (.codeSiteChecked proj false none none)]) s!"{repr ok}"

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  model check
  data check
  statusAlways check
  unserved check
  shownNames check
  notCompared check
  helpers check
  nested check
  lock check
  reducer check
  shell check
  -- Verso and LaTeX blueprint folders, honest build messages (LeanTests/BlueprintFolders.lean)
  LeanTests.BlueprintFolders.run check

end LeanTests.CodeSiteUi
