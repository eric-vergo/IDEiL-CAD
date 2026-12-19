/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Std.Data.HashMap
import Lean.Data.Json
import Ideil.Rt.IO
import Ideil.Project.Workspace
import Ideil.Project.Session
import Ideil.UI.BlueprintFresh
import Ideil.Core.Hex
import Ideil.Project.ConfigDir
import Ideil.Project.CacheDir
import Ideil.Project.Tree
import Ideil.Project.JsonCap
import Ideil.Lang.Toml
import Ideil.Term.Screen

/-!
# Blueprint freshness: the fingerprint and its cache

A **fingerprint** of all the inputs that decide what `lake exe vbp build` writes. With it, IDEiL
can open an up-to-date blueprint and run no `vbp` (and no `lake`). The module does these tasks:

* it calculates the fingerprint (`compute`);
* it keeps the record of the last successful build (`load`, `save`, `commit`);
* it changes the fingerprint and the record into a verdict (`check`, `verdict`).

The Blueprint viewer and the build commands use it. The fingerprint has these parts:

* **Global inputs**:
  * `lean-toolchain`;
  * `lake-manifest.json` (each package revision, thus also the generator packages
    VersoBlueprint, verso and subverso);
  * `.lake/package-overrides.json`, if it is there;
  * the root lakefile, and the lakefile of each `path` package of the manifest;
  * the generator flags that IDEiL gives (`flags`);
  * a format tag (`formatTag`).
* **Sources**: the generator file, and each module in the transitive closure of its `import`s
  that resolves to a file **inside the workspace**.
  * The generator file comes from the discovery of vbp itself. It is the first of
    `<Package>Main.lean`, `Main.lean` and `BlueprintMain.lean` that mentions `blueprintMain` or
    `PreviewManifest`. Else it is a root `.lean` file with `def main` that does. Else it is the
    `BlueprintMain.lean` or `VbpMain.lean` that IDEiL detected.
  * Inside the workspace means under the root, under a `srcDir` of the root lakefile, or under a
    `path` package directory (and its `srcDir`s).
  * The manifest revision of a git package (Mathlib, Verso, …) covers its modules, instead of
    their files.
* Each file gives `(path relative to the root, 64-bit content hash, ByteArray.hash, the hash Lake's
  own traces use)`.
  * `total` is the hash of the format tag, the flags and each `(path, hash)`, sorted by path.
  * `chapters` has one hash for each **chapter module**, over the files of the closure of that
    module. The chapter modules are the workspace imports of the document module that the
    `%doc X` of the generator names. If there is none, they are the workspace imports of the
    generator.
  * `global` is the hash of the global inputs alone.
* **The Project Stats page** is a page of the verso-blueprint fork on each site, unless the
  generator turns it off (`statsPageOn`). It reads files that no chapter imports (`statsInputs`):
  * the README and the license;
  * each `.lean` file and `comparator.json` under the root;
  * each file under `Comparator/`.

  These files count towards `total`, and they make one more chapter entry, `statsChapter`. Thus
  an edit to them makes the site stale, with the page named.
* **mtime and size prefilter**: IDEiL does not read a file whose size and modification time (ns)
  are those of the last calculation. It uses its hash and imports again. In the usual case
  (nothing changed), IDEiL reads no file and does one `stat` for each input.

The **record** is the fingerprint that the site was built from, and the **site stamp**. The
fingerprint is taken when the build starts, and saved when the build exits with 0. The site stamp
is the size and mtime of `-verso-data/blueprint-manifest.json`, else of `index.html`. `check`
gives one of these verdicts:

* no site → `missing`;
* the same `total` and the same stamp → `fresh`;
* the site changed after the record (or there is no record), and it is newer than each input →
  `fresh (adopted)`;
* in all other cases, `stale`, with the chapters whose hash is different. The result is `all` when
  a global input, the generator or the document module changed, or when there is no record.

Storage is one JSON file for each project in the cache directory. The key is the real path of the
project (`Session.canonical`). The directory comes from the first rule that applies:

* `IDEIL_BLUEPRINT_CACHE=<dir>`, or `off` (memory only);
* if that is unset, `IDEIL_HOME=<dir>` → `<dir>/blueprint-cache/` (`off` → off);
* else `IDEIL_CONFIG=off` → off, and `IDEIL_CONFIG=<file>` → `<its directory>/blueprint-cache/`;
* else the platform's cache folder of the app (`Ideil.Project.CacheDir`, `blueprint`):
  `~/Library/Caches/ideil-cad/blueprint/` (macOS), `$XDG_CACHE_HOME/ideil-cad/blueprint/` or
  `~/.cache/ideil-cad/blueprint/`.

The test executables set `disabled` (memory only). Records are also kept in memory, so a process
with the cache off still knows its own builds.

`IDEIL_BLUEPRINT_TRACE=<file>` adds one line for each check, build start and commit. The line has
the verdict, the milliseconds and the files read, with ` @<monotonic ms>` at the end (the clock of
`IDEIL_WEB_TRACE`). The tests and the checks on real projects examine these lines.

## References

* `docs/design/site-server.md`: the definition of the fingerprint.
-/

namespace Ideil.Project.BlueprintCache

open Lean (Json ToJson FromJson)
open Ideil.UI (BlueprintVerdict)

/-- Changes when the fingerprint's definition changes (old records then count as stale). -/
def formatTag : String := "ideil-blueprint-fingerprint-1"

/-! ## Lean headers -/

/-- `text` with `--` line comments and (nested) `/- … -/` block comments blanked. -/
def stripComments (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let mut out : Array Char := Array.mkEmpty cs.size
  let mut depth := 0
  let mut i := 0
  let mut line := false
  while i < cs.size do
    let c := cs[i]!
    let n := cs[i+1]?.getD ' '
    if line then
      if c == '\n' then line := false; out := out.push '\n'
      i := i + 1
    else if c == '/' && n == '-' then depth := depth + 1; out := out.push ' '; i := i + 2
    else if depth > 0 && c == '-' && n == '/' then
      depth := depth - 1; out := out.push ' '; i := i + 2
    else if depth > 0 then out := out.push (if c == '\n' then '\n' else ' '); i := i + 1
    else if c == '-' && n == '-' then line := true; i := i + 2
    else out := out.push c; i := i + 1
  return String.ofList out.toList

/-- The modules that a Lean file imports. These are the `import M` lines of its header, after an
optional `module` or `prelude`. Before `import` there can be `public`, `private` or `meta`, and
after it `all`. The header ends at the first other token. The names lose their `«»`. -/
def parseImports (text : String) : Array String := Id.run do
  let toks := ((stripComments text).split
    (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r')).filter
    (!·.isEmpty) |>.map (·.toString)
  let mut out := #[]
  let mut want := false  -- the next token is the module of an `import`
  for t in toks do
    if want then
      if t == "all" || t == "runtime" then continue
      out := out.push ((t.replace "«" "").replace "»" "")
      want := false
    else if t == "import" then want := true
    else if t == "module" || t == "prelude" || t == "public" || t == "private" ||
        t == "meta" then continue
    else break
  return out

/-- The `X` of `%doc X` in a generator file (as `lake exe vbp` finds the document module). -/
def docModule? (text : String) : Option String :=
  (text.splitOn "\n").findSome? fun l =>
    match l.splitOn "%doc " with
    | _ :: after :: _ =>
      ((after.replace ")" " ").trimAscii.toString.splitOn " ").head?.filter (!·.isEmpty)
    | _ => none

/-- `A.B.C` → `A/B/C.lean`. -/
def moduleRel (m : String) : System.FilePath :=
  let parts := m.splitOn "."
  (System.mkFilePath parts).addExtension "lean"

/-- The source folders that a lakefile names, relative to its package's folder, or `none` when they
are not known. A `lakefile.toml` (`toml`) is read as Lake reads it (`Ideil.Lang.Toml.read?`): the
`srcDir` of the package, and that of each library and executable, which Lake places below the
package's; `none` when the reader refuses the text or a `srcDir` is not a string. A `lakefile.lean`
gives the string of each line that starts with `srcDir`. A folder is given once. -/
def srcDirs (lakefile : String) (toml : Bool) : Option (Array String) := Id.run do
  if toml then
    let some root := Ideil.Lang.Toml.read? lakefile | return none
    -- a table's `srcDir`: `some none` when it has none, `none` when it is not a string
    let dirOf (t : Array (String × Ideil.Lang.Toml.Value)) : Option (Option String) :=
      match Ideil.Lang.Toml.find? t "srcDir" with
      | none => some none
      | some v => v.str?.map some
    let some pkg := dirOf root | return none
    let mut out := #[]
    if let some d := pkg then out := out.push d
    for kind in ["lean_lib", "lean_exe"] do
      match Ideil.Lang.Toml.find? root kind with
      | none => pure ()
      | some (.arr vs) =>
        for v in vs do
          let .table t := v | return none
          let some d? := dirOf t | return none
          if let some d := d? then
            let full := match pkg with
              | some p => if p.isEmpty || p == "." then d else if d == "." then p else s!"{p}/{d}"
              | none => d
            if !out.contains full then out := out.push full
      | some _ => return none
    return some out
  let mut out := #[]
  for l in lakefile.splitOn "\n" do
    let l := l.trimAscii.toString
    if !l.startsWith "srcDir" then continue
    match l.splitOn "\"" with
    | _ :: v :: _ => if !v.isEmpty && !out.contains v then out := out.push v
    | _ => pure ()
  return some out

/-- The `dir` of every `"type": "path"` package in a `lake-manifest.json`. -/
def pathPackages (manifest : String) : Array String := Id.run do
  let some j := (JsonCap.parse manifest).toOption | return #[]
  let some ps := (j.getObjVal? "packages").toOption.bind (·.getArr?.toOption) | return #[]
  let mut out := #[]
  for p in ps do
    if (p.getObjValAs? String "type").toOption == some "path" then
      if let some d := (p.getObjValAs? String "dir").toOption then out := out.push d
  return out

/-! ## Files -/

/-- One input file as last seen. -/
structure FileEntry where
  /-- Relative to the workspace root (absolute when outside it). -/
  path : String
  /-- The file's size in bytes. -/
  size : Nat
  /-- The modification time: whole seconds. -/
  sec : Nat
  /-- The modification time: the nanoseconds in `sec`. -/
  nsec : Nat
  /-- `ByteArray.hash` of the file's content. -/
  hash : UInt64
  /-- `.lean` files: the modules of its header. -/
  imports : Array String := #[]
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- `ByteArray.hash` as 16 hex digits. -/
def hex (h : UInt64) : String :=
  Ideil.Core.Hex.hexLower h.toNat 16

/-- Mix `(key, hash)` pairs, in the given order, into one hash. -/
def combine (pairs : Array (String × UInt64)) : UInt64 :=
  pairs.foldl (init := hash formatTag) fun acc (k, h) => mixHash (mixHash acc (hash k)) h

/-- Counters of one computation. -/
structure Stats where
  /-- The number of files `stat`ed. -/
  stats : Nat := 0
  /-- The number of files read and hashed (those whose size or mtime changed). -/
  reads : Nat := 0
deriving Repr, Inhabited

/-- Does a `stat` of `root / rel`. If size and mtime match, uses `old` again. Else reads the file
and calculates its hash. -/
def entryFor (root : System.FilePath) (rel : String) (old : Std.HashMap String FileEntry)
    (st : IO.Ref Stats) : IO (Option FileEntry) := do
  let p : System.FilePath := if rel.startsWith "/" then rel else root / rel
  st.modify fun s => { s with stats := s.stats + 1 }
  let some info ← (try some <$> Ideil.Rt.IO.stat p catch _ => pure none) | return none
  if info.kind != .file then return none
  if let some e := old[rel]? then
    if e.size == info.size && e.sec == info.mtimeSec && e.nsec == info.mtimeNsec then return some e
  let bytes ← Ideil.Rt.IO.readBytes p
  st.modify fun s => { s with reads := s.reads + 1 }
  let imports := if rel.endsWith ".lean" then
      parseImports ((String.fromUTF8? bytes).getD "") else #[]
  return some { path := rel, size := info.size, sec := info.mtimeSec, nsec := info.mtimeNsec,
                hash := bytes.hash, imports }

/-! ## The fingerprint -/

/-- Everything that decides what a blueprint build writes, as hashes (see the module doc). -/
structure Fingerprint where
  /-- The hash of the format tag, the flags and every source file, as 16 hex digits. -/
  total : String
  /-- One entry for each chapter module (an import of the document module, else of the generator).
  It has the name and the hash of the files of its import closure in the workspace. -/
  chapters : Array (String × String)
  /-- The global inputs alone (toolchain, manifest, lakefiles, flags). -/
  global : String
  /-- Generator + document module (a change there is `all`). -/
  top : String
  /-- Every file hashed (global inputs and sources), sorted by path. -/
  files : Array FileEntry
  /-- The generator file, relative to the root (`""`: none found). -/
  generator : String := ""
  /-- The document module named by the generator's `%doc` (`""`: none). -/
  docModule : String := ""
  /-- The newest input's mtime (s, ns). -/
  newest : Nat × Nat := (0, 0)
  /-- False when a lakefile's source folders are not known (`srcDirs`): a module there may be an
  input that the fingerprint does not hold, so the fingerprint says nothing about freshness
  (`verdict`). -/
  dirsKnown : Bool := true
  /-- The number of files `stat`ed by the computation. -/
  stats : Nat := 0
  /-- The number of files the computation read (the rest came from the stat cache). -/
  reads : Nat := 0
  /-- How long the computation took, in milliseconds. -/
  ms : Nat := 0
deriving Repr, Inhabited

private def looksLikeGenerator (text : String) : Bool :=
  (text.splitOn "def main").length > 1 &&
    ((text.splitOn "blueprintMain").length > 1 || (text.splitOn "PreviewManifest").length > 1)

/-- The generator file `lake exe vbp build` runs (relative to the root), as vbp finds it. -/
def findGenerator (ws : Workspace) (info : BlueprintInfo) : IO (Option String) := do
  let read (f : String) : IO String := try Ideil.Rt.IO.readFile (ws.root / f) catch _ => pure ""
  let conv := #[s!"{ws.name}Main.lean", "Main.lean", "BlueprintMain.lean"]
  for f in conv do
    if looksLikeGenerator (← read f) then return some f
  let roots := ((← try Ideil.Rt.IO.listDir ws.root catch _ => pure #[]).filter fun n =>
    n.endsWith ".lean" && n != "lakefile.lean")
  for f in roots do
    if looksLikeGenerator (← read f) then return some f
  -- IDEiL's own detection (a project whose generator does not look like one, e.g. a fixture)
  let m := info.mainFile
  if m.extension == some "lean" then
    if let some n := m.fileName then return some n
  for f in conv do
    if ← Ideil.Rt.IO.fileExists (ws.root / f) then return some f
  return none

/-- The directories where IDEiL finds modules, relative to the root (`""` is the root). They are the
root, the `srcDir`s of its lakefile, and each path package and its `srcDir`s. The result also has
the global input files (lakefiles, manifest, toolchain, overrides), and whether every lakefile's
source folders are known (`srcDirs`). -/
def layout (ws : Workspace) : IO (Array String × Array String × Bool) := do
  let readOr (p : System.FilePath) : IO String := try Ideil.Rt.IO.readFile p catch _ => pure ""
  let lfName := ws.lakefile.fileName.getD "lakefile.lean"
  let isToml (p : System.FilePath) : Bool := p.extension == some "toml"
  let mut dirs : Array String := #[""]
  let mut known := true
  let mut globals : Array String :=
    #["lean-toolchain", "lake-manifest.json", lfName, ".lake/package-overrides.json"]
  let own := srcDirs (← readOr ws.lakefile) (isToml ws.lakefile)
  if own.isNone then known := false
  for d in own.getD #[] do
    let d := if d == "." then "" else d
    if !dirs.contains d then dirs := dirs.push d
  for d in pathPackages (← readOr ws.manifest) do
    let d := if d.startsWith "./" then (d.drop 2).toString else d
    if d.isEmpty || d == "." then continue
    if !dirs.contains d then dirs := dirs.push d
    for lf in ["lakefile.lean", "lakefile.toml"] do
      let rel := s!"{d}/{lf}"
      let p : System.FilePath := if d.startsWith "/" then rel else ws.root / rel
      if ← Ideil.Rt.IO.fileExists p then
        globals := globals.push rel
        let theirs := srcDirs (← readOr p) (isToml p)
        if theirs.isNone then known := false
        for s in theirs.getD #[] do
          let s := if s == "." then d else s!"{d}/{s}"
          if !dirs.contains s then dirs := dirs.push s
  return (dirs, globals, known)

/-! ## The Project Stats page -/

/-- The pseudo-chapter that stands for the Project Stats page in `Fingerprint.chapters`. -/
def statsChapter : String := "Project Stats"

/-- True if the site has the Project Stats page of the verso-blueprint fork. These must all be true:

* the VersoBlueprint of the project has the page (`Commands/Stats.lean`);
* the generator does not turn it off (`statsPage := false`);
* the flags do not turn it off (`--no-stats-page`). -/
def statsPageOn (ws : Workspace) (genText : String) (flags : Array String) : IO Bool := do
  if flags.contains "--no-stats-page" then return false
  if (genText.splitOn "statsPage := false").length > 1 then return false
  let manifest ← try Ideil.Rt.IO.readFile ws.manifest catch _ => pure ""
  let pkgDirs := (pathPackages manifest).map (fun d =>
      if d.startsWith "/" then (d : System.FilePath) else ws.root / d) ++
    #[ws.root / ".lake" / "packages" / "VersoBlueprint"]
  pkgDirs.anyM fun d =>
    Ideil.Rt.IO.fileExists (d / "src" / "VersoBlueprint" / "Commands" / "Stats.lean")

/-- The files that the Project Stats page reads that are not modules of the blueprint
(relative to `root`, sorted). They are these files:

* the README and the license at the root;
* each `.lean` file and each `comparator.json` under the root, outside hidden directories;
* each file under `Comparator/` (the folders of the challenges, whose contents the layout check
  of the generator and the Comparator pages read).

The second item has three reasons. The page counts the lines of each `.lean` file, imported or
not. Nothing imports the Comparator challenge modules. A `comparator.json` outside the folder of
a challenge breaks the layout that the generator checks.

The walks are `Tree.walkWith`, with the rules of the page. Hidden folders and all symbolic links
are not included, because the page does not follow them. The limits are those of the workspace
scan, 20000 files and 12 levels. Thus the walks end on any tree. -/
def statsInputs (root : System.FilePath) : IO (Array String) := do
  let names ← try Ideil.Rt.IO.listDir root catch _ => pure #[]
  let top := names.filter fun n =>
    let u := n.toUpper
    n == "comparator.json" || u.startsWith "README" || u.startsWith "LICENSE" ||
      u.startsWith "LICENCE" || u.startsWith "COPYING"
  let (lean, _) ← Tree.walkWith root
    { skipName := (·.startsWith "."), links := .none,
      keepFile := fun n => n.endsWith ".lean" || n == "comparator.json" }
  let cmpDir := root / "Comparator"
  let real ← try pure ((← Ideil.Rt.IO.lstat cmpDir).kind == .dir) catch _ => pure false
  let (cmp, _) ← if real then
      Tree.walkWith cmpDir { skipName := (·.startsWith "."), links := .none }
    else pure (#[], false)
  let cmp := cmp.map fun p => s!"Comparator/{p}"
  let all := (top ++ lean ++ cmp).qsort (· < ·)
  return all.foldl (init := #[]) fun acc p => if acc.back? == some p then acc else acc.push p

/-- The stat cache of the last computation per root (memory). -/
initialize lastFiles : IO.Ref (Std.HashMap String (Std.HashMap String FileEntry)) ← IO.mkRef {}

/-- Compute the fingerprint of `ws`'s blueprint with generator flags `flags`. -/
partial def compute (ws : Workspace) (info : BlueprintInfo) (flags : Array String := #[])
    (seed : Array FileEntry := #[]) : IO Fingerprint := do
  let t0 ← Ideil.Rt.IO.monoMs
  let key := ws.root.toString
  -- the stat cache: this process's last computation, else the record's files (a restart)
  let old := ((← lastFiles.get)[key]?).getD (seed.foldl (init := {}) fun m e => m.insert e.path e)
  let st ← IO.mkRef ({} : Stats)
  let (dirs, globals, dirsKnown) ← layout ws
  let mut files : Std.HashMap String FileEntry := {}
  let mut globalPairs : Array (String × UInt64) := #[("flags", hash (" ".intercalate flags.toList))]
  for g in globals do
    if let some e ← entryFor ws.root g old st then
      files := files.insert g e
      globalPairs := globalPairs.push (g, e.hash)
  -- the module → file resolution, memoised per computation
  let resolved ← IO.mkRef ({} : Std.HashMap String (Option String))
  let fileRef ← IO.mkRef files
  let resolve (m : String) : IO (Option FileEntry) := do
    match (← resolved.get)[m]? with
    | some (some rel) => return (← fileRef.get)[rel]?
    | some none => return none
    | none =>
      let r := (moduleRel m).toString
      for d in dirs do
        let rel := if d.isEmpty then r else s!"{d}/{r}"
        if let some e ← entryFor ws.root rel old st then
          resolved.modify (·.insert m (some rel))
          fileRef.modify (·.insert rel e)
          return some e
      resolved.modify (·.insert m none)
      return none
  -- the closure of a file: the workspace files it reaches through imports (itself included)
  let rec close (todo : List FileEntry) (seen : Std.HashMap String FileEntry) :
      IO (Std.HashMap String FileEntry) := do
    match todo with
    | [] => return seen
    | e :: rest =>
      if seen.contains e.path then close rest seen else
      let seen := seen.insert e.path e
      let mut next := rest
      for m in e.imports do
        if let some f ← resolve m then
          unless seen.contains f.path do next := f :: next
      close next seen
  let gen? ← findGenerator ws info
  let genE? ← match gen? with
    | some g => entryFor ws.root g old st
    | none => pure none
  let mut sources : Std.HashMap String FileEntry := {}
  let mut chapters : Array (String × String) := #[]
  let mut topPairs : Array (String × UInt64) := #[]
  let mut docMod := ""
  if let some ge := genE? then
    fileRef.modify (·.insert ge.path ge)
    sources ← close [ge] {}
    topPairs := topPairs.push (ge.path, ge.hash)
    let genText ← try Ideil.Rt.IO.readFile (ws.root / ge.path) catch _ => pure ""
    -- the document module: `%doc X`, else the generator itself
    let doc? ← match docModule? genText with
      | some d => do pure ((← resolve d).map (d, ·))
      | none => pure none
    docMod := (doc?.map (·.1)).getD ""
    let chapterRoots : Array String := match doc? with
      | some (_, de) => de.imports
      | none => ge.imports
    if let some (_, de) := doc? then topPairs := topPairs.push (de.path, de.hash)
    for c in chapterRoots do
      if let some ce ← resolve c then
        let cl ← close [ce] {}
        let pairs := (cl.toArray.map fun (p, e) => (p, e.hash)).qsort (·.1 < ·.1)
        chapters := chapters.push (c, hex (combine pairs))
  -- the Project Stats page reads files no chapter imports: one more "chapter" for them
  let genText ← match gen? with
    | some g => try Ideil.Rt.IO.readFile (ws.root / g) catch _ => pure ""
    | none => pure ""
  let mut statsPairs : Array (String × UInt64) := #[]
  let mut statsFiles : Array FileEntry := #[]
  if ← statsPageOn ws genText flags then
    for rel in ← statsInputs ws.root do
      if let some e ← entryFor ws.root rel old st then
        statsFiles := statsFiles.push e
        statsPairs := statsPairs.push (rel, e.hash)
    chapters := chapters.push (statsChapter, hex (combine statsPairs))
  let all := sources.fold (init := (← fileRef.get).filter fun k _ => globals.contains k)
    fun m k v => m.insert k v
  let all := statsFiles.foldl (init := all) fun m e => m.insert e.path e
  let sorted := (all.toArray.map (·.2)).qsort (·.path < ·.path)
  let srcPairs := ((sources.toArray.map fun (p, e) => (p, e.hash)).qsort (·.1 < ·.1)) ++
    statsPairs
  let globalH := combine globalPairs
  let total := hex (mixHash globalH (combine srcPairs))
  let newest := sorted.foldl (init := (0, 0)) fun (s, n) e =>
    if e.sec > s || (e.sec == s && e.nsec > n) then (e.sec, e.nsec) else (s, n)
  lastFiles.modify (·.insert key (sorted.foldl (init := {}) fun m e => m.insert e.path e))
  let stats ← st.get
  return { total, chapters, global := hex globalH, top := hex (combine topPairs), files := sorted,
           generator := gen?.getD "", docModule := docMod, newest, dirsKnown, stats := stats.stats,
           reads := stats.reads, ms := (← Ideil.Rt.IO.monoMs) - t0 }

/-! ## Records -/

/-- What was recorded when a build from these inputs succeeded. -/
structure Record where
  /-- `Fingerprint.total` of the build. -/
  total : String
  /-- `Fingerprint.global` of the build. -/
  global : String
  /-- `Fingerprint.top` of the build. -/
  top : String
  /-- `Fingerprint.chapters` of the build. -/
  chapters : Array (String × String)
  /-- The site stamp right after that build: size, mtime s, mtime ns. -/
  site : Nat × Nat × Nat
  /-- The generator flags the build ran with. -/
  flags : Array String := #[]
  /-- `Fingerprint.files` of the build: the stat cache a later process starts from. -/
  files : Array FileEntry := #[]
deriving Repr, Inhabited, ToJson, FromJson

/-- The site stamp: `-verso-data/blueprint-manifest.json` (each build writes it), else
`index.html`. The result is `none` without a built site. -/
def siteStamp (outDir : System.FilePath) : IO (Option (Nat × Nat × Nat)) := do
  unless ← Ideil.Rt.IO.fileExists (outDir / "index.html") do return none
  for f in [outDir / "-verso-data" / "blueprint-manifest.json", outDir / "index.html"] do
    if let some s ← (try some <$> Ideil.Rt.IO.stat f catch _ => pure none) then
      return some (s.size, s.mtimeSec, s.mtimeNsec)
  return none

/-- Set by the test executables: records stay in memory, no file is read or written. -/
initialize disabled : IO.Ref Bool ← IO.mkRef false

/-- The cache directory (`none`: memory only). See the module doc. `ideilHome` is `IDEIL_HOME`
(`ConfigDir.dirFor`). A directory takes the cache with it, and `off` turns it off. -/
def dirFor (env config home xdg : Option String) (mac : Bool) (ideilHome : Option String := none) :
    Option System.FilePath :=
  match env with
  | some "off" => none
  | some d => if d.isEmpty then fallback else some d
  | none => fallback
where
  fallback : Option System.FilePath :=
    match ideilHome with
    | some "off" => none
    | some h => if h.isEmpty then fromConfig else some ((h : System.FilePath) / "blueprint-cache")
    | none => fromConfig
  fromConfig : Option System.FilePath :=
    match config with
    | some "off" => none
    | some c =>
      if c.isEmpty then platform
      else some (((c : System.FilePath).parent.getD ".") / "blueprint-cache")
    | none => platform
  platform : Option System.FilePath :=
    CacheDir.platformDir "blueprint" home xdg mac

/-- The cache directory of this process, from the environment (`none`: memory only, also when
`disabled` is set). -/
def dir : IO (Option System.FilePath) := do
  if ← disabled.get then return none
  return dirFor (← IO.getEnv "IDEIL_BLUEPRINT_CACHE") (← IO.getEnv "IDEIL_CONFIG")
    (← Ideil.Rt.IO.homeDir?) (← IO.getEnv "XDG_CACHE_HOME") System.Platform.isOSX
    (← IO.getEnv "IDEIL_HOME")

/-- The record file of a (canonical) root in `d`. -/
def fileIn (d : System.FilePath) (canon : String) : System.FilePath :=
  d / (hex (hash canon) ++ ".json")

/-- Records of this process, by canonical root (also when the cache directory is off). -/
initialize memory : IO.Ref (Std.HashMap String Record) ← IO.mkRef {}

/-- The record of `root`. It is the record of this process, else the one in cache directory `d?`
(`none`: memory only). -/
def loadIn (d? : Option System.FilePath) (root : System.FilePath) : IO (Option Record) := do
  let canon ← Session.canonical root.toString
  if let some r := (← memory.get)[canon]? then return some r
  let some d := d? | return none
  try
    let f := fileIn d canon
    unless ← Ideil.Rt.IO.fileExists f do return none
    let j ← IO.ofExcept (JsonCap.parse (← Ideil.Rt.IO.readFile f))
    if (j.getObjValAs? String "format").toOption != some formatTag then return none
    let some rj := (j.getObjVal? "record").toOption | return none
    let r ← IO.ofExcept (FromJson.fromJson? rj : Except String Record)
    memory.modify (·.insert canon r)
    return some r
  catch _ => return none

/-- `root`'s record from this process or the cache directory of `dir` (`none`: no record). -/
def load (root : System.FilePath) : IO (Option Record) := do loadIn (← dir) root

/-- Keeps `r` for `root`, in memory and in the file in `d?` when the cache is on. IDEiL writes the
file to a temporary name and then renames it, so a reader never sees half a file. -/
def saveIn (d? : Option System.FilePath) (root : System.FilePath) (r : Record) : IO Unit := do
  let canon ← Session.canonical root.toString
  memory.modify (·.insert canon r)
  let some d := d? | return
  let j := Json.mkObj [("format", formatTag), ("root", canon), ("record", ToJson.toJson r)]
  discard <| ConfigDir.writeText (fileIn d canon) j.compress

/-- `saveIn` with the cache directory of `dir`. -/
def save (root : System.FilePath) (r : Record) : IO Unit := do saveIn (← dir) root r

/-- Forget `root`'s record and stat cache in this process (tests: a restart). -/
def forget (root : System.FilePath) : IO Unit := do
  let canon ← Session.canonical root.toString
  memory.modify (·.erase canon)
  lastFiles.modify (·.erase root.toString)

/-! ## Checking -/

/-- The chapters whose hash differs between a record and a fingerprint (new ones included). -/
def staleChapters (old new : Array (String × String)) : Array String :=
  new.filterMap fun (c, h) => if old.any (· == (c, h)) then none else some c

/-- True if `a` is strictly newer than `b` (s, ns). -/
def newer (a b : Nat × Nat) : Bool := a.1 > b.1 || (a.1 == b.1 && a.2 > b.2)

/-- The verdict for fingerprint `fp`, site stamp `stamp` and record `rec?` (pure). A fingerprint
whose source folders are not known (`Fingerprint.dirsKnown`) gives a stale site, all of it: what it
does not hold may have changed. -/
def verdict (fp : Fingerprint) (stamp? : Option (Nat × Nat × Nat)) (rec? : Option Record) :
    BlueprintVerdict :=
  match stamp? with
  | none => .missing
  | some stamp =>
    if !fp.dirsKnown then .stale #[] true "the source folders of a lakefile could not be read" else
    let siteNewer := newer (stamp.2.1, stamp.2.2) fp.newest
    match rec? with
    | none => if siteNewer then .fresh true else .stale #[] true "no record of the last build"
    | some r =>
      if r.total == fp.total && r.site == stamp then .fresh false
      else if r.site != stamp && siteNewer then .fresh true
      else if r.total == fp.total then .stale #[] true "the site changed outside IDEiL"
      else if r.global != fp.global then
        .stale #[] true "toolchain, packages, lakefile or flags changed"
      else if r.top != fp.top then .stale #[] true "the generator or the document module changed"
      else
        let cs := staleChapters r.chapters fp.chapters
        if cs.isEmpty then .stale #[] true "an input outside the chapters changed"
        else .stale cs false s!"{cs.size} chapter{if cs.size == 1 then "" else "s"} changed"

/-- `IDEIL_BLUEPRINT_TRACE=<file>`: append `line`. -/
def trace (line : String) : IO Unit := do
  let some f ← IO.getEnv "IDEIL_BLUEPRINT_TRACE" | return
  if f.isEmpty || f == "off" then return
  try
    let prev ← try Ideil.Rt.IO.readFile f catch _ => pure ""
    -- the monotonic clock of `IDEIL_WEB_TRACE`'s lines, so a load can be timed against a check
    Ideil.Rt.IO.writeFile f (prev ++ line ++ s!" @{← IO.monoMsNow}\n")
  catch _ => pure ()

/-- A verdict as one line of text, for the trace and the status report. -/
def verdictText : BlueprintVerdict → String
  | .missing => "missing"
  | .fresh a => if a then "fresh (adopted)" else "fresh"
  | .stale cs all why => s!"stale [{if all then "all" else ", ".intercalate cs.toList}] ({why})"
  | .failed e => s!"failed ({e})"

/-- `check` on a fingerprint already computed from the record `rec?` (`statusReport` prints
both, and the fingerprint is the expensive part). -/
def checkWith (ws : Workspace) (info : BlueprintInfo) (flags : Array String)
    (rec? : Option Record) (fp : Fingerprint) : IO BlueprintVerdict := do
  let stamp? ← siteStamp info.outDir
  let v := verdict fp stamp? rec?
  -- fresh but files were read (touched, same bytes): refresh the record's stat cache
  if let (.fresh false, some r) := (v, rec?) then
    if fp.reads > 0 then save ws.root { r with files := fp.files }
  if let (.fresh true, some stamp) := (v, stamp?) then
    save ws.root { total := fp.total, global := fp.global, top := fp.top,
                   chapters := fp.chapters, site := stamp, flags, files := fp.files }
  trace s!"check {verdictText v} in {fp.ms} ms: {fp.files.size} files, {fp.stats} stat, \
    {fp.reads} read"
  return v

/-- Checks the blueprint site of `ws` against its sources. IDEiL records an adopted site
immediately. -/
def check (ws : Workspace) (info : BlueprintInfo) (flags : Array String := #[]) :
    IO BlueprintVerdict := do
  let rec? ← load ws.root
  checkWith ws info flags rec? (← compute ws info flags ((rec?.map (·.files)).getD #[]))

/-- A build from fingerprint `fp` exited 0: record it with the site as it is now. -/
def commit (ws : Workspace) (info : BlueprintInfo) (fp : Fingerprint) (flags : Array String) :
    IO Bool := do
  let some stamp ← siteStamp info.outDir | return false
  save ws.root { total := fp.total, global := fp.global, top := fp.top,
                 chapters := fp.chapters, site := stamp, flags, files := fp.files }
  trace s!"commit {fp.total}"
  return true

/-! ## Site pages (what a rebuild changed) -/

/-- Each `.html` file under `outDir` (relative paths) with its content hash, sorted by path. The
walk is `Tree.walkWith`. It does not follow a symbolic link to a directory, and it reads a linked
page only when the page is inside `outDir`. Thus a link cycle cannot trap the walk, and the walk
reads nothing outside the site. The limits are 200000 pages and 64 levels. -/
def pageHashes (outDir : System.FilePath) : IO (Array (String × UInt64)) := do
  let (pages, _) ← Tree.walkWith outDir
    { keepFile := (·.endsWith ".html"), links := .files, cap := 200000, depthCap := 64 }
  let mut out := #[]
  for r in pages do
    if let some b ← (try some <$> Ideil.Rt.IO.readBytes (outDir / r) catch _ => pure none) then
      out := out.push (r, b.hash)
  return out.qsort (·.1 < ·.1)

/-- Pages whose hash differs, or that are only in one of the two lists. -/
def changedPages (before after : Array (String × UInt64)) : Array String :=
  let changed := after.filterMap fun (p, h) =>
    match before.find? (·.1 == p) with
    | some (_, h0) => if h0 == h then none else some p
    | none => some p
  changed ++ (before.filterMap fun (p, _) => if after.any (·.1 == p) then none else some p)

/-! ## Generator flags -/

/-- True if the `vbp` of the VersoBlueprint of the project knows `option` (its `VbpMain.lean` names
it). The VersoBlueprint is the git checkout, or a path package of the manifest or of
`.lake/package-overrides.json`. -/
def vbpHasOption (ws : Workspace) (option : String) : IO Bool := do
  let manifest ← try Ideil.Rt.IO.readFile ws.manifest catch _ => pure ""
  let overrides ←
    try Ideil.Rt.IO.readFile (ws.root / ".lake" / "package-overrides.json") catch _ => pure ""
  let pkgDirs := (pathPackages overrides ++ pathPackages manifest).map (fun d =>
      if d.startsWith "/" then (d : System.FilePath) else ws.root / d) ++
    #[ws.root / ".lake" / "packages" / "VersoBlueprint"]
  for d in pkgDirs do
    let f := d / "src" / "VersoBlueprint" / "VbpMain.lean"
    if ← Ideil.Rt.IO.fileExists f then
      let text ← try Ideil.Rt.IO.readFile f catch _ => pure ""
      return (text.splitOn s!"\"{option}\"").length > 1
  return false

/-- Blueprint builds go through a resident session (`vbp build --resident`). This is true when the
VersoBlueprint of the project has it and `IDEIL_BLUEPRINT_RESIDENT` is not `off`. An unmodified
(upstream) verso-blueprint has no `--resident`, so its builds stay one-shot. -/
def residentAvailable (ws : Workspace) : IO Bool := do
  if (← IO.getEnv "IDEIL_BLUEPRINT_RESIDENT") == some "off" then return false
  vbpHasOption ws "--resident"

/-- The generic `vbp build` flags that IDEiL adds. It adds `--reproducible` when the VersoBlueprint
of the project has it (`feat/reproducible-output` of the fork). This flag writes no build time,
no Git metadata and relative source paths. Thus an unchanged page is byte-identical after a
rebuild. Upstream verso-blueprint has no such flag, so IDEiL adds nothing there.
`IDEIL_BLUEPRINT_REPRODUCIBLE=off` never adds it. -/
def generatorFlags (ws : Workspace) : IO (Array String) := do
  if (← IO.getEnv "IDEIL_BLUEPRINT_REPRODUCIBLE") == some "off" then return #[]
  if ← vbpHasOption ws "--reproducible" then return #["--reproducible"]
  return #[]

/-- `ideil --blueprint-status <folder>`: the fingerprint, the record and the verdict, as text. The
exit code is 0 for fresh, 1 for stale or missing, and 2 for no blueprint. It only reads, but it
records an adopted site as `check` does. The names in the text (the folder, the generator, the
document and chapter modules, the flags, the cache folder, the verdict's reasons) are not IDEiL's,
and the text is printed to the user's terminal: each name is written as
`Ideil.Term.Screen.safeText` shows it, each control character (a line break among them) as its
picture, so a name sends nothing to the terminal and makes no line of its own. -/
def statusReport (folder : System.FilePath) : IO (String × UInt32) := do
  let shown := Ideil.Term.Screen.safeText
  let some ws ← find? folder | return (s!"{shown folder.toString}: not in a Lake project", 2)
  let some info ← ws.blueprint? |
    return (s!"{shown ws.root.toString}: no Verso blueprint", 2)
  let flags ← generatorFlags ws
  let rec? ← load ws.root
  let fp ← compute ws info flags ((rec?.map (·.files)).getD #[])
  let v ← checkWith ws info flags rec? fp
  let d ← dir
  let lines := #[s!"project   {shown ws.root.toString}",
    s!"generator {shown fp.generator}  document {shown fp.docModule}",
    s!"flags     {" ".intercalate (flags.map shown).toList}",
    s!"files     {fp.files.size} ({fp.stats} stat, {fp.reads} read) in {fp.ms} ms",
    s!"total     {fp.total}  global {fp.global}",
    s!"record    {(rec?.map (·.total)).getD "none"}  \
      (cache {(d.map (shown ·.toString)).getD "off (memory only)"})"] ++
    fp.chapters.map (fun (c, h) => s!"chapter   {shown c} {h}") ++
    #[s!"verdict   {shown (verdictText v)}"]
  return ("\n".intercalate lines.toList, match v with | .fresh _ => 0 | _ => 1)

end Ideil.Project.BlueprintCache
