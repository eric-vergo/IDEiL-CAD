/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import Ideil.UI.EngineBridge
import Ideil.Project.BlueprintCache
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel

/-!
# Blueprint freshness tests

Checks for blueprint freshness (whether the built site is stale), run from `LeanTests/Gui.lean`'s
`main`.

1. The fingerprint's pure parts: Lean headers (`parseImports`), `%doc`, `srcDir`s, path packages,
   `verdict` for every case, `staleChapters`, `changedPages`, the cache directory rule (`dirFor`).
2. The fingerprint on a project written to a temporary directory: stable across runs, nothing read
   the second time (mtime + size prefilter); each input class flips it (a chapter, a Lean module it
   imports from a path package, the manifest, the toolchain, the lakefile, the generator, the
   document module, the flags); unrelated files do not; the chapter map names only the chapter hit;
   `check` / `commit` / adoption; records in a cache directory read back by a new process (memory
   cleared); `disabled` / `off` write nothing. With the Project Stats page, the files it reads
   (README, licence, `comparator.json`, unimported modules) make the site stale; without, not.
3. The pure debounce / queue rules (`BpAuto`, time injected).
4. The reducer: Open asks a check; fresh → no build; stale → a background build (no Build panel),
   the status item and the banner; the build's end reloads only the tabs whose page changed and
   puts their scroll back on the next load; failure / cancel; rebuild on save (2 s debounce,
   queued during a build); Rebuild (force); the toggle and its config key; the status item's menu.
5. The real projects (`/tmp/noper5`, `/tmp/rok6`) when they are there: the fingerprint is computed
   in well under a second and a second computation reads no file (skipped otherwise).

## References

* `docs/design/site-server.md`
-/

namespace BlueprintFreshness

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check evs hasJob withRtTempDir)
open Ideil.Project
open Ideil.Project.BlueprintCache

private def evals (cs : Array Cmd) : Array (Nat × String) :=
  cs.filterMap fun | .io (.webTabEval i t _) => some (i, t) | _ => none

private def write (p : System.FilePath) (t : String) : IO Unit := do
  if let some d := p.parent then Ideil.Rt.IO.mkdirAll d
  Ideil.Rt.IO.writeFile p t

/-- A small blueprint project: generator `BlueprintMain.lean` (`%doc Book`), `blueprint/` as a
`srcDir`, chapters `Ch1` (imports `Lib.A` of the path package `pkg/`) and `Ch2`, an unrelated
`Other.lean`, and a built site. -/
def mkProject (root : System.FilePath) : IO Unit := do
  write (root / "lakefile.toml")
    "name = \"bp\"\n\n[[lean_lib]]\nname = \"Book\"\nsrcDir = \"blueprint\"\n"
  write (root / "lean-toolchain") "leanprover/lean4:v4.36.0\n"
  write (root / "lake-manifest.json")
    "{\"version\": \"1.1.0\", \"packages\": [{\"type\": \"path\", \"name\": \"pkg\", \"dir\": \
      \"./pkg\"}, {\"type\": \"git\", \"name\": \"VersoBlueprint\", \"rev\": \"aaa\"}]}\n"
  write (root / "pkg" / "lakefile.toml") "name = \"pkg\"\n"
  write (root / "pkg" / "Lib" / "A.lean") "theorem a : True := trivial\n"
  write (root / "BlueprintMain.lean")
    "import VersoManual\nimport VersoBlueprint.PreviewManifest\nimport Book\n\ndef main (args : \
      List String) : IO UInt32 :=\n  Informal.PreviewManifest.blueprintMainWithPreviewData (%doc \
      Book) args\n"
  write (root / "blueprint" / "Book.lean")
    "import VersoBlueprint\nimport Ch1\nimport Ch2\n#doc (Manual) \"Book\" =>\n"
  write (root / "blueprint" / "Ch1.lean")
    "/- a comment -/\nmodule\npublic import VersoBlueprint\nimport Lib.A\n#doc (Manual) \"One\" \
    =>\nText one.\n"
  write (root / "blueprint" / "Ch2.lean")
    "import VersoBlueprint -- the stack\n#doc (Manual) \"Two\" =>\nText two.\n"
  write (root / "Other.lean") "theorem other : True := trivial\n"
  write (root / "README.md") "readme\n"

private def mkSite (root : System.FilePath) : IO Unit := do
  let out := root / "_out" / "site" / "html-multi"
  write (out / "index.html") "<html>home</html>\n"
  write (out / "One" / "index.html") "<html>one</html>\n"
  write (out / "Two" / "index.html") "<html>two</html>\n"
  write (out / "-verso-data" / "blueprint-manifest.json") "{}\n"

private def state (gui : Bool) : State :=
  let s : State :=
    { docs := #[{ doc := { path := "/w/blueprint/Ch1.lean" }, buf := Buffer.ofString "a\n" }],
      cols := 140, rows := 40, isGui := gui }
  let s := { s with tree := FileTree.ofRoot "/w" "/" }.initTheme {}
  { s with blueprint := { detected := true, outDir := "/w/_out/site/html-multi",
                          outExists := true } }

private def pure1 (check : Check) : IO Unit := do
  -- headers
  check
    "parseImports: module, public / meta / all, comments; the header ends at the first other \
    token"
    (parseImports
      "/- c -/\nmodule -- x\npublic import A.B\nmeta import all C\nimport «D.E»\nprivate import \
      F\n\nopen A\nimport NotHeader\n"
      == #["A.B", "C", "D.E", "F"])
        s!"{parseImports "/- c -/\nmodule\npublic import A.B\nmeta import all C\n\
          import «D.E»\nprivate import F\nopen A\nimport X\n"}"
  check "parseImports: prelude, nested comments, none"
    (parseImports "prelude\n/- a /- b -/ c -/\nimport Init.Core\ndef x := 1\n" == #["Init.Core"] &&
    parseImports "def x := 1\n" == #[]) ""
  check "docModule?: (%doc Contents) as vbp finds it"
    (docModule? "  main\n    (%doc Contents)\n    args" == some "Contents" &&
    docModule? "def main := pure ()\n" == none) ""
  check "srcDirs: a lakefile.toml as Lake reads it (a target's below the package's), a \
      lakefile.lean"
    (srcDirs "[[lean_lib]]\nname = \"X\"\nsrcDir = \"blueprint\"\n" true == some #["blueprint"] &&
    srcDirs "srcDir = 'lit'\n" true == some #["lit"] &&
    srcDirs "srcDir = \"src\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"lib\"\n[[lean_exe]]\n\
      name = \"t\"\nsrcDir = \".\"\n" true == some #["src", "src/lib"] &&
    srcDirs "doc = \"\"\"\nsrcDir = \"ghost\"\n\"\"\"\n" true == some #[] &&
    srcDirs "lean_lib X where\n  srcDir := \"src\"\n" false == some #["src"])
    s!"{srcDirs "srcDir = \"src\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"lib\"\n" true}"
  check "srcDirs: a lakefile.toml that Lake refuses, or a srcDir that is no string: not known"
    ((srcDirs "srcDir = \"a\"\nsrcDir = \"b\"\n" true).isNone &&
      (srcDirs "srcDir = 1\n" true).isNone &&
      (srcDirs "[[lean_lib]]\nname = \"A\"\nsrcDir = [\"x\"]\n" true).isNone) ""
  check "pathPackages / moduleRel"
    (
    pathPackages
      "{\"packages\": [{\"type\": \"path\", \"dir\": \"./Noperthedron\"}, {\"type\": \"git\", \
      \"dir\": \"x\"}]}" == #["./Noperthedron"] &&
    (moduleRel "Chapters.Cayley").toString == "Chapters/Cayley.lean") ""
  -- the cache directory
  check "dirFor: IDEIL_BLUEPRINT_CACHE=<dir> / off"
    (dirFor (some "/c") none (some "/h") none true == some "/c" &&
    dirFor (some "off") none (some "/h") none true == none) ""
  check
    "dirFor: IDEIL_CONFIG=off → off; IDEIL_CONFIG=<file> → its directory's blueprint-cache \
    (never the settings folder in a test)"
    (dirFor none (some "off") (some "/h") none true == none &&
     dirFor none (some "/tmp/ideil-bp/config") (some "/h") none true ==
       some "/tmp/ideil-bp/blueprint-cache") ""
  check "dirFor: default ~/Library/Caches/ideil-cad/blueprint (macOS), XDG / ~/.cache elsewhere"
    (dirFor none none (some "/h") none true == some "/h/Library/Caches/ideil-cad/blueprint" &&
     dirFor none none (some "/h") (some "/x") false == some "/x/ideil-cad/blueprint" &&
     dirFor none none (some "/h") none false == some "/h/.cache/ideil-cad/blueprint" &&
     dirFor none none none none true == none) ""
  -- verdicts
  let fp : Fingerprint :=
    { total := "t", global := "g", top := "p", chapters := #[("Ch1", "1"), ("Ch2", "2")],
      files := #[], newest := (100, 0) }
  let rec_ : Record :=
    { total := "t", global := "g", top := "p", chapters := #[("Ch1", "1"), ("Ch2", "2")],
      site := (5, 200, 0) }
  check "verdict: no site → missing" (verdict fp none (some rec_) == .missing) ""
  check "verdict: a lakefile's source folders not known → stale, all, even with the record's total"
    ((verdict { fp with dirsKnown := false } (some (5, 200, 0)) (some rec_)) matches .stale _ true _
      && (verdict { fp with dirsKnown := false } (some (5, 200, 0)) none) matches
        .stale _ true _) ""
  check "verdict: same total and site stamp → fresh"
    (verdict fp (some (5, 200, 0)) (some rec_) == .fresh false) ""
  check "verdict: one chapter changed → stale [that chapter]"
    (verdict { fp with total := "u", chapters := #[("Ch1", "1x"), ("Ch2", "2")] } (some (5, 200, 0))
      (some rec_) == .stale #["Ch1"] false "1 chapter changed") ""
  check "verdict: a global input changed → stale, all"
    ((verdict { fp with total := "u", global := "h" } (some (5, 200, 0)) (some rec_)) matches .stale
    _ true _) ""
  check "verdict: the generator / document module changed → stale, all"
    ((verdict { fp with total := "u", top := "q" } (some (5, 200, 0)) (some rec_)) matches .stale _
    true _) ""
  check "verdict: no record, site older than an input → stale, all"
    ((verdict { fp with newest := (300, 0) } (some (5, 200, 0)) none) matches .stale _ true _) ""
  check "verdict: no record, site newer than every input → fresh (adopted)"
    (verdict fp (some (5, 200, 0)) none == .fresh true) ""
  check "verdict: inputs changed, then the site was rebuilt outside IDEiL (newer) → adopted"
    (verdict { fp with total := "u", chapters := #[("Ch1", "1x"), ("Ch2", "2")] } (some (6, 400, 0))
      (some rec_) == .fresh true) ""
  check "verdict: same inputs, the site changed but is older than an input → stale, all"
    ((verdict { fp with newest := (500, 0) } (some (6, 400, 0)) (some rec_)) matches .stale _
      true _) ""
  check "staleChapters: changed and new chapters"
    (staleChapters #[("A", "1"), ("B", "2")] #[("A", "1"), ("B", "3"), ("C", "4")] == #["B", "C"])
    ""
  check "changedPages: changed, added, removed"
    (changedPages #[("a", 1), ("b", 2), ("c", 3)] #[("a", 1), ("b", 9), ("d", 4)] ==
    #["b", "d", "c"]) ""
  check "staleLabel: short names, +N, all"
    (staleLabel #["Chapters.Cayley", "Chapters.Main", "Chapters.Data"] false == "Cayley, Main +1" &&
    staleLabel #[] true == "all" && staleLabel #["Chapters.Main"] false == "Main") ""
  check "pageOf: the page a site URL shows" (RunBlueprintFresh.pageOf "http://127.0.0.1:9/" "http://127.0.0.1:9/" == some "index.html" &&
    RunBlueprintFresh.pageOf "http://127.0.0.1:9/" "http://127.0.0.1:9/Cayley-coordinates/#thm-x" == some "Cayley-coordinates/index.html" &&
    RunBlueprintFresh.pageOf "http://127.0.0.1:9/" "http://127.0.0.1:9/A%20B/x.html?q=1" == some "A B/x.html" &&
    RunBlueprintFresh.pageOf "http://127.0.0.1:9/" "https://example.org/" == none) ""

private def project (check : Check) : IO Unit := do
  let root ← Ideil.Rt.IO.createTempDir
  try
    mkProject root
    IO.sleep 20
    mkSite root
    let some ws ← find? root | check "fixture project found" false ""; return
    let some info ← ws.blueprint? | check "fixture blueprint found" false ""; return
    -- what is kept goes by the workspace's root, whose spelling can differ from that of `root`
    forget ws.root
    let fp1 ← compute ws info #[]
    let fp2 ← compute ws info #[]
    check
      "fingerprint: generator, document module, every workspace module of the closure (path \
      package included), no unrelated file"
      (fp1.generator == "BlueprintMain.lean" && fp1.docModule == "Book" &&
       ["BlueprintMain.lean", "blueprint/Book.lean", "blueprint/Ch1.lean", "blueprint/Ch2.lean",
         "pkg/Lib/A.lean", "lake-manifest.json",
        "lean-toolchain", "lakefile.toml", "pkg/lakefile.toml"].all
          (fun p => fp1.files.any (·.path == p)) &&
       !fp1.files.any (fun e => e.path == "Other.lean" || e.path == "README.md"))
         s!"{fp1.files.map (·.path)}"
    check "fingerprint: chapters = the document module's workspace imports"
      (fp1.chapters.map (·.1) == #["Ch1", "Ch2"]) s!"{fp1.chapters}"
    check "fingerprint: stable; the second computation reads no file (mtime + size prefilter)"
      (fp1.total == fp2.total && fp1.chapters == fp2.chapters && fp2.reads == 0 && fp1.reads > 0)
        s!"{fp1.reads} {fp2.reads}"
    -- unrelated files
    write (root / "Other.lean") "theorem other : 1 = 1 := rfl\n"
    write (root / "README.md") "changed\n"
    let fpU ← compute ws info #[]
    check "fingerprint: an unrelated .lean file and the README do not change it"
      (fpU.total == fp1.total) ""
    -- the same bytes rewritten: read again, same hash
    write (root / "blueprint" / "Ch2.lean")
      "import VersoBlueprint -- the stack\n#doc (Manual) \"Two\" =>\nText two.\n"
    let fpT ← compute ws info #[]
    check
      "fingerprint: a touched file with the same bytes is read again but keeps the fingerprint"
      (fpT.total == fp1.total && fpT.reads == 1) s!"{fpT.reads}"
    -- each input class
    let flip (what : String) (f : IO Unit) (undo : IO Unit) (expectCh : Option String) : IO
      Unit := do
      f
      let fp ← compute ws info #[]
      let chs := staleChapters fp1.chapters fp.chapters
      check s!"fingerprint flips: a changed {what} changes the fingerprint"
          (fp.total != fp1.total &&
        (match expectCh
          with | some c => chs == #[c] && fp.global == fp1.global | none => chs.isEmpty))
          s!"{chs} {fp.global == fp1.global}"
      undo
    flip "a chapter's text (only that chapter)"
      (write (root / "blueprint" / "Ch2.lean")
      "import VersoBlueprint\n#doc (Manual) \"Two\" =>\nText 2.\n")
      (write (root / "blueprint" / "Ch2.lean")
        "import VersoBlueprint -- the stack\n#doc (Manual) \"Two\" =>\nText two.\n") (some "Ch2")
    flip "a Lean module of a path package one chapter imports (only that chapter)"
      (write (root / "pkg" / "Lib" / "A.lean") "theorem a : True := by trivial\n")
      (write (root / "pkg" / "Lib" / "A.lean") "theorem a : True := trivial\n") (some "Ch1")
    flip "lake-manifest.json (a package revision)" (write (root / "lake-manifest.json")
      "{\"version\": \"1.1.0\", \"packages\": [{\"type\": \"path\", \"name\": \"pkg\", \"dir\": \
        \"./pkg\"}, {\"type\": \"git\", \"name\": \"VersoBlueprint\", \"rev\": \"bbb\"}]}\n")
      (write (root / "lake-manifest.json")
      "{\"version\": \"1.1.0\", \"packages\": [{\"type\": \"path\", \"name\": \"pkg\", \"dir\": \
        \"./pkg\"}, {\"type\": \"git\", \"name\": \"VersoBlueprint\", \"rev\": \"aaa\"}]}\n") none
    flip "lean-toolchain" (write (root / "lean-toolchain") "leanprover/lean4:v4.35.0\n")
      (write (root / "lean-toolchain") "leanprover/lean4:v4.36.0\n") none
    flip "the lakefile"
      (write (root / "lakefile.toml")
      "name = \"bp\"\n\n[[lean_lib]]\nname = \"Book\"\nsrcDir = \"blueprint\"\n# x\n")
      (write (root / "lakefile.toml")
        "name = \"bp\"\n\n[[lean_lib]]\nname = \"Book\"\nsrcDir = \"blueprint\"\n") none
    flip "the generator" (write (root / "BlueprintMain.lean")
      "import VersoManual\nimport VersoBlueprint.PreviewManifest\nimport Book\n\ndef main (args : \
        List String) : IO UInt32 :=\n  Informal.PreviewManifest.blueprintMainWithPreviewData (%doc \
        Book) args -- x\n")
      (write (root / "BlueprintMain.lean")
      "import VersoManual\nimport VersoBlueprint.PreviewManifest\nimport Book\n\ndef main (args : \
        List String) : IO UInt32 :=\n  Informal.PreviewManifest.blueprintMainWithPreviewData (%doc \
        Book) args\n") none
    flip "the document module"
      (write (root / "blueprint" / "Book.lean")
      "import VersoBlueprint\nimport Ch1\nimport Ch2\n#doc (Manual) \"The Book\" =>\n")
      (write (root / "blueprint" / "Book.lean")
        "import VersoBlueprint\nimport Ch1\nimport Ch2\n#doc (Manual) \"Book\" =>\n") none
    let fpF ← compute ws info #["--reproducible"]
    check "fingerprint flips: the generator flags IDEiL passes"
      (fpF.total != fp1.total && fpF.global != fp1.global) ""
    let fpBack ← compute ws info #[]
    check "fingerprint: every input restored → the first fingerprint again"
      (fpBack.total == fp1.total) ""
    -- a newly imported file joins the closure
    write (root / "blueprint" / "Ch3.lean") "#doc (Manual) \"Three\" =>\n"
    write (root / "blueprint" / "Ch2.lean")
      "import VersoBlueprint -- the stack\nimport Ch3\n#doc (Manual) \"Two\" =>\nText two.\n"
    let fpN ← compute ws info #[]
    check "fingerprint: a file a changed chapter now imports joins (that chapter stale)"
      (fpN.files.any (·.path == "blueprint/Ch3.lean") &&
      staleChapters fp1.chapters fpN.chapters == #["Ch2"]) s!"{fpN.files.map (·.path)}"
    write (root / "blueprint" / "Ch2.lean")
      "import VersoBlueprint -- the stack\n#doc (Manual) \"Two\" =>\nText two.\n"
    -- check / commit / adopt (memory only: `disabled` is set by the test main)
    forget ws.root
    let v0 ← BlueprintCache.check ws info #[]
    check "check: no record and an input newer than the site → stale (all)"
      (v0 matches .stale _ true _) (verdictText v0)
    let fpC ← compute ws info #[]
    let ok ← commit ws info fpC #[]
    let v1 ← BlueprintCache.check ws info #[]
    check "check: after a commit → fresh" (ok && v1 == .fresh false) (verdictText v1)
    -- a lakefile.toml that Lake refuses: its source folders are not known, so the site is stale
    -- even right after a commit, and every check rebuilds it
    let lakefileText ← Ideil.Rt.IO.readFile (root / "lakefile.toml")
    write (root / "lakefile.toml") (lakefileText ++ "name = \"twice\"\n")
    let fpU ← compute ws info #[]
    let okU ← commit ws info fpU #[]
    let vU ← BlueprintCache.check ws info #[]
    check "check: a lakefile.toml that Lake refuses → its source folders not known, stale after a \
        commit" (!fpU.dirsKnown && okU && vU matches .stale _ true _) (verdictText vU)
    write (root / "lakefile.toml") lakefileText
    let okK ← commit ws info (← compute ws info #[]) #[]
    let vK ← BlueprintCache.check ws info #[]
    check "check: the lakefile.toml restored → fresh after a commit" (okK && vK == .fresh false)
      (verdictText vK)
    -- the status report's path: one fingerprint, then the verdict on it
    let recW ← load root
    let vW ← checkWith ws info #[] recW (← compute ws info #[] ((recW.map (·.files)).getD #[]))
    check "checkWith on a computed fingerprint: the verdict check gives" (vW == v1)
      (verdictText vW)
    IO.sleep 20
    write (root / "blueprint" / "Ch1.lean")
      "/- a comment -/\nmodule\npublic import VersoBlueprint\nimport Lib.A\n#doc (Manual) \"One\" \
      =>\nText 1.\n"
    let v2 ← BlueprintCache.check ws info #[]
    check "check: one chapter edited → stale [Ch1]"
      (v2 == .stale #["Ch1"] false "1 chapter changed") (verdictText v2)
    IO.sleep 20
    write (root / "_out" / "site" / "html-multi" / "-verso-data" / "blueprint-manifest.json")
      "{\"rebuilt\": 1}\n"
    let v3 ← BlueprintCache.check ws info #[]
    let v4 ← BlueprintCache.check ws info #[]
    check
      "check: the site rebuilt outside IDEiL after the edit → fresh (adopted), then recorded \
      (fresh)" (v3 == .fresh true && v4 == .fresh false)
      s!"{verdictText v3} {verdictText v4}"
    Ideil.Rt.IO.removeAll (root / "_out")
    let v5 ← BlueprintCache.check ws info #[]
    check "check: no site → missing" (v5 == .missing) (verdictText v5)
    mkSite root
    -- records in a cache directory, read back after a "restart" (memory cleared)
    withRtTempDir fun cdir => do
      let r : Record :=
        { total := fpC.total, global := fpC.global, top := fpC.top, chapters := fpC.chapters,
          site := (1, 2, 3), files := fpC.files }
      saveIn (some cdir) root r
      forget ws.root
      let back ← loadIn (some cdir) root
      let names ← Ideil.Rt.IO.listDir cdir
      check
        "cache: one JSON record per project (hash of its realpath), read back by a new process"
        ((back.map (·.total)) == some fpC.total && (back.map (·.site)) == some (1, 2, 3) &&
          names.size == 1 &&
          (names[0]!).endsWith ".json" && (back.map (·.files.size)) == some fpC.files.size)
            s!"{names}"
      forget ws.root
      let none_ ← loadIn none root
      check "cache: off (memory only) → nothing after a restart" none_.isNone ""
      let before ← Ideil.Rt.IO.listDir cdir
      saveIn none root r
      check "cache: off writes no file" ((← Ideil.Rt.IO.listDir cdir) == before &&
        (← dir).isNone) ""
    -- seeded from the record after a restart: nothing read
    let fpNow ← compute ws info #[]
    forget ws.root
    let fpS ← compute ws info #[] fpNow.files
    let fpCold ← (do forget ws.root; compute ws info #[])
    check
      "fingerprint after a restart, seeded with the record's files: nothing read (unseeded: \
      every file)"
      (fpS.total == fpNow.total && fpS.reads == 0 && fpCold.reads == fpNow.files.size)
        s!"{fpS.reads} {fpCold.reads}"
    -- page hashes
    let p0 ← pageHashes (root / "_out" / "site" / "html-multi")
    write (root / "_out" / "site" / "html-multi" / "One" / "index.html")
      "<html>one, rebuilt</html>\n"
    write (root / "_out" / "site" / "html-multi" / "Two" / "index.html") "<html>two</html>\n"
    let p1 ← pageHashes (root / "_out" / "site" / "html-multi")
    check
      "pageHashes / changedPages: only the page whose bytes changed (a rewrite with the same \
      bytes is not)"
      (p0.size == 3 && changedPages p0 p1 == #["One/index.html"])
        s!"{p0.map (·.1)} {changedPages p0 p1}"
  finally
    if let some ws ← find? root (toolchain := false) then forget ws.root
    Ideil.Rt.IO.removeAll root

private def auto (check : Check) : IO Unit := do
  let a : BpAuto := {}
  let a1 := a.noteSave 1000 true
  check "BpAuto: a save schedules the check 2 s later" (a1.due? == some 3000) ""
  check "BpAuto: an unrelated save or the setting off: nothing"
    ((a.noteSave 1000 false).due?.isNone &&
    ({ a with enabled := false }.noteSave 1000 true).due?.isNone) ""
  let a2 := a1.noteSave 2500 true
  check "BpAuto: another save restarts the debounce" (a2.due? == some 4500) ""
  let (a3, f3) := a2.tick 4000 false
  let (a4, f4) := a3.tick 4500 false
  check "BpAuto: not before the time; at the time the check fires once"
    (!f3 && f4 && a4.due?.isNone && a4.checking && !(a4.tick 9999 false).2) ""
  let (a5, f5) := a2.tick 5000 true
  check "BpAuto: due while a build runs → queued, no check now"
    (!f5 && a5.queued && a5.due?.isNone) ""
  let (a6, n6) := a5.buildEnded false
  check "BpAuto: the build ended with a check queued → check (one), the queue empty"
    (n6 == .check && !a6.queued && a6.checking) ""
  let (a7, n7) := { a5 with queuedForce := true }.buildEnded false
  check "BpAuto: Rebuild (force) queued → force first"
    (n7 == .force && !a7.queued && !a7.queuedForce) ""
  let (a8, n8) := { a5 with queuedForce := true }.buildEnded true
  check "BpAuto: cancelled → the queue dropped" (n8 == .nothing && !a8.queued && !a8.queuedForce)
    ""
  check "BpAuto: nothing queued → nothing" ((a.buildEnded false).2 == .nothing) ""

/-- A GUI state with the site served and a blueprint web tab at `Two/` (and one at the home page).
-/
def served : State × Nat × Nat :=
  let g := state true
  let g := { g with site := { dir := "/w/_out/site/html-multi", url? := some "http://127.0.0.1:9/" } }
  let (g, _) := g.openWebTab "http://127.0.0.1:9/" "Blueprint"
  let id1 := g.webNext - 1
  let (g, _) := g.openWebTab "http://127.0.0.1:9/Two/" "Two"
  let id2 := g.webNext - 1
  (g, id1, id2)

private def reducer (check : Check) : IO Unit := do
  let (g, home, two) := served
  -- Open
  let (o1, oc1) := evs { g with webTabs := #[], docs := (state true).docs }
    [.app (.command .blueprintOpen)]
  check "Open (site built, served): the web tab at once and a check (.opened)"
    (o1.curWeb?.isSome &&
    hasJob oc1 (· == .blueprintCheck "/w" .opened) && !oc1.contains (.blueprint .buildAuto))
      s!"{repr oc1}"
  let (_, oc2) := evs { g with blueprint := { g.blueprint with building := true } }
    [.app (.command .blueprintOpen)]
  check "Open while a build runs: no check" (!hasJob oc2 (· matches .blueprintCheck _ _)) ""
  -- fresh
  let (f1, fc1) := evs o1 [.app (.blueprintChecked .opened (.fresh false))]
  check "verdict fresh: no vbp (no Cmd.blueprint), freshness fresh, no Build panel"
    (f1.blueprint.freshness == .fresh &&
    !(fc1.any fun c => c matches .blueprint _) && !f1.build.visible &&
      f1.blueprint.freshLabel.isEmpty) s!"{repr fc1}"
  -- stale → background build
  let (s1, sc1) :=
    evs g
    [.app
    (.blueprintChecked .opened (.stale #["Chapters.Cayley", "Chapters.Main"] false
    "2 chapters changed"))]
  check
    "verdict stale: a background build (Cmd.blueprint .buildAuto, at utility), no Build panel, \
      the message says so"
    (sc1.contains (.blueprint .buildAuto) && !s1.build.visible && s1.blueprint.building &&
     s1.message.startsWith "The blueprint is out of date (Cayley, Main)") s1.message
  check "verdict stale: the status item says rebuilding: Cayley, Main"
    ((Chrome.blueprintItem (Chrome.bpOf s1)) == "▤ blueprint :9 · rebuilding: Cayley, Main")
    (Chrome.blueprintItem (Chrome.bpOf s1))
  let s1b := s1.applyEngineUpdate
    { build := some { lines := #["$ lake exe vbp build --verbose"], running := true,
                      summary := "vbp build: running 0.1 s", kind := .blueprint } }
  check "background rebuild: its Build panel output does not pop the panel up"
    (!s1b.build.visible && s1b.build.data.running) ""
  check "verdict stale: the banner on both blueprint tabs"
    (evals sc1 == #[(home, "banner-building"), (two, "banner-building")]) s!"{evals sc1}"
  -- the build ends: only the tab whose page changed reloads
  let endWith (s : State) (f : BlueprintFinished) : State × Array Cmd :=
    let s := s.applyEngineUpdate
      { blueprint := some { building? := some false, exit? := some (some f.exit),
                            finished? := some f } }
    evs s [.tick 10]
  let (e1, ec1) := endWith s1
    { seq := 1, exit := 0, pages := #["Two/index.html"], committed := true }
  check
    "build end (exit 0): fresh, the changed page's tab reloads keeping its place, the other \
    loses its banner"
    (e1.blueprint.freshness == .fresh && evals ec1 == #[(home, "banner-off"), (two, "keep-reload")]
      && e1.bpAuto.restore == #[two] &&
     e1.message.startsWith "Blueprint rebuilt: 1 page changed, 1 tab reloaded")
       s!"{evals ec1} {e1.message}"
  let (e2, ec2) := evs e1 [.app (.webEvent "done" two "http://127.0.0.1:9/Two/")]
  check "the reloaded page loaded: its scroll position is put back (once)"
    (evals ec2 == #[(two, "restore-scroll")] && e2.bpAuto.restore.isEmpty) s!"{evals ec2}"
  let (_, ec3) := evs e2 [.app (.webEvent "done" two "http://127.0.0.1:9/Two/")]
  check "a later load of a fresh site: no script" (evals ec3).isEmpty s!"{evals ec3}"
  let (_, ec4) := evs e1 [.tick 20]
  check "the same finished build is acted on once" (evals ec4).isEmpty ""
  -- failure, cancel
  let (x1, xc1) := endWith s1 { seq := 1, exit := 1 }
  check "build end (exit 1): the old site stays, rebuild failed banner, stale, message"
    (x1.blueprint.freshness == .stale #["Chapters.Cayley", "Chapters.Main"] &&
    evals xc1 == #[(home, "banner-failed"), (two, "banner-failed")] && x1.message.startsWith
      "Blueprint rebuild failed (exit 1)" &&
    (Chrome.blueprintItem (Chrome.bpOf x1)).endsWith "rebuild failed: stale Cayley, Main")
      s!"{x1.message} {Chrome.blueprintItem (Chrome.bpOf x1)}"
  -- the generator refused the project's Comparator files: the message line names the rule and,
  -- for the single-challenge layout, the fork's migration command
  let refusal (ls : Array String) : State :=
    { s1 with build := { s1.build with data := { s1.build.data with lines := ls } } }
  let head := "vbp build: the project's Comparator files do not follow the layout (see the \
    chapter \"Comparator challenges\" of the Verso Blueprint manual); 1 problem:"
  let (l1, _) := endWith (refusal #[head, "  Comparator/Challenge.lean: rule L1 (one folder per \
    challenge): the single-challenge layout …"]) { seq := 1, exit := 1 }
  let (l2, _) := endWith (refusal #[head, "  Comparator/Main/comparator.json: rule J3 (module \
    names): set it to \"Comparator.Main.Challenge\""]) { seq := 1, exit := 1 }
  check "build end refused by the Comparator layout check: the rule and the migration command"
    ((l1.message.splitOn "Comparator/Challenge.lean is in the single-challenge Comparator \
        layout").length == 2 &&
      (l1.message.splitOn ComparatorText.migrateCommand).length == 2 &&
      (l2.message.splitOn "(1 problem; the Build panel lists them): \
        Comparator/Main/comparator.json: rule J3").length == 2)
    s!"{l1.message} / {l2.message}"
  let queued := { s1 with bpAuto := { s1.bpAuto with queued := true } }
  let (c1, cc1) := endWith queued { seq := 1, exit := 130 }
  check "build cancelled (exit 130): stale, the queue dropped, no new check"
    (c1.blueprint.freshness matches .stale _ &&
    !c1.bpAuto.queued && !hasJob cc1 (· matches .blueprintCheck _ _) &&
      c1.bpAuto.failedExit?.isNone) s!"{repr cc1}"
  -- rebuild on save
  let sv := { g with nowMs := 1000, focus := .editor, active := 0 }
  let (v1, vc1) := evs sv [.key (.ctrl 's')]
  check "save of a .lean file while the site is served: the check is due 2 s later"
    (v1.bpAuto.due? == some 3000) s!"{repr v1.bpAuto.due?} {v1.message} {repr vc1}"
  let due := v1.bpAuto.due?.getD 0
  let (_, vc2) := evs v1 [.tick (due - 1)]
  let (v3, vc3) := evs v1 [.tick due]
  check "… no check before, one check (.auto) at the time"
    (!hasJob vc2 (· matches .blueprintCheck _ _) &&
    hasJob vc3 (· == .blueprintCheck "/w" .auto) && v3.bpAuto.checking) s!"{repr vc3}"
  let (v4, vc4) := evs v3 [.app (.blueprintChecked .auto (.fresh false))]
  check "… fresh (an unrelated file): no build" (!(vc4.any fun c => c matches .blueprint _) &&
    !v4.bpAuto.checking) ""
  let (v5, vc5) :=
    evs v3 [.app (.blueprintChecked .auto (.stale #["Ch1"] false "1 chapter changed"))]
  check "… stale: a background rebuild"
    (vc5.contains (.blueprint .buildAuto) && v5.message.startsWith "Rebuilding the blueprint (Ch1)")
    v5.message
  let (b1, bc1) := evs { v1 with blueprint := { v1.blueprint with building := true } } [.tick due]
  check "save due while a build runs: queued, no overlapping build"
    (b1.bpAuto.queued && !hasJob bc1 (· matches .blueprintCheck _ _) &&
    !bc1.contains (.blueprint .buildAuto)) ""
  let (_, bc2) := endWith b1 { seq := 1, exit := 0 }
  check "… the build ended: the queued check runs" (hasJob bc2 (· == .blueprintCheck "/w" .auto))
    s!"{repr bc2}"
  let (n1, _) := evs { g with site := {}, nowMs := 1000, focus := .editor, active := 0 }
    [.key (.ctrl 's')]
  check "save with no site served: nothing scheduled" n1.bpAuto.due?.isNone ""
  -- Rebuild (force)
  let (r1, rc1) := evs g [.app (.command .blueprintRebuildForce)]
  check "Rebuild (force): Cmd.blueprint .buildForce, the Build panel"
    (rc1.contains (.blueprint .buildForce) && r1.build.visible) ""
  let (r2, rc2) := evs { g with blueprint := { g.blueprint with building := true } }
    [.app (.command .blueprintRebuildForce)]
  check "Rebuild (force) while building: queued"
    (r2.bpAuto.queuedForce && !rc2.contains (.blueprint .buildForce)) r2.message
  let (_, rc3) := endWith r2 { seq := 1, exit := 0 }
  check "… then run when the build ends" (rc3.contains (.blueprint .buildForce)) s!"{repr rc3}"
  -- explicit Build found fresh by the bridge
  let (k1, _) := endWith { g with blueprint := { g.blueprint with building := true } }
    { seq := 1, exit := 0, skipped := true }
  check
    "Blueprint: Build with an up-to-date site (bridge: skipped): the message says nothing was \
    built"
    (k1.message.startsWith "The blueprint is up to date: nothing to build" &&
      k1.blueprint.freshness == .fresh) k1.message
  -- the toggle and its config key
  let (t1, _) := evs g [.app (.command .blueprintAutoRebuildToggle)]
  let (t2, _) := evs { t1 with nowMs := 1000, focus := .editor, active := 0 } [.key (.ctrl 's')]
  check "Toggle Rebuild on Save: off, a save schedules nothing"
    (!t1.bpAuto.enabled && t2.bpAuto.due?.isNone &&
    t1.message.startsWith "Blueprint: rebuild on save is off") t1.message
  check "config: blueprintAutoRebuild written once toggled, read back"
    (t1.uiConfig.blueprintAutoRebuild == some false && g.uiConfig.blueprintAutoRebuild == none &&
     (UIConfig.ofText t1.uiConfig.toText).blueprintAutoRebuild == some false &&
     (g.withConfig (some (some (UIConfig.ofText "blueprintAutoRebuild = off\n")))).bpAuto.enabled ==
       false) t1.uiConfig.toText
  -- the status item's menu
  let st := s1
  let menu := st.bpStatusMenu
  check
    "status item menu (rebuilding): the stale chapters, Cancel Build, Rebuild (force), Open, \
    the switch"
    ((menu.map (·.title)) == #["Stale: Chapters.Cayley", "Stale: Chapters.Main", "Rebuilding…",
      "Cancel Build", "Rebuild (force)", "Open", "Rebuild on Save: on"])
    s!"{menu.map (·.title)}"
  check "status item click: the menu while stale / rebuilding, else Open"
    ((st.bpStatusClick? 5 39).isSome && (f1.bpStatusClick? 5 39).isNone) ""
  -- the terminal: plain item
  check "terminal status item: blueprint · stale: Cayley"
    (Chrome.blueprintPlain { (state false).blueprint with freshLabel := "stale: Cayley" } ==
    "blueprint · stale: Cayley") ""
  -- scripts
  check "banner script: an id, the text as a JS string"
    ((RunBlueprintFresh.bannerJs "stale" "a \"b\" <c>").contains "ideil-bp-banner" &&
    (RunBlueprintFresh.jsStr "a\"b\n<") == "\"a\\\"b\\n\\u003c\"") ""

/-- The real projects, when there (`/tmp/noper5`, `/tmp/rok6`): compute (cold, then warm). A
timing unit: the timing stage of `scripts/qa.sh` runs it. -/
def realTiming (check : Check) : IO Unit := do
  for (name, dir) in [("Noperthedron", "/tmp/noper5"), ("Rokicki", "/tmp/rok6")] do
    unless ← Ideil.Rt.IO.fileExists (dir ++ "/lakefile.lean") <||> Ideil.Rt.IO.fileExists
      (dir ++ "/lakefile.toml") do continue
    let some ws ← find? dir | continue
    let some info ← ws.blueprint? | continue
    forget ws.root
    let c ← compute ws info #[]
    let w ← compute ws info #[]
    LeanTests.Support.boundCheck check s!"real {name}: fingerprint cold < 1 s" (.ofMs c.ms)
      (.ofMs 1000) s!"{c.files.size} files; warm {w.ms} ms" (strict := true)
    check s!"real {name}: fingerprint warm reads nothing, chapters found"
      (w.reads == 0 && c.total == w.total && c.chapters.size ≥ 5 && !c.generator.isEmpty)
        s!"warm {w.reads} read, {c.chapters.size} chapters"
    forget ws.root

/-- A site with the Project Stats page: the files the page reads and no chapter imports (the
README, the licence, a `comparator.json`, an unimported module such as a Comparator challenge,
any file in a challenge's folder `Comparator/<Name>/`) make it stale, naming the page; without
the page they do not count. -/
private def statsPage (check : Check) : IO Unit := do
  let root ← Ideil.Rt.IO.createTempDir
  try
    mkProject root
    write (root / "LICENSE") "Apache
"
    write (root / "Comparator" / "Main" / "Challenge.lean") "theorem c : True := trivial
"
    write (root / "Comparator" / "Main" / "comparator.json") "{}
"
    write (root / ".lake" / "packages" / "VersoBlueprint" / "src" / "VersoBlueprint" /
      "Commands" / "Stats.lean") "-- the page
"
    let some ws ← find? root | check "stats fixture project found" false ""; return
    let some info ← ws.blueprint? | check "stats fixture blueprint found" false ""; return
    forget ws.root
    let fp0 ← compute ws info #[]
    check "stats page: the page's inputs are one more chapter entry"
      (fp0.chapters.any (·.1 == statsChapter) &&
        ["README.md", "LICENSE", "Other.lean", "Comparator/Main/Challenge.lean",
          "Comparator/Main/comparator.json"].all fun p =>
          fp0.files.any (·.path == p)) s!"{fp0.chapters.map (·.1)}"
    let mut ok := true
    let mut detail := ""
    for (f, t) in [("README.md", "a new description\n"), ("LICENSE", "MIT\n"),
        ("Comparator/Main/Challenge.lean", "theorem c : 1 = 1 := rfl\n"),
        ("Comparator/Main/comparator.json", "{\"x\": 1}\n"), ("Comparator/Main/Notes.md", "x\n"),
        ("Other.lean", "theorem other : 2 = 2 := rfl\n"), ("comparator.json", "{}\n")] do
      let before ← compute ws info #[]
      write (root / f) t
      let after ← compute ws info #[]
      let stale := staleChapters before.chapters after.chapters
      if before.total == after.total || stale != #[statsChapter] then
        ok := false; detail := detail ++ s!"{f}: {stale} "
    check "stats page: README, licence, comparator.json, an unimported module, a file in a \
        challenge's folder make it stale"
      ok detail
    let off ← compute ws info #["--no-stats-page"]
    write (root / "README.md") "once more\n"
    let off2 ← compute ws info #["--no-stats-page"]
    check "stats page: turned off (--no-stats-page), those files do not count"
      (!off.chapters.any (·.1 == statsChapter) && off.total == off2.total) ""
  finally
    Ideil.Rt.IO.removeAll root

/-- The blueprint freshness checks. -/
def run (check : Check) : IO Unit := do
  pure1 check
  project check
  statsPage check
  auto check
  reducer check

end BlueprintFreshness
