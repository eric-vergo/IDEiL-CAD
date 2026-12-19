/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.AutoBlueprint
import Ideil.Project.CodeSite
import LeanTests.Support.Check
import LeanTests.Support.TempDir

/-!
# The auto-blueprint extractor

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`):

1. **Pure** (`pure'`, in every run): the cache directory's rules, the axiom classes and their order
   (the verso-blueprint fork's), the Verso documents, the path packages of a manifest, the
   script route's text.
2. **The fixture** (`fixture`, `ideil-engine-test --auto-blueprint` alone: it builds Lake
   projects): a copy of `tests/fixtures/autobp` built with IDEiL's toolchain;
   - restricted mode refuses the request and starts nothing;
   - a trusted run through the worker: the declarations, kinds, statuses (`sorry` here, depending
     on a `sorry`, an axiom, a compiler-trusted axiom), private declarations, an edge only through
     an auxiliary lemma, a `module` file's bodies, docstrings, positions, the `.ilean` uses, the
     two modules that declare one name;
   - the cache: a second run starts nothing; a rebuilt module is read again, the others not; a
     source module without build output is reported;
   - the script route under the other installed toolchains (4.34.1, 4.36.0-rc2), each skipped,
     named, when it is not installed.
3. **Plugins** (`plugins`, in the same lane): a copy of `tests/fixtures/autobp-plugin`, whose
   precompiled library's initialiser runs only natively: the extraction runs on the
   shared-runtime worker with the library as a plugin, and the built-in engine (an
   `ideil-engine --auto-blueprint` child with `IDEIL_WORKER_RUNTIME=builtin`) fails on it.
4. **Statements** (`statements`, in the same lane): a copy of `tests/fixtures/codesite-stmt`, the
   informal statements of the generated site (`CodeSiteStatements.gather`): the leanblueprint
   TeX wins over an attribute and a docstring, an attribute over a docstring, a docstring only
   with math; the TeX macros as the prelude; TeX outside the blueprint folder (an `\input` and a
   symbolic link) never read; a hostile statement's HTML escaped; the data's `statement` and
   `texPrelude` fields; the files read recorded, so a generated site is stale once a TeX statement
   is edited (a stand-in generator).
5. **The Comparator challenges** (`challenge`, in the same lane): a copy of
   `tests/fixtures/codesite-challenge`, two challenges in the folder layout (`Comparator/Main/`,
   `Comparator/Second/`) whose challenge library is not a default target, with a stand-in
   generator: the challenges are the real folders with a challenge's name holding
   `Challenge.lean`; both statements edited after the theorem's name and the default targets
   built, generation builds both challenges before the generator compares them; each challenge,
   not its solution, is left out of the data (both declare the theorem); one challenge that does
   not build leaves the other compared and the message names it; when none builds none is
   compared and every band says why; Comparator files off the layout (a folder with another name,
   the single-challenge layout) stop the generation before anything is built, the message naming
   the rule and, for the single-challenge layout, the fork's migration command; a data file that
   cannot be written stops the generation; a restricted folder builds nothing; a generation killed
   while it holds the project's lock (an `ideil-engine --code-site` child) leaves it free: the
   next one starts at once.
6. **Module docstrings** (`moduleDocs`, in the same lane): a copy of
   `tests/fixtures/codesite-moddoc`, whose module docstring holds text that looks like inline HTML
   and Verso's display math: with a real generator (`realGenerator?`) the site is generated, the
   text shown as text and the math as a formula; a generator that fails is named with its last
   output line.
7. **The real generator's layout check** (`realLayoutCheck`, in the same lane): the challenge
   fixture passes it; moved back to the single-challenge layout it is refused before anything is
   built, the message naming rule L1 and the fork's migration command; the fork's migration, run
   as Blueprint: Migrate Comparator Layout… runs it, lists the moves in its dry run without
   making them, then makes them, and the layout check passes.
-/

namespace LeanTests.AutoBlueprint

open LeanTests.Support (Check)
open Ideil.Project Ideil.Project.AutoBlueprint
open Ideil.Project.AutoBlueprintCore (Node)

/-- elan's home (`Ideil.Rt.elanHome?`), or a folder that does not exist. -/
def elanHome : IO System.FilePath := return (← Ideil.Rt.elanHome?).getD "/nonexistent-elan"

/-- `check` with an empty detail by default. -/
def ck (check : Check) (name : String) (ok : Bool) (detail : String := "") : IO Unit :=
  check name ok detail

/-! ## 1. Pure -/

/-- The pure checks. -/
def pure' (check : Check) : IO Unit := do
  ck check "autobp dirFor: IDEIL_AUTOBP=<dir> / off"
    (dirFor (some "/c") none (some "/h") none true == some "/c" &&
      dirFor (some "off") none (some "/h") none true == none)
  ck check "autobp dirFor: IDEIL_HOME, IDEIL_CONFIG, the macOS cache folder"
    (dirFor none none (some "/h") none true (some "/ih") ==
        some (("/ih" : System.FilePath) / "autobp") &&
      dirFor none (some "/x/config") (some "/h") none true ==
        some (("/x" : System.FilePath) / "autobp") &&
      dirFor none (some "off") (some "/h") none true == none &&
      dirFor none none (some "/h") none true ==
        some (("/h" : System.FilePath) / "Library" / "Caches" / "ideil-cad" / "autobp"))
  ck check "autobp axiom classes: the fork's four, sorry first, the standard three last"
    (AutoBlueprintCore.axiomClass ``sorryAx == "sorry" &&
      AutoBlueprintCore.axiomClass ``propext == "standard" &&
      AutoBlueprintCore.axiomClass `foo._native.native_decide.ax_1_1 == "compiler-trusted" &&
      AutoBlueprintCore.axiomClass `my_axiom == "other" &&
      AutoBlueprintCore.sortAxioms #[``propext, `x._native.d.ax_1, `my_axiom, ``sorryAx,
          ``propext] == #[``sorryAx, `my_axiom, `x._native.d.ax_1, ``propext])
  let mk (n : Lean.Name) (imports : Array Lean.Name) : Mod :=
    { file := { module := n, ilean := "", source := "", pkgDir := "", package := "" }
      package := "", imports, declared := #[], ilean := none }
  let docs := closeOver #[mk `A #[`Mathlib], mk `B #[`VersoBlueprint], mk `C #[`B],
    mk `D #[`A]] fun n => isVersoModule n
  ck check "autobp documents: a module importing Verso, and one importing such a module"
    (docs.contains `B && docs.contains `C && !docs.contains `A && !docs.contains `D &&
      isVersoModule `VersoManual.Doc && !isVersoModule `Mathlib.Data)
  let manifest := "{\"packages\":[{\"type\":\"git\",\"name\":\"mathlib\"},\
    {\"type\":\"path\",\"name\":\"Lib\",\"dir\":\"./Lib\"}]}"
  ck check "autobp path packages: only the manifest's path entries, below the root"
    (pathPackages "/r" manifest == #[{ name := "Lib", dir := ("/r" : System.FilePath) / "Lib" }])
  ck check "autobp script route: the extractor's own text with a main"
    (coreSource.startsWith "/-\nReleased under Apache 2.0" &&
      (scriptText.splitOn "def formatTag").length == 2 &&
      (scriptText.splitOn "unsafe def main").length == 2)

/-! ## 2. The fixture -/

/-- `lake build` in `dir` with toolchain `t`'s own Lake (full path, never elan's default);
`false` when the toolchain is not installed or the build failed. -/
def build (t : String) (dir : System.FilePath) : IO Bool := do
  let lake := (← elanHome) / "toolchains" / elanDirName t / "bin" / "lake"
  unless ← lake.pathExists do return false
  let o ← IO.Process.output { cmd := lake.toString, args := #["build"], cwd := some dir }
  if o.exitCode != 0 then IO.eprintln s!"lake build ({t}) in {dir}:\n{o.stdout}\n{o.stderr}"
  return o.exitCode == 0

/-- A copy of the fixture `name` (`tests/fixtures/<name>`) in `dir` with toolchain `t`. -/
def copyFixture (dir : System.FilePath) (t : String) (name : String := "autobp") : IO Unit := do
  let o ← IO.Process.output
    { cmd := "cp", args := #["-R", s!"tests/fixtures/{name}/.", dir.toString] }
  if o.exitCode != 0 then throw (IO.userError s!"cp: {o.stderr}")
  IO.FS.writeFile (dir / "lean-toolchain") (t ++ "\n")

/-- The node named `n` in `es`. -/
def node? (es : Array Entry) (n : String) : Option Node :=
  es.findSome? fun e => e.data.nodes.find? (·.name.toString == n)

/-- The status of node `n`, `""` when there is none. -/
def statusOf (es : Array Entry) (n : String) : String := ((node? es n).map (·.status)).getD ""

/-- Whether node `n` uses `m` with edge kind `k`. -/
def uses (es : Array Entry) (n m k : String) : Bool :=
  (node? es n).any fun x => x.uses.any fun u => u.name.toString == m && u.kind == k

/-- The checks on a built copy of the fixture (see the module docstring). -/
def fixture (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let proj := tmp / "proj"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain
  let built ← build ideilToolchain proj
  ck check "autobp fixture: built with IDEiL's toolchain" built
  unless built do return
  let cache := tmp / "cache"
  -- restricted mode: nothing runs
  let old ← Trust.override.get
  let empty := tmp / "trust-empty"
  IO.FS.writeFile empty ""
  Trust.override.set (some (.store (some empty)))
  let (r0, e0) ← try run proj {} (some (some cache)) finally Trust.override.set old
  ck check "autobp restricted: refused, no data, nothing written"
    (r0.refused && !r0.ok && e0.isEmpty && r0.route.isEmpty &&
      (r0.message.splitOn "Restricted mode").length == 2 && !(← cache.pathExists))
    s!"{repr r0}"
  -- trusted: through a worker
  let (s, es) ← run proj {} (some (some cache))
  ck check "autobp worker run: ok, every module read by the worker"
    (s.ok && s.route.startsWith "worker (" && s.extracted == 4 && s.cached == 0 &&
      s.unbuilt.isEmpty)
    s!"{repr s}"
  ck check "autobp counts: 19 declarations, 8 statement and 6 proof edges"
    (s.declarations == 19 && s.statementEdges == 8 && s.proofEdges == 6 && s.sorryHere == 1 &&
      s.dependsOnSorry == 1) s!"{repr s}"
  ck check "autobp skipped: the second module declaring a name, and its importer"
    (s.skipped.map (·.1) == #[`AutoBpFix.Dup2, `AutoBpFix.Dup3] &&
      (s.skipped[0]!.2.splitOn "dupName").length == 2) s!"{repr s.skipped}"
  ck check "autobp status: sorry here, depending on a sorry, an axiom, proved"
    (statusOf es "open_question" == "sorry-here" && statusOf es "uses_open" == "depends-on-sorry" &&
      statusOf es "my_axiom" == "axiom" && statusOf es "uses_axiom" == "proved" &&
      uses es "uses_open" "open_question" "proof")
  ck check "autobp axioms: the project's axiom as other, native_decide's as compiler-trusted"
    ((node? es "uses_axiom").any
        (·.axioms.any fun a => a.name == `my_axiom && a.«class» == "other") &&
      (node? es "by_native").any (·.axioms.any (·.«class» == "compiler-trusted")) &&
      (node? es "open_question").any (·.axioms.any (·.«class» == "sorry")))
  let hidden := (node? es "_private.AutoBpFix.Sorry.0.hidden").any fun n =>
    n.isPrivate && n.display == `hidden && n.signature.startsWith "hidden :"
  ck check "autobp private: a node under its private name, shown and printed as written"
    (hidden && uses es "uses_hidden" "_private.AutoBpFix.Sorry.0.hidden" "proof")
  ck check "autobp helpers: an edge reached only through an auxiliary lemma"
    (uses es "first" "two_ne" "proof" && uses es "first" "safeHead" "proof")
  ck check "autobp kinds: inductive, structure, class, instance; companions are not nodes"
    ((node? es "Tree").any (·.kind == "inductive") &&
      (node? es "Point").any (·.kind == "structure") &&
      (node? es "HasSize").any (·.kind == "class") &&
      (node? es "instHasSizeTree").any (·.kind == "instance") &&
      ["Tree.node", "Tree.rec", "Tree.casesOn", "Point.x", "Point.mk", "HasSize.size"].all
        fun n => (node? es n).isNone)
  ck check "autobp module file: bodies read, statement edges, simp attribute"
    (statusOf es "Tree.size_pos" == "proved" && uses es "Tree.size_pos" "Tree.size" "statement" &&
      (node? es "Point.origin_x").any (·.attrs.contains "simp"))
  ck check "autobp docstring and position (0-based line, UTF-16 column)"
    ((node? es "open_question").any fun n =>
      n.doc.any (·.startsWith "Not proved yet.") &&
        n.selection.any fun r => r.start.line == 3 && r.start.character == 8)
  let sorryE := es.find? (·.module == `AutoBpFix.Sorry)
  ck check "autobp uses from the .ilean file"
    (sorryE.any fun e => e.source == "AutoBpFix/Sorry.lean" &&
      e.refs.any fun r => r.name == "open_question" && r.range.start.line == 5 &&
        r.parent == some "uses_open") s!"{repr (sorryE.map (·.refs))}"
  -- the source excerpts' highlighting: what each declaration's source mentions, and the hovers
  ck check "autobp occurrences: the declaration's own name and the constants its source mentions"
    ((node? es "Tree.size_pos").any fun n =>
      n.occurrences.any (fun o => o.name == `Tree.size_pos && o.isDef) &&
        n.occurrences.any (fun o => o.name == `Tree.size && !o.isDef) &&
        n.occurrences.any (fun o => o.name == `Tree) &&
        n.occurrences.all fun o => n.range.any fun r => r.start.line ≤ o.range.start.line &&
          o.range.start.line ≤ r.end.line)
    s!"{repr ((node? es "Tree.size_pos").map (·.occurrences))}"
  let basicE := es.find? (·.module == `AutoBpFix.Basic)
  ck check "autobp hovers: each mentioned constant once, with its signature and docstring"
    (basicE.any fun e =>
      let hs := e.data.hovers
      hs.any (fun h => h.name == `Tree.size && (h.signature.splitOn "Tree → Nat").length > 1 &&
          h.doc.any (·.startsWith "The number of nodes and leaves.")) &&
        hs.any (fun h => h.name == `Nat) &&
        (hs.map (·.name.toString)).toList.eraseDups.length == hs.size)
    s!"{repr (basicE.map (·.data.hovers.map (·.name)))}"
  let pdir := projectDir cache (← ConfigDir.canonical proj.toString)
  let index ← ConfigDir.readText? (pdir / "index.json")
  ck check "autobp cache: index and module files written"
    (index.any (fun t => (t.splitOn indexTag).length == 2) &&
      (← (pdir / "modules" / "AutoBpFix.Sorry.json").pathExists))
  -- the cache: nothing starts when nothing changed
  let (s2, es2) ← run proj {} (some (some cache))
  ck check "autobp cache: a second run reads no module"
    (s2.ok && s2.route == "cache" && s2.extracted == 0 && s2.cached == 4 &&
      s2.declarations == 19 && statusOf es2 "uses_open" == "depends-on-sorry") s!"{repr s2}"
  -- a changed module is read again, the others are not
  let src := proj / "AutoBpFix" / "Sorry.lean"
  let text ← IO.FS.readFile src
  IO.FS.writeFile src (text.replace "n + 0 = n := by sorry" "n + 0 = n := by simp")
  let rebuilt ← build ideilToolchain proj
  let (s3, es3) ← run proj {} (some (some cache))
  ck check "autobp cache: the rebuilt module read again, the unchanged ones kept"
    (rebuilt && s3.ok && s3.route.startsWith "worker (" && s3.extracted ≥ 1 && s3.cached ≥ 2 &&
      statusOf es3 "open_question" == "proved" && statusOf es3 "uses_open" == "proved")
    s!"{repr s3}"
  IO.FS.writeFile (proj / "AutoBpFix" / "Later.lean") "theorem later : True := trivial\n"
  let (s4, _) ← run proj {} (some (some cache))
  ck check "autobp unbuilt: a source module without build output is reported"
    (s4.ok && s4.unbuilt == #[`AutoBpFix.Later] && s4.extracted == 0) s!"{repr s4}"
  -- the script route under the other installed toolchains
  let names := (es.foldl (fun acc e => acc ++ e.data.nodes.map (·.name.toString)) #[]).qsort (· < ·)
  for t in ["leanprover/lean4:v4.34.1", "leanprover/lean4:v4.36.0-rc2"] do
    let lake := (← elanHome) / "toolchains" / elanDirName t / "bin" / "lake"
    unless ← lake.pathExists do
      IO.println s!"skipped: autobp script route under {t} (not installed)"
      continue
    let d := tmp / s!"proj-{elanDirName t}"
    IO.FS.createDirAll d
    copyFixture d t
    let ok ← build t d
    let (st, et) ← run d {} (some none)
    let namesT := (et.foldl (fun acc e => acc ++ e.data.nodes.map (·.name.toString)) #[]).qsort
      (· < ·)
    ck check s!"autobp script route under {t}: the same declarations and statuses"
      (ok && st.ok && st.route == s!"lean --run ({t})" && namesT == names &&
        statusOf et "open_question" == "sorry-here" && uses et "first" "two_ne" "proof" &&
        (node? et "Tree.size_pos").any (·.occurrences.any (·.name == `Tree.size)))
      s!"{repr st} {namesT}"

/-! ## 3. Plugins -/

/-- The checks on a built copy of the plugin fixture (see the module docstring). -/
def plugins (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let proj := tmp / "plug"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "autobp-plugin"
  let built ← build ideilToolchain proj
  ck check "autobp plugins: the fixture built (a precompiled library)" built
  unless built do return
  let (s, es) ← run proj {} (some none)
  let shared := s.route.startsWith "worker (shared runtime, " && !s.route.endsWith " 0 plugins)"
  ck check "autobp plugins: the shared-runtime worker imports with the project's plugins"
    (s.ok && shared && (node? es "answer_pos").isSome && (node? es "answer_ne_zero").isSome &&
      uses es "answer_ne_zero" "answer_pos" "proof") s!"{repr s}"
  -- the built-in engine interprets the initialiser, which needs the library's compiled code; the
  -- engine is not a test build (it ignores `IDEIL_TRUST`), so the project is trusted in a scratch
  -- settings folder's `trust` file, where the shipped engine reads its records
  let real ← ConfigDir.canonical proj.toString
  let home := tmp / "home"
  IO.FS.createDirAll home
  IO.FS.writeFile (home / "trust") (Ideil.UI.TrustStore.add "" real)
  let exe ← Ideil.Engine.Supervised.findWorker
  let env := #[("IDEIL_WORKER_RUNTIME", some "builtin"), ("IDEIL_HOME", some home.toString),
    ("IDEIL_AUTOBP", some "off")]
  let o ← IO.Process.output
    { cmd := exe, args := #["--auto-blueprint", proj.toString, "--force"], env }
  ck check "autobp plugins: the built-in engine cannot run the initialiser (what plugins give)"
    (o.exitCode == 2 && (o.stdout.splitOn "route: worker (built-in)").length == 2 &&
      (o.stdout.splitOn "native implementation").length > 1) s!"{o.exitCode} {o.stdout}"

/-- A stand-in for the site generator: it writes a Project Stats page with a headline card per
Comparator challenge (`Comparator/<Name>/Challenge.lean`) that, when it compares (no
`--no-comparator`, no `--challenge-not-built`), shows the challenge's statement as its source states
it now and the `.hash` Lake recorded for the compiled challenge it would compare; told the
challenges were not built, that and the reason; without the comparison, the paragraph a page
without a headline shows. Its `comparator-check` refuses the single-challenge layout with the
generator's sentence and a rule line, and a folder `Comparator/Bad name` with another rule's line,
as the generator's check does. Its arguments go to `args.txt` beside it. -/
def standInGenerator (dir : System.FilePath) : IO Ideil.Project.SiteGenerator.Generator := do
  let sh := dir / "gen.sh"
  IO.FS.writeFile sh s!"#!/bin/sh
if [ \"$1\" = comparator-check ]; then
  n=0; lines=''
  if [ -e Comparator/Challenge.lean ] || [ -e comparator.json ]; then
    n=$((n+1)); lines=\"$lines
  Comparator/Challenge.lean: rule L1 (one folder per challenge): the single-challenge layout\"
  fi
  if [ -e 'Comparator/Bad name' ]; then
    n=$((n+1)); lines=\"$lines
  Comparator/Bad name: rule L3 (challenge folder names): rename Bad name\"
  fi
  [ $n -eq 0 ] && exit 0
  head=\"vbp comparator-check: the project's Comparator files do not follow the layout\"
  echo \"$head; $n problems:$lines\" >&2
  exit 1
fi
echo \"$*\" > '{dir}/args.txt'
out=''; root=''; why=''
while [ $# -gt 0 ]; do
  case \"$1\" in --output) out=\"$2\"; shift;; --root) root=\"$2\"; shift;;
    --challenge-not-built) why=\"$2\"; shift;; esac; shift
done
mkdir -p \"$out/html-multi/Project-Stats\"
echo '<html></html>' > \"$out/html-multi/index.html\"
card=''
for c in \"$root\"/Comparator/*/Challenge.lean; do
  [ -e \"$c\" ] || continue
  name=\"$(basename \"$(dirname \"$c\")\")\"
  case \"$(cat '{dir}/args.txt')\" in
  *--no-comparator*) card='<p class=\"bp_stats_headline_hint\">No headline result.</p>' ;;
  *--challenge-not-built*)
    card=\"$card<p class=\\\"bp_stats_headline_unavailable\\\" data-challenge=\\\"$name\\\">\"
    card=\"$card Not compared: The challenge module has not been built. ($why)</p>\" ;;
  *) st=\"$(grep '^theorem' \"$c\")\"
     h=\"$(cat \"$root/.lake/build/lib/lean/Comparator/$name/Challenge.olean.hash\" 2>/dev/null)\"
     card=\"$card<div class=\\\"bp_stats_theorem\\\" data-challenge=\\\"$name\\\"\"
     card=\"$card data-olean=\\\"$h\\\"><pre>$st</pre></div>\" ;;
  esac
done
echo \"<html><body>$card</body></html>\" > \"$out/html-multi/Project-Stats/index.html\"
"
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", sh.toString] }
  return { cmd := sh, origin := .variable }

/-! ## 4. Statements -/

/-- The checks on a built copy of the statements fixture (see the module docstring). -/
def statements (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let proj := tmp / "stmt"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-stmt"
  let built ← build ideilToolchain proj
  ck check "statements: the fixture built" built
  unless built do return
  -- a TeX file reached through a link out of the blueprint folder is not read either
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (proj / "outside.tex").toString,
    (proj / "blueprint" / "src" / "chapters" / "link.tex").toString] }
  let (s, es) ← run proj {} (some none)
  ck check "statements: extracted" s.ok s!"{repr s}"
  let g ← Ideil.Project.CodeSiteStatements.gather proj es
  let st (n : String) := g.statements.get? s!"StmtFix.{n}"
  let src (n : String) : String := ((st n).map (·.source.name)).getD "none"
  ck check "statements: the TeX blueprint wins over an attribute and a docstring"
    ((st "tex_thm").any fun x => x.source.name == "tex" && x.title == some "One and one" &&
      (x.text.splitOn "$\\R$").length == 2 && (x.text.splitOn "*everyone*").length == 2 &&
      x.proof == some "By computation.") s!"{repr (st "tex_thm")}"
  ck check "statements: an attribute's statement, title and proof win over a docstring"
    ((st "attr_def").any fun x => x.source.name == "attribute" && x.title == some "Doubling" &&
      (x.text.splitOn "$$d(x) = 2x.$$").length == 2 && x.proof == some "Immediate.")
    s!"{repr (st "attr_def")}"
  ck check "statements: a docstring with math is a statement, one without is not"
    (src "doc_thm" == "docstring" && src "plain_thm" == "none") s!"{src "plain_thm"}"
  ck check "statements: TeX outside the blueprint folder (an input, a link) is never read"
    ((st "plain_thm").isNone && !g.statements.contains "StmtFix.not_a_declaration") ""
  ck check "statements: a hostile statement's HTML is escaped, its script link dropped"
    ((st "hostile").any fun x => (x.text.splitOn "\\<script\\>").length == 2 &&
      (x.text.splitOn "javascript").length == 1 && (x.text.splitOn "\\textdollar{}").length == 2)
    s!"{repr (st "hostile")}"
  ck check "statements: the counts per source"
    (g.counts.tex == 1 && g.counts.attr == 2 && g.counts.docstring == 1 && g.counts.manifest == 0)
    s!"{repr g.counts}"
  ck check "statements: the TeX macros as KaTeX definitions"
    ((g.prelude.splitOn "\\def\\R{\\mathbb{R}}").length == 2 &&
      (g.prelude.splitOn "\\def\\twice{\\operatorname{twice}}").length == 2) g.prelude
  let data := (Ideil.Project.CodeSite.dataJson "t" s es g).compress
  ck check "statements: the generator's data has the statement and the prelude"
    ((data.splitOn "\"source\":\"tex\"").length == 2 &&
      (data.splitOn "\"texPrelude\":\"\\\\def\\\\R").length == 2) ""
  -- what the statements were read from is recorded, and an edit of a TeX statement is seen
  let content ← ConfigDir.canonical (proj / "blueprint" / "src" / "content.tex").toString
  ck check "statements: the files read are the TeX files and the Verso blueprint's manifest"
    (g.read.any (·.toString == content) &&
      g.read.any (·.fileName == some "blueprint-manifest.json") &&
      !g.read.any (·.fileName == some "outside.tex")) s!"{g.read}"
  let gen ← standInGenerator tmp
  let cache := tmp / "cache"
  let r ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let folder ← CodeSite.folderIn cache proj
  let fresh ← CodeSite.check proj (some folder) (gen? := some gen)
  IO.sleep 20
  let tex := proj / "blueprint" / "src" / "content.tex"
  IO.FS.writeFile tex ((← IO.FS.readFile tex) ++ "\n% edited\n")
  let stale ← CodeSite.check proj (some folder) (gen? := some gen)
  ck check "statements: a generated site is stale once a TeX statement is edited"
    (r.ok && fresh == none &&
      stale == some (.statementsChanged "content.tex"))
    s!"{repr r} {repr fresh} {repr stale}"

/-! ## 5. The Comparator challenge -/

/-- `lake build <args>` in `dir` with IDEiL's toolchain's own Lake; whether it succeeded. -/
def lakeIn (dir : System.FilePath) (args : Array String) : IO Bool := do
  let lake := (← elanHome) / "toolchains" / elanDirName ideilToolchain / "bin" / "lake"
  let o ← IO.Process.output { cmd := lake.toString, args := #["build"] ++ args, cwd := some dir }
  return o.exitCode == 0

/-- The Project Stats page of the site `r` generated (`""` when there is none). -/
def statsOf (r : CodeSite.Result) : IO String := do
  let some d := r.dir? | return ""
  try IO.FS.readFile (d / "Project-Stats" / "index.html") catch _ => return ""

/-- The checks on a built copy of the challenge fixture (see the module docstring). -/
def challenge (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "chal"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-challenge"
  let main := `Comparator.Main.Challenge
  let second := `Comparator.Second.Challenge
  let built := (← lakeIn proj #[]) && (← lakeIn proj #[main.toString, second.toString])
  ck check "challenge: the fixture and its two challenges built" built
  unless built do return
  let gen ← standInGenerator tmp
  let cache := tmp / "cache"
  let src := proj / "Comparator" / "Main" / "Challenge.lean"
  let src2 := proj / "Comparator" / "Second" / "Challenge.lean"
  let lib := proj / ".lake" / "build" / "lib" / "lean" / "Comparator"
  let hashFile := lib / "Main" / "Challenge.olean.hash"
  let hashFile2 := lib / "Second" / "Challenge.olean.hash"
  -- what is a challenge: a real folder with a challenge's name holding Challenge.lean
  IO.FS.createDirAll (proj / "Comparator" / "Bad name")
  IO.FS.writeFile (proj / "Comparator" / "Bad name" / "Challenge.lean") ""
  IO.FS.createDirAll (proj / "Comparator" / "Empty")
  let found := (← CodeSite.challengesOf proj).map (·.name)
  Ideil.Rt.IO.removeAll (proj / "Comparator" / "Bad name")
  Ideil.Rt.IO.removeAll (proj / "Comparator" / "Empty")
  ck check "challenge: the challenges are the folders Comparator/<Name>/ with a Challenge.lean"
    (found == #["Main", "Second"] && ComparatorLayout.isChallengeName "Main2" &&
      !ComparatorLayout.isChallengeName "main" && !ComparatorLayout.isChallengeName "Bad name" &&
      !ComparatorLayout.isChallengeName "Ünicode" &&
      !ComparatorLayout.isChallengeName (String.ofList (List.replicate 65 'A')) &&
      ComparatorLayout.challengeModuleOf "Main" == main &&
      ComparatorLayout.solutionModuleOf "Main" == `Comparator.Main.Solution &&
      (← CodeSite.challengeSources proj) == #[src, src2]) s!"{found}"
  -- both statements edited after the theorem's name; the default build leaves the challenges
  let h1 ← IO.FS.readFile hashFile
  let g1 ← IO.FS.readFile hashFile2
  IO.FS.writeFile src ((← IO.FS.readFile src).replace "chal_thm : 1 = 1" "chal_thm : 2 = 2")
  IO.FS.writeFile src2 ((← IO.FS.readFile src2).replace "second_thm : 2 = 2" "second_thm : 3 = 3")
  let defaultBuilt ← lakeIn proj #[]
  let h1' ← IO.FS.readFile hashFile
  let r ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let h2 ← IO.FS.readFile hashFile
  let g2 ← IO.FS.readFile hashFile2
  let page ← statsOf r
  let args ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: generating builds every edited challenge before the generator compares"
    (defaultBuilt && h1' == h1 && r.ok && h2 != h1 && g2 != g1 &&
      (page.splitOn s!"data-olean=\"{h2}\"").length == 2 &&
      (page.splitOn s!"data-olean=\"{g2}\"").length == 2 &&
      (page.splitOn "chal_thm : 2 = 2").length == 2 &&
      (page.splitOn "second_thm : 3 = 3").length == 2 &&
      (args.splitOn "--no-comparator").length == 1 &&
      (args.splitOn "--challenge-not-built").length == 1)
    s!"{repr r} {page} {args}"
  -- each challenge and its solution declare one theorem: the challenges are the ones left out
  let data ← IO.FS.readFile ((← CodeSite.folderIn cache proj) / "code-site.json")
  let skipped := (← AutoBlueprint.plan proj).skipped
  let why (m : Lean.Name) := (skipped.find? (·.1 == m)).map (·.2)
  ck check "challenge: of each challenge and its solution, the challenge is left out, not counted"
    (why main == some "a Comparator challenge, sorry by design: \
        Comparator.Main.Solution states its theorems" &&
      why second == some "a Comparator challenge, sorry by design: \
        Comparator.Second.Solution states its theorems" &&
      (data.splitOn "\"module\":\"Comparator.Main.Solution\"").length == 2 &&
      (data.splitOn "\"module\":\"Comparator.Second.Solution\"").length == 2 &&
      (data.splitOn "sorry-here").length == 1 && (data.splitOn "sorryAx").length == 1)
    s!"{repr skipped} {data.take 600}"
  -- the files of a challenge's earlier build left where its source no longer is (a challenge moved
  -- into its folder): not the project's code
  for ext in ["olean", "ilean"] do
    IO.FS.writeBinFile (lib / s!"Old.{ext}")
      (← IO.FS.readBinFile (lib / "Main" / s!"Challenge.{ext}"))
  let plan2 ← AutoBlueprint.plan proj
  for ext in ["olean", "ilean"] do IO.FS.removeFile (lib / s!"Old.{ext}")
  ck check "challenge: a compiled Comparator module whose source is gone is left out, named"
    (plan2.skipped.any (· == (`Comparator.Old, "a compiled Comparator module whose source file is \
        gone")) && !plan2.code.any (·.file.module == `Comparator.Old) &&
      plan2.code.any (·.file.module == `Comparator.Main.Solution)) s!"{repr plan2.skipped}"
  -- one challenge that does not build: every challenge compared, the generator holds that one
  -- to its source (its band says it was not compared), and the message names it
  IO.FS.writeFile src2
    ((← IO.FS.readFile src2).replace "second_thm : 3 = 3" "second_thm : 3 = = 3")
  let r1 ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let args1 ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: one challenge that does not build leaves the other compared"
    (r1.ok && (args1.splitOn "--challenge-not-built").length == 1 &&
      (args1.splitOn "--no-comparator").length == 1 &&
      (r1.message.splitOn "not built, so not compared on its band: \
        Comparator.Second.Challenge: lake build failed").length == 2 &&
      (r1.message.splitOn "Comparator.Main.Challenge:").length == 1) s!"{repr r1} {args1}"
  -- no challenge that builds: no comparison, and every band says why
  IO.FS.writeFile src ((← IO.FS.readFile src).replace "chal_thm : 2 = 2" "chal_thm : 2 = = 2")
  let r2 ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let page2 ← statsOf r2
  let args2 ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: when no challenge builds none is compared, and the page says why"
    (r2.ok && (r2.message.splitOn "the headline was not compared").length == 2 &&
      (args2.splitOn "--challenge-not-built Comparator.Main.Challenge: lake build failed").length
        == 2 &&
      (args2.splitOn "; Comparator.Second.Challenge: lake build failed").length == 2 &&
      (page2.splitOn "Not compared: The challenge module has not been built. \
        (Comparator.Main.Challenge: lake build failed").length == 3 &&
      (page2.splitOn "proved").length == 1) s!"{repr r2} {page2}"
  -- a generator that does not know `--challenge-not-built` is run again with `--no-comparator`
  let old := tmp / "old-gen.sh"
  IO.FS.writeFile old ("#!/bin/sh\ncase \"$*\" in *--challenge-not-built*)\n" ++
    "  echo \"unknown code-site option '--challenge-not-built'\"; exit 2 ;; esac\n" ++
    s!"exec '{gen.cmd}' \"$@\"\n")
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", old.toString] }
  let r2o ← CodeSite.generate proj (gen? := some { gen with cmd := old }) (cache? := some cache)
  let args2o ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: a generator without --challenge-not-built leaves the comparison out"
    (r2o.ok && (args2o.splitOn "--no-comparator").length == 2 &&
      (r2o.message.splitOn "the headline was not compared").length == 2) s!"{repr r2o} {args2o}"
  -- the generator's data cannot be written: no generation on an earlier one's data
  let folder ← CodeSite.folderIn cache proj
  IO.FS.removeFile (folder / "code-site.json")
  IO.FS.createDirAll (folder / "code-site.json" / "x")
  let r3 ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  ck check "challenge: a data file that cannot be written stops the generation"
    (!r3.ok && (r3.message.splitOn "could not be written").length == 2) s!"{repr r3}"
  Ideil.Rt.IO.removeAll (folder / "code-site.json")
  -- Comparator files off the layout: the generator's check stops the generation before anything
  -- is built or extracted; the single-challenge layout's message names the rule and the fork's
  -- migration command, any other names the first broken rule and how many
  -- (a failed build removed the challenge's outputs: the generation must not build it again)
  let readHash := fun (_ : Unit) => do try IO.FS.readFile hashFile catch _ => pure "absent"
  let before ← readHash ()
  IO.FS.createDirAll (proj / "Comparator" / "Bad name")
  let rb ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  IO.FS.writeFile (proj / "Comparator" / "Challenge.lean") "theorem legacy : True := sorry\n"
  let rl ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  IO.FS.removeFile (proj / "Comparator" / "Challenge.lean")
  Ideil.Rt.IO.removeAll (proj / "Comparator" / "Bad name")
  ck check "challenge: Comparator files off the layout stop the generation, the rule named"
    (!rb.ok && !rl.ok && (← readHash ()) == before &&
      (rb.message.splitOn "do not follow the layout (1 problem; the Build panel lists them): \
        Comparator/Bad name: rule L3").length == 2 &&
      (rl.message.splitOn "Comparator/Challenge.lean is in the single-challenge Comparator \
        layout").length == 2 &&
      (rl.message.splitOn "rule L1").length == 2 &&
      (rl.message.splitOn ComparatorLayout.migrateCommand).length == 2)
    s!"{repr rb} {repr rl}"
  -- restricted: nothing is built
  let old ← Trust.override.get
  let empty := tmp / "trust-empty"
  IO.FS.writeFile empty ""
  Trust.override.set (some (.store (some empty)))
  let rr ← try CodeSite.buildChallenge proj main finally Trust.override.set old
  ck check "challenge: in a restricted folder the challenge is not built"
    (rr matches .notBuilt `Comparator.Main.Challenge _) s!"{repr rr}"
  -- a generation killed while it holds the project's lock: the next one starts at once. The
  -- killed one is an `ideil-engine --code-site` child, which reads trust from its settings
  -- folder and runs the project's own generator: here one that never ends
  IO.FS.writeFile src ((← IO.FS.readFile src).replace "chal_thm : 2 = = 2" "chal_thm : 1 = 1")
  IO.FS.writeFile src2
    ((← IO.FS.readFile src2).replace "second_thm : 3 = = 3" "second_thm : 2 = 2")
  let bin := proj / ".lake" / "packages" / "VersoBlueprint" / ".lake" / "build" / "bin"
  IO.FS.createDirAll bin
  -- (its layout check answers at once: the generation goes on to the generator)
  IO.FS.writeFile (bin / "vbp")
    "#!/bin/sh\ncase \"$1\" in comparator-check) exit 0 ;; esac\nsleep 120\n"
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", (bin / "vbp").toString] }
  let home := tmp / "kill-home"
  IO.FS.createDirAll home
  let real ← ConfigDir.canonical proj.toString
  IO.FS.writeFile (home / "trust") (Ideil.UI.TrustStore.add "" real)
  let cache2 := tmp / "cache2"
  let folder2 ← CodeSite.folderIn cache2 proj
  let exe ← Ideil.Engine.Supervised.findWorker
  let env := #[("IDEIL_HOME", some home.toString), ("IDEIL_TRUST", none),
    ("IDEIL_AUTOBP", some cache2.toString)]
  let child ← IO.Process.spawn
    { cmd := exe, args := #["--code-site", proj.toString], env
      stdin := .null, stdout := .null, stderr := .null }
  -- the killed run reaches its generator (the lock taken, the challenge built, the data written)
  let mut reached := false
  for _ in [0:1200] do
    if (← (folder2 / "code-site.json").pathExists) && (← (folder2 / CodeSite.ownerName).pathExists)
    then
      reached := true
      break
    if (← child.tryWait).isSome then break
    IO.sleep 100
  let holder ← CodeSite.ownerOf? folder2
  let kids ← Ideil.Rt.IO.descendants child.pid.toNat
  if (← child.tryWait).isNone then
    try child.kill catch _ => pure ()
  discard <| child.wait
  Ideil.Rt.IO.killAll kids
  let told ← IO.mkRef false
  let t0 ← IO.monoMsNow
  let rk ← CodeSite.generate proj (gen? := some gen) (cache? := some cache2)
    (onBusy := fun _ => do told.set true; pure false)
  let took := (← IO.monoMsNow) - t0
  ck check "challenge: a generation killed while it holds the lock leaves it free: the next starts"
    (reached && (holder.map (·.pid)) == some child.pid.toNat && rk.ok && !(← told.get) &&
      rk.busy?.isNone) s!"{reached} {repr holder} {repr rk} {took} ms"

/-! ## 6. Module docstrings, and a generator that fails -/

/-- A real generator for the checks that need one: the generator IDEiL ships, as
`scripts/generator-build.sh` left it in this checkout (`generator/.lake/build/lib`, run by this
build's launcher on IDEiL's toolchain), else the shared Rokicki project's `vbp`; `none` when neither
is built (those checks are then skipped, named). -/
def realGenerator? : IO (Option Ideil.Project.SiteGenerator.Generator) := do
  let here ← IO.currentDir
  let lib := here / "generator" / ".lake" / "build" / "lib" / Ideil.Project.SiteGenerator.libName
  let launcher := here / ".lake" / "build" / "bin" / "ideil-engine-rt"
  let runtime := (← elanHome) / "toolchains" / elanDirName ideilToolchain / "lib" / "lean"
  if (← lib.pathExists) && (← launcher.pathExists) && (← runtime.pathExists) then
    return some { cmd := launcher, pre := #[runtime.toString, lib.toString], origin := .app }
  let vbp : System.FilePath := "/tmp/rok6/.lake/packages/VersoBlueprint/.lake/build/bin/vbp"
  if ← vbp.pathExists then return some { cmd := vbp, origin := .project }
  return none

/-- The real generator's check of the Comparator layout (`realGenerator?`; skipped, named, when
none is built), on a copy of the challenge fixture moved back to the single-challenge layout: the
generation stops before anything is built, the message line names rule L1 and the fork's
migration command, and the Build panel gets the generator's own lines, which name the rule and
its migration command too; on the fixture as it is the check passes. Then the migration as
Blueprint: Migrate Comparator Layout… runs it (`CodeSite.migrateWith`): the dry run lists the
moves and changes nothing, the migration makes them, and the layout check passes after it. -/
def realLayoutCheck (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let some gen ← realGenerator?
    | ck check "comparator layout, real generator: SKIP (no generator built)" true
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "legacy"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-challenge"
  let lines ← IO.mkRef (#[] : Array String)
  let permit ← Ideil.Rt.Permit.ask .blueprint proj
  let fine ← CodeSite.layoutProblems? permit gen proj
  let c := proj / "Comparator"
  IO.FS.rename (c / "Main" / "Challenge.lean") (c / "Challenge.lean")
  IO.FS.rename (c / "Main" / "Solution.lean") (c / "Solution.lean")
  IO.FS.rename (c / "Main" / "comparator.json") (proj / "comparator.json")
  Ideil.Rt.IO.removeAll (c / "Main")
  let r ← CodeSite.generate proj (gen? := some gen) (cache? := some (tmp / "cache"))
    (onLine := fun l => lines.modify (·.push l))
  let ls ← lines.get
  let has (t : String) := ls.any fun l => (l.splitOn t).length > 1
  ck check "comparator layout, real generator: the single-challenge layout is refused with the \
      rule and the fork's migration command; the folder layout passes"
    (fine.isNone && !r.ok && (r.message.splitOn "rule L1").length == 2 &&
      (r.message.splitOn ComparatorLayout.migrateCommand).length == 2 &&
      has "rule L1 (one folder per challenge)" && has "comparator-migrate" &&
      !(← (proj / ".lake").pathExists)) s!"{repr r} {ls}"
  -- the fork's migration, as Blueprint: Migrate Comparator Layout… runs it: the dry run lists
  -- the moves and changes nothing; the migration makes them, and the layout check then passes
  let legacyFiles := #[c / "Challenge.lean", c / "Solution.lean", proj / "comparator.json"]
  let (dryOk, dry) ← CodeSite.migrateWith permit gen proj false
  let unchanged ← legacyFiles.allM (·.pathExists)
  let names (t : String) := dry.any fun l => (l.splitOn t).length > 1
  ck check "comparator migration, real generator: the dry run lists the moves and changes nothing"
    (dryOk && unchanged && names "Comparator/Main/Challenge.lean" &&
      names "Comparator/Main/Solution.lean" && !(← (c / "Main").pathExists)) s!"{dry}"
  let (applied, out) ← CodeSite.migrateWith permit gen proj true
  let moved ← #[c / "Main" / "Challenge.lean", c / "Main" / "Solution.lean",
    c / "Main" / "comparator.json"].allM (·.pathExists)
  let gone ← legacyFiles.allM fun f => return !(← f.pathExists)
  let after ← CodeSite.layoutProblems? permit gen proj
  ck check "comparator migration, real generator: the moves are made and the layout check passes"
    (applied && moved && gone && after.isNone) s!"{out} {after}"

/-- The checks on a built copy of the module docstrings fixture (see the module docstring). -/
def moduleDocs (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "moddoc"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-moddoc"
  let built ← lakeIn proj #[]
  ck check "module docs: the fixture built" built
  unless built do return
  -- a generator that fails: the message names its last output line
  let bad := tmp / "bad.sh"
  IO.FS.writeFile bad ("#!/bin/sh\necho 'reading the data'\nsleep 0.3\n" ++
    "echo 'no module in the data: X' >&2\nexit 1\n")
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", bad.toString] }
  let rb ← CodeSite.generate proj (gen? := some { cmd := bad, origin := .variable })
    (cache? := some (tmp / "cache-bad"))
  ck check "module docs: a generator that fails is named with its last output line"
    (!rb.ok && (rb.message.splitOn "exited with code 1: no module in the data: X").length == 2)
    rb.message
  match ← realGenerator? with
  | none => ck check "module docs: SKIP (no generator built in this checkout or at /tmp/rok6)" true
  | some g =>
    let r ← CodeSite.generate proj (gen? := some g) (cache? := some (tmp / "cache"))
    let chapter ← match r.dir? with
      | some d => (try IO.FS.readFile (d / "ModDocFix" / "index.html") catch _ => pure "")
      | none => pure ""
    let has (t : String) := (chapter.splitOn t).length > 1
    ck check s!"module docs: HTML-like text shown as text, Verso's display math a formula ({g.cmd})"
      (r.ok && has "List&lt;Nat&gt;" && has "a&lt;b and c&gt;d" && has "&lt;br&gt;" &&
        !has "<b>bold</b>" && !has "$$<code>" && has "\\rho = \\sum")
      s!"{repr r} {chapter.length}"

end LeanTests.AutoBlueprint
