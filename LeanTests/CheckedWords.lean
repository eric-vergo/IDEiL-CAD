/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.TrustPrompt
import Ideil.Kernel.Verify
import Ideil.Project.Scaffold
import Ideil.UI.RunWebJump
import Ideil.UI.Diff
import Ideil.UI.RunMouse
import Ideil.UI.EngineBridge

/-!
# What a mark says was checked

The wording of the displays that say something was checked, pinned to the state behind each
(`docs/design/proved-and-marks.md`):

1. **The re-check's label.** A checker that declines a file because it uses `sorry` is shown as
   "skipped: the file uses sorry", never as the checker's own "not implemented yet"; any
   other decline keeps its reason; an accept names the checker and its count. The bar cuts the
   label to its verdict, and the full text replaces "Saved …" once.
2. **Create from Code.** A declaration without a statement or a docstring gets an empty statement,
   not a placeholder sentence that a site would count as an informal statement; the lakefile names
   the project's root, so the new site reports on the project.
3. **The link from a site to the manual.** `lean:help/marks` is a help jump to the guide's page on
   the marks, wherever the manual is served; another topic or a malformed one is not.
4. **The Comparator audit and the declaration marks.** The audit's verdict says what it compared
   (printed statements), and a declaration's status says "accepted by a second checker", not
   "verified".
5. **The note of an editor without an engine worker.** When the supervised engine cannot start
   (no `ideil-engine` beside the program) the message says why, that the embedded engine is used
   in its place, and what differs.
6. **What the re-check does not judge.** For each kind of item con-leche never sees (an `unsafe`
   declaration, a `partial` definition's body, an `example`): the press beside the declaration
   says it was not judged, the tab's state is the neutral `K∅` with the counts and the items, the
   bar's label has no tick, and only an acceptance with nothing left out is the double tick.
-/

namespace LeanTests.CheckedWords

open LeanTests.Support (Check evs cmd hasJob)
open LeanTests.TrustPrompt (base)
open Ideil.UI Ideil.Project.Scaffold
open Lean

/-- Section 1: the re-check's label and what the bar and the message line make of it. -/
def labelChecks (check : Check) : IO Unit := do
  let v (outcome : Ideil.Kernel.Verify.Outcome) (reason : String := "") :
      Ideil.Kernel.Verify.Verdict := { outcome, reason, accepted := 26, ms := 70 }
  let sorryReason := "not implemented yet: use of the sorryAx axiom in value of bad"
  let hole := { v .declined sorryReason with hasHole := true }
  let recovered := { v .declined sorryReason with hasRecovery := true }
  check "check label: a file with sorry says nothing was re-checked, and why"
    (hole.label == "check: skipped: the file uses sorry" &&
      (hole.label.splitOn "not implemented").length == 1)
    hole.label
  check "check label: a recovered error need not be an authored sorry"
    (recovered.label == "check: skipped: error recovery" &&
      { recovered with hasHole := true }.label == "check: skipped: error recovery and sorry" &&
      (v .declined sorryReason).label == "check: skipped: sorryAx in the export")
    recovered.label
  check "check label: another decline keeps the checker's reason"
    ((v .declined "use of an axiom").label == "check: declined: use of an axiom")
    (v .declined "use of an axiom").label
  check "check label: an accept names the checker and how many declarations it accepted"
    ((v .accepted).label == "check: con-leche ✓ 26 (70 ms)") (v .accepted).label
  check "check label: a rejection, an error, a timeout and no checker are not passes"
    ((v .rejected "type mismatch").label == "check: rejected: type mismatch" &&
      (v .error).label == "check: error" && (v .timeout).label == "check: timeout" &&
      ({ outcome := .unavailable, checker := .off } : Ideil.Kernel.Verify.Verdict).label ==
        "check: off")
    ""
  check "check label: the bar keeps the verdict of the sorry label"
    (compactCheck Ideil.Kernel.Verify.sorryLabel == "check: skipped")
    (compactCheck Ideil.Kernel.Verify.sorryLabel)
  let s0 := base
  let saved := { s0 with message := "Saved a.lean (1 line)" }.applyEngineUpdate
    { checkLabel := some Ideil.Kernel.Verify.sorryLabel }
  check "check label: the sorry verdict replaces Saved with its full text"
    (saved.message == Ideil.Kernel.Verify.sorryLabel) saved.message

/-- Site data of one module: a theorem with nothing written about it, a definition with a
docstring and a theorem with a statement. -/
def siteData : Json :=
  let decl (n kind : String) (extra : List (String × Json) := []) : Json :=
    Json.mkObj ([("name", Json.str n), ("kind", Json.str kind)] ++ extra)
  Json.mkObj [("format", "verso-blueprint-code-1"), ("modules", Json.arr #[
    Json.mkObj [("module", "Proj.Basic"), ("declarations", Json.arr #[
      decl "Proj.bare" "theorem",
      decl "Proj.double" "def" [("doc", Json.str "Twice n.")],
      decl "Proj.stated" "theorem"
        [("statement", Json.mkObj [("text", Json.str "It holds.")])]])]])]

/-- Section 2: what Create from Code writes for a declaration nothing is written about, and the
project root in the generator file. -/
def scaffoldChecks (check : Check) : IO Unit := do
  let project : Project := { package := "proj", manifest := Json.mkObj [("name", "proj")],
                             toolchain := "leanprover/lean4:v4.36.0\n", title := "Proj" }
  let .ok (mods, privates) := modulesOf siteData | check "create from code: data read" false ""
  let .ok (files, _) := plan project mods privates
    | check "create from code: the plan" false ""
  let file (p : String) := (files.find? (·.1 == p)).map (·.2) |>.getD ""
  let ch := file "ProjBlueprint/Chapter1.lean"
  check "create from code: a theorem nothing is written about gets an empty statement"
    (ch.contains ":::theorem \"Proj_bare\" (lean := \"Proj.bare\")\n:::" &&
      (ch.splitOn "Statement to be written").length == 1)
    ch
  check "create from code: a docstring and a found statement become the node's text"
    (ch.contains ":::definition \"Proj_double\" (lean := \"Proj.double\")\nTwice n\\.\n:::" &&
      ch.contains ":::theorem \"Proj_stated\" (lean := \"Proj.stated\")\nIt holds\\.\n:::")
    ch
  check "create from code: every theorem still gets a proof block"
    (ch.contains ":::proof \"Proj_bare\"\nProof to be written\\.\n:::") ch
  let lf := file "lakefile.toml"
  check "create from code: the lakefile names the project's root for the stats page"
    (lf.contains "[leanOptions]\nweak.verso.blueprint.projectRoot = \"..\"\n" &&
      -- a weak option, before the requires: an older VersoBlueprint ignores it
      (lf.splitOn "[leanOptions]").head!.contains "defaultTargets" &&
      ((lf.splitOn "[leanOptions]").getD 1 "").contains "[[require]]" &&
      !(file "BlueprintMain.lean").contains "set_option")
    lf

/-- Section 3: the help jump of a generated site's link to the manual. -/
def helpChecks (check : Check) : IO Unit := do
  check "help link: lean:help/marks is a help jump, a malformed topic is not"
    (RunWebJump.parse? "lean:help/marks" == some (.help "marks") &&
      RunWebJump.parse? "LEAN:help/marks" == some (.help "marks") &&
      RunWebJump.parse? "lean:help/" == none &&
      RunWebJump.parse? "lean:help/../x" == none && RunWebJump.parse? "lean:help/a b" == none &&
      -- the other schemes are read as before
      RunWebJump.parse? "lean:decl/Foo.bar" == some (.decl "Foo.bar"))
    s!"{repr (RunWebJump.parse? "lean:help/marks")}"
  check "help link: the topic's page is the guide page on the marks, in the manual"
    (RunHelp.topicPage? "marks" == some RunHelp.marksPage &&
      RunHelp.topicPage? "other" == none &&
      RunHelp.marksPage == "User-Guide/What-IDEiL___s-Marks-Mean-and-Do-Not-Mean/" &&
      RunHelp.resolvePage (RunHelp.inManual ++ RunHelp.marksPage) [] == RunHelp.marksPage &&
      RunHelp.resolvePage (RunHelp.inManual ++ RunHelp.marksPage) ["reference"] ==
        RunHelp.manualPage ++ RunHelp.marksPage &&
      RunHelp.resolvePage "reference/" ["reference"] == "reference/")
    ""
  let s := base
  let (s1, c1) := s.webJump "lean:help/marks"
  check "help link: the jump asks for the manual's server and remembers the page"
    (hasJob c1 (· matches .serveDocs) &&
      s1.site.docsPage == RunHelp.inManual ++ RunHelp.marksPage)
    s!"{repr c1} {s1.site.docsPage}"
  let (s2, c2) := s.webJump "lean:help/nothing"
  check "help link: an unknown topic says so and opens nothing"
    (!hasJob c2 (· matches .serveDocs) && s2.message == "The manual has no page for: nothing")
    s2.message

/-- Section 4: the Comparator audit's verdict and a declaration's status say what was done. -/
def auditChecks (check : Check) : IO Unit := do
  let decl (name kind typeText : String) (axioms : Array String := #[]) (hasSorry := false) :
      UIAuditDecl := { name, kind, line := 0, typeText, hasSorry, axioms }
  let chal := #[decl "t" "theorem" "1 = 1" (hasSorry := true)]
  let ok := Comparator.compare chal #[decl "t" "theorem" "1 = 1" #["propext"]]
  let extra := Comparator.compare chal #[decl "t" "theorem" "1 = 1" #["my_axiom"]]
  let differs := Comparator.compare chal #[decl "t" "theorem" "1 = 2"]
  check "audit: a pass says that printed statements match, not that the solution is proved"
    (ok.ok && ok.verdict ==
        "✓ Printed statements match: 1 declarations, 0 sorry, axioms of t: propext" &&
      (ok.verdict.splitOn "Solution matches").length == 1) ok.verdict
  check "audit: an extra axiom or another printed type is not a pass"
    (!extra.ok && extra.verdict.startsWith "✗ Solution differs: extra axioms: my_axiom" &&
      !differs.ok && differs.verdict.startsWith "✗ Solution differs: type mismatch: t")
    s!"{extra.verdict} | {differs.verdict}"
  let d (kernel : UIKernelState) : UIDeclStatus :=
    { name := "t", kind := "theorem", status := .accomplished, kernel
      start := ⟨0, 0⟩, stop := ⟨0, 0⟩, sel := ⟨0, 0⟩ }
  let text (k : UIKernelState) := State.declStatusText (d k)
  check "declaration status: a second checker's accept is named as that, never as verified"
    (text .verified == "theorem t: no errors reported by Lean's elaborator, accepted by a second \
        checker" &&
      -- without a second checker the words claim no kernel verdict
      text .notRun == "theorem t: no errors reported by Lean's elaborator; not checked by a \
        second checker" &&
      text .pending == "theorem t: no errors reported by Lean's elaborator, second check pending" &&
      text .failed ==
        "theorem t: no errors reported by Lean's elaborator, rejected by the re-check")
    (text .verified)

/-- The note of an editor that cannot start the supervised engine (the terminal editor that the
bundle script writes beside the app has no worker beside it): it names the engine used in its
place and what differs. -/
def fallbackChecks (check : Check) : IO Unit := do
  let m := EngineBridge.supervisedFallbackMessage
    "ideil-engine (the engine worker) not found beside this program\nsecond line"
  let has (t : String) := (m.splitOn t).length == 2
  check "engine note: without a worker beside the program the note says why, that the embedded \
      engine is used, and what differs (one file at a time, no #eval or #cad in the Scratchpad, no \
      restart stops a computation, a crash ends the editor)"
    (m.startsWith "Supervised engine unavailable (ideil-engine (the engine worker) not found \
        beside this program): using the embedded engine. " &&
      has "inside the editor's own process" && has "one file is checked at a time" &&
      has "a hidden tab is checked again when shown" &&
      has "the Scratchpad runs no #eval or #cad" &&
      has "no restart stops a computation that does not end" &&
      has "a crash in a file's code ends the editor" && !has "second line")
    m

/-- Section 6: the words and states of a file whose items the re-check does not judge. -/
def unjudgedChecks (check : Check) : IO Unit := do
  let kinds : Array UnjudgedKind :=
    #[.unsafeDecl, .partialImpl, .exampleCmd, .discardedDecl, .unseenCmd]
  let press (k : UnjudgedKind) : String := State.declStatusText
    { name := "u", kind := "definition", status := .ok, kernel := .notJudged, unjudged := #[k]
      start := ⟨0, 0⟩, stop := ⟨0, 0⟩, sel := ⟨0, 0⟩ }
  let positiveWord (t : String) : Bool :=
    ["accepted by", "verified", "proved", "✓"].any fun w => (t.splitOn w).length > 1
  check "not judged: a press beside an unsafe declaration, a partial definition and an example \
      says con-leche did not judge it and that only Lean's own kernel can have checked it"
    (press .unsafeDecl == "definition u: no errors reported; not judged by con-leche: an \
        `unsafe` declaration is not in the export, so only Lean's own kernel can have checked it" &&
      kinds.all fun k => !positiveWord (press k) &&
        (press k).startsWith "definition u: no errors reported; not judged by con-leche: ")
    s!"{(kinds.map press).toList}"
  let found : String := State.declStatusText
    { name := "hidden", kind := "other", status := .ok, kernel := .notJudged,
      unjudged := #[.unsafeDecl], start := ⟨0, 0⟩, stop := ⟨0, 0⟩, sel := ⟨0, 0⟩ }
  let unnamed : String := State.declStatusText
    { name := "", kind := "other", status := .ok, kernel := .notJudged,
      unjudged := #[.discardedDecl], start := ⟨0, 0⟩, stop := ⟨0, 0⟩, sel := ⟨0, 0⟩ }
  check "not judged: an item found at a command that is no declaration is named by its name \
      alone, or as a declaration"
    (found.startsWith "hidden: no errors reported; not judged by con-leche: an `unsafe` " &&
      unnamed.startsWith "declaration: no errors reported; not judged by con-leche: a \
        declaration whose constant was not kept is not in the export")
    s!"{found} | {unnamed}"
  let named (k : UnjudgedKind) (n : String) : String :=
    ({ kind := k, name := n, line := 2 } : UnjudgedItem).text
  check "not judged: the items Lean elaborated without a constant, and a command of which it kept \
      no record, are named with their lines"
    (named .discardedDecl "t4" == "t4, whose constant was not kept (line 3)" &&
      named .discardedDecl "" == "a declaration whose constant was not kept (line 3)" &&
      named .unseenCmd "command" == "a command with no record of what it elaborated (line 3)" &&
      EngineBridge.uiUnjudgedKind .discardedDecl == .discardedDecl &&
      EngineBridge.uiUnjudgedKind .unseenCmd == .unseenCmd)
    ""
  let items (k : UnjudgedKind) : Array UnjudgedItem := #[{ kind := k, name := "u", line := 1 }]
  let tab (k : UnjudgedKind) : TabCheck := State.partlyJudgedTab 2 (items k)
  check "not judged: the tab of a file with an unjudged item is the neutral K∅, dim, with the \
      counts and the item, for each kind; never the double tick"
    (kinds.all fun k => (tab k).mark == "K∅" && TabCheck.style? Theme.dark (tab k) == none &&
      PxTabs.checkIcon? (tab k) == some (Codicon.cp "eye-closed") &&
      ((tab k).describe.splitOn "con-leche accepted 2 declarations of this saved version; 1 \
        item was not judged (").length == 2 &&
      ((tab k).describe.splitOn (items k)[0]!.text).length == 2 && !positiveWord (tab k).describe)
    s!"{(kinds.map fun k => (tab k).describe).toList}"
  let many : Array UnjudgedItem := (Array.range 5).map fun i =>
    { kind := .exampleCmd, name := "example", line := i }
  check "not judged: a long list names three items and how many more"
    ((State.partlyJudgedTab 0 many).describe.endsWith "an `example` (line 3), 2 more): not in \
        the export, so only Lean's own kernel can have checked them")
    (State.partlyJudgedTab 0 many).describe
  -- the re-check's half: an acceptance with items left out is the judged part's, never the tick's
  let c? (k : UnjudgedKind) : Option (CheckRun × Nat) := some (.acceptedExcept 2 (items k), 4)
  check "not judged: an acceptance with an item left out is not the rule of the tick's acceptance, \
      only of the judged part's, and only for a saved text of that generation"
    (kinds.all fun k => !DocVerdict.checkAccepts (c? k) 4 false &&
      DocVerdict.judgedAccepts (c? k) 4 false && !DocVerdict.judgedAccepts (c? k) 4 true &&
      !DocVerdict.judgedAccepts (c? k) 5 false &&
      State.checkOf #[] (State.kernelOf 4 false (c? k) none) == some (tab k) &&
      State.checkOf #[] (State.kernelOf 4 true (c? k) none) matches some (.elaborated _))
    ""
  let left : Ideil.Kernel.Verify.Unjudged := { kind := .exampleCmd, name := "example", line := 3 }
  let v : Ideil.Kernel.Verify.Verdict :=
    { outcome := .accepted, accepted := 26, ms := 70, judgedDecls := 2, unjudged := #[left] }
  check "not judged: the bar's label of such an acceptance has the counts and no tick, and its \
      short form says partly judged; the command line names the items"
    (v.label == "check: partly judged: con-leche accepted 2, 1 not judged (70 ms)" &&
      compactCheck v.label == "check: partly judged" &&
      v.line.endsWith "; not judged: an `example` (line 4)" &&
      EngineBridge.checkRunOf v == .acceptedExcept 2 #[EngineBridge.uiUnjudgedOf left] &&
      EngineBridge.uiUnjudgedOf left == { kind := .exampleCmd, name := "example", line := 3 } &&
      EngineBridge.checkRunOf { v with unjudged := #[] } == .accepted)
    s!"{v.label} | {v.line}"

open Ideil.Engine in
/-- A separate acceptance requires all of a declaration's roots and a complete table. Neither
a rejection nor a missing answer can be treated as a reason to check a smaller export. -/
def separateChecks (check : Check) : IO Unit := do
  let d : DeclStatus :=
    { name := "good", constants := #[`good], status := .ok, kind := .theorem,
      range := default, selection := default }
  let ds : DeclStatuses :=
    { version := 1, decls := #[d], complete := true, coveredThroughLine := 1 }
  let whole : Ideil.Kernel.Verify.Verdict :=
    { outcome := .declined, code := some 2, reason := "1 via sorryAx; first skipped: b",
      hasRecovery := true }
  let part : Ideil.Kernel.Verify.Verdict :=
    { outcome := .accepted, code := some 0, judged := 1, records := 7, accepted := 7 }
  let roots := Std.HashSet.ofArray #[`good]
  let checked : Checked :=
    { toVerdict := whole, statuses? := some ds, part? := some (part, #[`good]) }
  let (label, run) := EngineBridge.checkedResult checked
  check "separate check: only a partial verdict and a verified row"
    (label == "check: partial · 1 declaration accepted · file declined (error recovery)" &&
      compactCheck label == "check: partial (error recovery)" &&
      run == .acceptedExcept 1 #[] &&
      (EngineBridge.independentPart? checked).any (·.2.2.decls[0]!.kernel == .verified) &&
      recoveryVerified { whole with hasHole := true, hasRecovery := false } part ds roots d)
    label
  let mixed := EngineBridge.checkedResult { checked with hasHole := true } |>.1
  let doc : EditorDoc :=
    { doc := { path := "/w/a.lean", displayName := "/w/a.lean", existed := true }, uid := 1 }
  let render (cols : Nat) (gui : Bool) (tab : EditorDoc) :=
    let row : Board.Row :=
      { path := "/w/a.lean", uid := 1,
        verdict := { engine := some (.ready, 0), check := some (run, 0) } }
    let s : State :=
      { docs := #[tab]
        board := Board.ofRows #[row], checkLabel := mixed, checkRun := run, cols, isGui := gui
        engineLabel := "supervised idle (pid 1234)", prefs := { chrome := { statusItems := gui } } }
    statusText s
  let saved := doc.readText "theorem good : True := trivial\nexample : True := by sorry\n"
  check "separate check: no claim of a partial acceptance without a saved input"
    ([true, false].all fun gui => [80, 200].all fun cols =>
      !(render cols gui doc).contains "check: partial")
    s!"{render 200 true doc} | {render 200 false doc}"
  check "separate check: narrow and wide GUI and terminal bars retain partial and its cause"
    ([true, false].all fun gui =>
      (render 80 gui saved).contains "check: partial (error recovery and sorry)" &&
      (render 200 gui saved).contains mixed)
    s!"{render 80 true saved} | {render 80 false saved}"
  check "separate check: no second check on rejection, a disabled checker or unknown cause"
    (![Ideil.Kernel.Verify.Outcome.rejected, .accepted, .timeout, .noAnswer, .unavailable,
        .error, .tooLarge].any (fun o => { whole with outcome := o }.canCheckPart) &&
      !{ whole with code := some 1 }.canCheckPart && !{ whole with checker := .off }.canCheckPart &&
      !{ whole with hasRecovery := false }.canCheckPart &&
      !{ whole with reason := "unsupported" }.canCheckPart &&
      !{ whole with reason :=
          "not implemented yet: non-standard axiom (sorryAx_name)" }.canCheckPart)
    ""
  check "separate check: no mark on incomplete coverage or a failed checker"
    (![ { part with checker := .off }, { part with code := none }, { part with judged := 2 },
        { part with records := 0 }, { part with accepted := 6 }, { part with outcome := .rejected },
        { part with outcome := .declined }, { part with outcome := .timeout } ].any
        (fun v => recoveryVerified whole v ds roots d) &&
      !recoveryVerified whole part { ds with complete := false } roots d &&
      (EngineBridge.independentPart? { checked with statuses? := none }).isNone)
    ""
  check "separate check: no mark on ineligible declarations or missing roots"
    (![ { d with constants := #[] }, { d with constants := #[`good, `bad] },
        { d with status := .error }, { d with status := .pending }, { d with status := .sorry },
        { d with axioms := #[`bad] }, { d with unjudged := #[.partialImpl] },
        { d with unjudged := #[.unsafeDecl] } ].any (recoveryVerified whole part ds roots))
    ""

/-- The checks (see the module docstring). -/
def run (check : Check) : IO Unit := do
  labelChecks check
  separateChecks check
  scaffoldChecks check
  helpChecks check
  auditChecks check
  fallbackChecks check
  unjudgedChecks check

end LeanTests.CheckedWords
