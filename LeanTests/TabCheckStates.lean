/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.PixelChrome
import LeanTests.PixelHitPath
import LeanTests.Support.Said

/-!
# Every engine and check state of a tab

What a Lean tab says about its file's check, over every combination of the engine's report
(`EngineRun`, `CheckRun`), the diagnostics and the declarations' re-check verdicts: the re-check
rejected and a declaration failed, con-leche giving no answer, the table of all combinations of
the active tab against an independent statement of the rules, the principle
that a tab never says "checked" for something the status bar would have qualified, another tab's
state, the read-only and non-Lean cases, the hover texts and marks, the status bar's colours from
one source, and the colours of the new states in every preset theme.

The contrast of a state's colour on the tab's background (`ThemePalette.controlRatio`) is checked
at 3 : 1, the ratio for marks and icons that are not body text (WCAG's non-text contrast): the error
and warning colours are VS Code's own, and some presets' do not reach the 4.5 : 1 of body text.
-/

namespace LeanTests.TabCheckStates

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)

/-- A GUI state on a `1280 × 800` point window with Lean documents `a.lean` and `b.lean` and a
Markdown file, the status bar hidden, the first tab active. -/
def base : State :=
  let s := PixelChrome.guiDocs 1280 800 #["/w/a.lean", "/w/b.lean", "/w/c.md"]
  let s := { s with prefs := { s.prefs with statusBar := false } }
  let (cols, rows) := PxFrame.gridFor s s.pxGeom.get!
  { s with cols, rows, docs := s.docs.map fun d => d.readText d.buf.toString }

/-- An error diagnostic. -/
def errDiag : Diag := { start := ⟨0, 0⟩, stop := ⟨0, 3⟩, severity := .error, message := "e" }

/-- A warning diagnostic. -/
def warnDiag : Diag := { start := ⟨1, 0⟩, stop := ⟨1, 3⟩, severity := .warning, message := "w" }

/-- A declaration whose re-check verdict is `k`. -/
def declOf (k : UIKernelState) : UIDeclStatus :=
  { name := "a", kind := "definition", start := ⟨0, 0⟩, stop := ⟨0, 10⟩, sel := ⟨0, 4⟩,
    status := .ok, kernel := k }

/-- The declaration statuses of a document whose declarations have the re-check verdicts `ks`. -/
def declsOf (ks : List UIKernelState) : UIDeclStatuses :=
  { decls := (ks.map declOf).toArray, complete := true }

/-- `s` with document `i` having diagnostics `ds` and declaration statuses `d?`. -/
def withDoc (s : State) (i : Nat) (ds : Array Diag) (d? : Option UIDeclStatuses) : State :=
  { s with docs := s.docs.modify i fun d =>
      { d with diagnostics := ds, declStatus := d?, declFresh := some d.buf.lines.size } }

/-- A check state's constructor as a word, without its text. -/
def tag : Option TabCheck → String
  | none => "none"
  | some (.kernelRejected _) => "kernelRejected"
  | some (.noVerdict _) => "noVerdict"
  | some (.elaborated _) => "elaborated"
  | some (.passed _) => "passed"
  | some (.unconfirmed _) => "unconfirmed"
  | some (.noProject _) => "noProject"
  | some c => s!"{repr c}"

/-- Whether `s` contains `sub`. -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The engine reports. -/
def engines : List EngineRun :=
  [.none, .restricted, .busy, .ready, .stopped, .unconfirmed "u", .unread, .noProject "p", .seen,
    .uncovered "c", .awaitingLake]

/-- Whether `s` is the positive state of an independent acceptance. -/
def isPassed : Option TabCheck → Bool
  | some (.passed _) => true
  | _ => false

/-- The re-check items the table runs over. -/
def rechecks : List CheckRun :=
  [.none, .off, .pending, .running, .accepted, .declined "d", .rejected "r", .failed "timeout",
    .noAnswer "fuel exhausted: whnfCore", .unavailable "external",
    .acceptedExcept 1 #[{ kind := .exampleCmd, name := "example", line := 1 }]]

/-- The diagnostic sets the table runs over: none, one warning, one error. -/
def diagSets : List (Array Diag) := [#[], #[warnDiag], #[errDiag]]

/-- The declaration cases of the table: none known, all verified, one pending, one failed. -/
def declCases : List (Option UIDeclStatuses) :=
  [none, some (declsOf [.verified, .verified]), some (declsOf [.verified, .pending]),
    some (declsOf [.verified, .failed])]

/-- An independent statement of the active tab's state from the rules: `eng`, `c`, the
diagnostics `ds` and the declaration case `d?`, as a tag (`tag`). -/
def expected (eng : EngineRun) (c : CheckRun) (ds : Array Diag)
    (d? : Option UIDeclStatuses) : String :=
  let errs := (ds.filter (·.severity == .error)).size
  let warns := (ds.filter (·.severity == .warning)).size
  let declAny (p : UIKernelState → Bool) : Bool :=
    match d? with
    | none => false
    | some d => d.decls.any (p ·.kernel)
  let rejected := (match c with | .rejected _ => true | _ => false) || declAny (· == .failed)
  let pending := (match c with | .pending | .running => true | _ => false) ||
    declAny (· == .pending)
  -- the re-check gave no verdict: it declined, gave no answer, or ended without one
  let noVerdict := match c with | .declined _ | .failed _ | .noAnswer _ => true | _ => false
  -- con-leche's acceptance of this generation (the text is saved)
  let accepted := match c with | .accepted => true | _ => false
  -- con-leche's acceptance of what it judged, the file holding items it does not judge
  let partly := match c with | .acceptedExcept .. => true | _ => false
  match eng with
  | .unconfirmed _ => "unconfirmed"
  | .unread => "outdated"
  -- finished without the project's settings: its errors, else no verdict, whatever a second
  -- checker said
  | .noProject _ => if errs > 0 then s!"errors {errs} {warns}" else "noProject"
  | .restricted => "restricted"
  | .none => "none"
  | .stopped => "stopped"
  -- (what the engine found is not final before Lake answered, errors included)
  | .busy | .awaitingLake => "checking none"
  -- finished when its tab was last the followed one: its problems, else one neutral state,
  -- whatever a second checker said
  | .seen =>
    if errs > 0 then s!"errors {errs} {warns}"
    else if rejected then "kernelRejected"
    else if warns > 0 then s!"warnings {warns}" else "seen"
  -- finished, but not every input of the check is watched: its problems, else the neutral state
  -- with the reason, whatever a second checker said
  | .uncovered _ =>
    if errs > 0 then s!"errors {errs} {warns}"
    else if rejected then "kernelRejected"
    else if warns > 0 then s!"warnings {warns}" else "uncovered"
  | .ready =>
    if errs > 0 then s!"errors {errs} {warns}"
    else if rejected then "kernelRejected"
    else if warns > 0 then s!"warnings {warns}"
    else if pending then "kernelPending"
    else if noVerdict then "noVerdict"
    else if accepted then "passed"
    else if partly then "partlyJudged"
    else "elaborated"

/-- `s` with what an engine says of document `i`: the engine `e` and re-check `c` items, said of
its current text. -/
def withVerdict (s : State) (i : Nat) (e : EngineRun) (c : CheckRun) : State :=
  LeanTests.Support.saidAt s i fun d _ =>
    { engine := some (e, d.editGen), check := some (c, d.editGen) }

/-- The active tab's state in the table's combination, as a tag. -/
def actual (eng : EngineRun) (c : CheckRun) (ds : Array Diag)
    (d? : Option UIDeclStatuses) : Option TabCheck :=
  let s := withDoc { base with engineRun := eng, checkRun := c } 0 ds d?
  (withVerdict s 0 eng c).tabCheck? 0

/-- The table's tag of a state, in the notation of `expected`. -/
def tagOf : Option TabCheck → String
  | none => "none"
  | some .restricted => "restricted"
  | some .stopped => "stopped"
  | some (.checking none) => "checking none"
  | some (.checking (some l)) => s!"checking {l}"
  | some (.errors e w) => s!"errors {e} {w}"
  | some (.kernelRejected _) => "kernelRejected"
  | some (.warnings w) => s!"warnings {w}"
  | some .kernelPending => "kernelPending"
  | some (.noVerdict _) => "noVerdict"
  | some (.passed _) => "passed"
  | some (.partlyJudged ..) => "partlyJudged"
  | some (.elaborated _) => "elaborated"
  | some (.unconfirmed _) => "unconfirmed"
  | some (.noProject _) => "noProject"
  | some (.readOnly o) => s!"readOnly {o}"
  | some .outdated => "outdated"
  | some .seen => "seen"
  | some (.uncovered _) => "uncovered"

/-- Every combination of the table: engine, re-check, diagnostics, declarations, with the state
computed and the expected tag. -/
def table : List (EngineRun × CheckRun × Array Diag × Option UIDeclStatuses ×
    Option TabCheck × String) :=
  engines.flatMap fun e => rechecks.flatMap fun c =>
    diagSets.flatMap fun ds => declCases.map fun d =>
      (e, c, ds, d, actual e c ds d, expected e c ds d)

/-- The re-check verdicts of the declarations `d`. -/
def declKernels (d : UIDeclStatuses) : Array UIKernelState := d.decls.map (·.kernel)

/-- The rejection, no answer, the tab check of the active tab, the table, the principle. -/
def active (check : Check) : IO Unit := do
  -- the re-check rejected, a declaration failed
  let s0 : State :=
    { base with
      engineLabel := "supervised idle", engineRun := .ready,
      checkRun := .rejected "x", checkLabel := "check: rejected: x" }
  let s := withVerdict (withDoc s0 0 #[] (some (declsOf [.failed]))) 0 .ready (.rejected "x")
  let r := s.tabCheck? 0
  check "tab states: the re-check rejected and a failed declaration is rejected"
    ((match r with | some (.kernelRejected _) => true | _ => false) && !isPassed r)
    s!"{repr r}"
  -- con-leche gave no answer (exit 3): no verdict, never a rejection, never a tick, in its words
  let na := (withVerdict base 0 .ready (.noAnswer "fuel exhausted: whnfCore")).tabCheck? 0
  let naText := (na.map TabCheck.describe).getD ""
  check "tab states: con-leche giving no answer is no verdict, never a rejection or a tick, and \
      says so in its words"
    (tag na == "noVerdict" && !isPassed na &&
      has naText "con-leche gave no answer: fuel exhausted: whnfCore" &&
      !has naText "ejected") naText
  -- the table
  let bad := table.filter fun (_, _, _, _, a, x) => tagOf a != x
  let shown := (bad.take 3).map fun (e, c, ds, d, a, x) =>
    s!"{repr e} {repr c} diags={ds.size} decls={repr (d.map declKernels)} " ++
      s!"got {repr a} expected {x}"
  check "tab states: every combination of the active tab"
    (bad.isEmpty && table.length == 1320) s!"{table.length} cases, {bad.length} differ: {shown}"
  -- the principle
  let independent (c : CheckRun) : Bool := match c with | .accepted => true | _ => false
  let badPassed := table.filter fun (_, c, ds, d, a, _) =>
    isPassed a &&
      !(independent c &&
        (match c with
          | .rejected _ | .declined _ | .failed _ | .noAnswer _ | .pending | .running => false
          | _ => true) &&
        (match d with
          | none => true
          | some d => !d.decls.any fun x => x.kernel == .failed || x.kernel == .pending) &&
        ds.isEmpty)
  check "tab states: passed is never shown for something the status bar would qualify"
    (badPassed.isEmpty && table.any (fun (_, _, _, _, a, _) => isPassed a))
    s!"{badPassed.length} violations"
  -- the dash: no errors or warnings reported and no acceptance of this text
  let weakOnly := table.filter fun (_, c, _, _, a, _) =>
    (match a with | some (.elaborated _) => true | _ => false) && independent c
  check "tab states: elaborated is only a clean text without con-leche's acceptance"
    (weakOnly.isEmpty && table.any (fun (_, _, _, _, a, _) =>
      match a with | some (.elaborated _) => true | _ => false))
    s!"{weakOnly.length} violations"
  -- an unsaved buffer has no acceptance, whatever was accepted of its text before
  let dirtyDoc := fun (st : State) =>
    { st with docs := st.docs.modify 0 fun d => { d with doc := { d.doc with dirty := true } } }
  let acc := (dirtyDoc (withVerdict base 0 .ready .accepted)).tabCheck? 0
  check "tab states: an unsaved buffer is elaborated, never passed, though it was accepted"
    (tag acc == "elaborated") s!"{repr acc}"
  let clean := (withVerdict base 0 .ready .accepted).tabCheck? 0
  check "tab states: a saved text accepted at this generation is passed, without the re-check it \
      is elaborated"
    (isPassed clean && tag ((withVerdict base 0 .ready .none).tabCheck? 0) == "elaborated")
    s!"{repr clean}"
  -- an acceptance of another generation is no acceptance
  let stale := LeanTests.Support.saidAt base 0 fun d _ =>
    { engine := some (.ready, d.editGen), check := some (.accepted, d.editGen + 1) }
  check "tab states: a re-check accepted at another generation is not an acceptance of this one"
    (tag (stale.tabCheck? 0) != "passed") s!"{repr (stale.tabCheck? 0)}"

/-- Another tab's state from what it kept, the read-only and non-Lean cases. -/
def others (check : Check) : IO Unit := do
  let s1 : State := { base with engineRun := .ready, checkRun := .none }
  let s0 := withVerdict s1 1 .ready .none
  let other (st : State) (ds : Array Diag) (d? : Option UIDeclStatuses) : Option TabCheck :=
    (withDoc st 1 ds d?).tabCheck? 1
  let failed := other s0 #[] (some (declsOf [.verified, .failed]))
  check "tab states: another tab with a failed declaration is rejected by the re-check"
    (tag failed == "kernelRejected") s!"{repr failed}"
  let pend := other s0 #[] (some (declsOf [.pending]))
  -- a tab that is not the followed one has no positive mark, and none that waits for one: where
  -- it has no problem it says only that it was checked when last in front
  check "tab states: another tab with a pending declaration says it was checked when last in \
      front, not that the re-check's verdict is to come"
    (pend == some .seen) s!"{repr pend}"
  let ok := other s0 #[] (some (declsOf [.verified]))
  check "tab states: another tab with every declaration verified shows no tick or dash: it was \
      checked when last in front"
    (ok == some .seen) s!"{repr ok}"
  let acc1 := other (withVerdict s0 1 .ready .accepted) #[] (some (declsOf [.verified]))
  check "tab states: another tab whose text the re-check accepted shows no tick: it was checked \
      when last in front, in the dim colour, with a hover that says it is not confirmed"
    (acc1 == some .seen && TabCheck.mark .seen == "·" &&
      (TabCheck.style? base.theme .seen).isNone && has (TabCheck.describe .seen) "not confirmed")
    s!"{repr acc1}"
  -- the tab shown in the other editor group is not the followed one either
  let split := { s0 with docs := s0.docs.extract 0 1, active := 0,
                         other? := some { docs := s0.docs.extract 1 2, active := 0 } }
  let split := withVerdict (withVerdict split 0 .ready .accepted) 0 .ready .accepted
  check "tab states: the followed tab reads its engine's finished check, and the same row read \
      for the other editor group's shown tab (drawn as its own) is not positive"
    (split.follows split.cur && (split.verdictOf split.cur).engine.any (·.1 == .ready) &&
      !(split.inactiveLook.follows split.inactiveLook.cur) &&
      (List.range split.inactiveLook.docs.size).all fun i =>
        !(split.inactiveLook.tabCheck? i matches some (.passed _) | some (.elaborated _)))
    s!"{repr (split.tabCheck? 0)} {repr (split.inactiveLook.tabCheck? 0)}"
  -- a finished check of which not every input is watched: the neutral dot, with the reason
  let cov := (withVerdict base 0 (.uncovered "lakefile.toml is over 1 MiB") .accepted).tabCheck? 0
  let covText := (cov.map TabCheck.describe).getD ""
  check "tab states: the followed tab whose check IDEiL cannot watch every input of shows the \
      neutral dot in the dim colour, never a tick, with a hover that says why"
    (cov == some (.uncovered "lakefile.toml is over 1 MiB") &&
      TabCheck.mark (.uncovered "x") == "·" &&
      (TabCheck.style? base.theme (.uncovered "x")).isNone &&
      has covText "not confirmed as current: lakefile.toml is over 1 MiB" &&
      !has covText "accepted" && !has covText "re-checked") covText
  let line := { s0 with docs := s0.docs.modify 1 fun d => { d with progressLine := some 4 } }
  check "tab states: another tab with a progress line is checking, without a line (the line is \
      the shown document's)"
    (line.tabCheck? 1 == some (.checking none)) s!"{repr (line.tabCheck? 1)}"
  let errs := other s0 #[errDiag, warnDiag] (some (declsOf [.failed]))
  check "tab states: another tab with errors says errors before the re-check"
    (errs == some (.errors 1 1)) s!"{repr errs}"
  -- read-only and non-Lean
  let ro := { s0 with docs := s0.docs.modify 1 fun d => { d with readOnly := true } }
  check "tab states: a read-only file is read-only" (ro.tabCheck? 1 == some (.readOnly false))
    s!"{repr (ro.tabCheck? 1)}"
  check "tab states: a Markdown file has no check state" (s0.tabCheck? 2 == none)
    s!"{repr (s0.tabCheck? 2)}"

/-- Every state with its name, one of each constructor. -/
def allStates : List TabCheck :=
  [.readOnly false, .restricted, .stopped, .checking none, .outdated, .errors 1 0,
    .kernelRejected "x", .warnings 1, .kernelPending, .noVerdict "y", .elaborated "w", .passed "r"]

/-- Whether the list `l` has no repeated element. -/
def distinct (l : List String) : Bool :=
  l.all fun x => (l.filter (· == x)).length == 1

/-- The hover texts and marks of the states. -/
def texts (check : Check) : IO Unit := do
  let news : List TabCheck := [.kernelRejected "x", .kernelPending, .noVerdict "y", .passed "r"]
  let ds := news.map TabCheck.describe
  check "tab states: the hover text of each new state is its own; the re-check's states name it"
    (distinct ds && has ds[0]! "re-check" && has ds[1]! "re-check" &&
      has ds[2]! "gave no verdict" &&
      -- the state without a second checker claims no kernel verdict, in none of these words
      (["kernel", "accepted", "verified", "proved"].all fun w =>
        !has (TabCheck.elaborated "it has unsaved changes").describe w) &&
      (TabCheck.elaborated "w").describe == "Lean's elaborator reported no errors or warnings \
        for this text; not checked by a second checker: w") s!"{ds}"
  check "tab states: the hover text of passed names con-leche's re-check of this saved version"
    (has (TabCheck.passed "con-leche (the verified re-check of the saved file), which \
        accepted it").describe
      "re-checked by con-leche (the verified re-check of the saved file)") ""
  -- the gutter: con-leche's acceptance is the only tick; an elaborated proof is a dash
  let rd : UIDeclStatus := { declOf .notRun with status := .accomplished, constants := #["a"] }
  check "tab states: a declaration's gutter tick is the re-check's acceptance alone"
    (Chrome.declGlyph rd == some ("–", .elaborated) &&
      Chrome.declGlyph { rd with kernel := .verified } == some ("✓✓", .proved) &&
      kernelStateOf {} #["a"] == .notRun &&
      kernelStateOf { accepted := true } #["a"] == .verified &&
      kernelStateOf { accepted := true } #[] == .notRun &&
      kernelStateOf { rejected := true, failing? := some "a" } #["a"] == .failed &&
      kernelStateOf { rejected := true } #["b"] == .fileRejected)
    s!"{repr (Chrome.declGlyph rd)}"
  check "tab states: the status bar has no kernel item"
    (!has (statusText { base with prefs := { base.prefs with statusBar := true } }) "kernel:") ""
  let ms := allStates.map TabCheck.mark
  check "tab states: the marks are distinct across all states" (distinct ms) s!"{ms}"
  -- a check no longer confirmed and a text changed since its check have marks of their own
  let u : TabCheck := .unconfirmed "u"
  check "tab states: an unconfirmed check is marked ? with a hover text of its own"
    (u.mark == "?" && TabCheck.outdated.mark == "Δ" &&
      PxTabs.checkIcon? u != PxTabs.checkIcon? .outdated &&
      -- the only tick is the accepted state's; the state without a second checker is a dash
      (TabCheck.passed "r").mark == "✓✓" && (TabCheck.elaborated "w").mark == "–" &&
      (allStates.filter fun st => has st.mark "✓") == [TabCheck.passed "r"] &&
      PxTabs.checkIcon? (.elaborated "w") == some (Codicon.cp "dash") &&
      !(allStates.map TabCheck.describe).contains u.describe) s!"{u.describe}"
  -- finished without the project's settings: a state of its own, and nothing positive
  let np : TabCheck := .noProject "Lake's lookup of this file was stopped"
  check "tab states: a file checked without the project's settings is marked L? in no success \
      colour, and its hover says so and how to ask Lake again"
    (np.mark == "L?" && !(allStates.map TabCheck.mark).contains np.mark &&
      !np.isProblem && !np.isError && (TabCheck.style? base.theme np).isNone &&
      PxTabs.checkColor? base np == some base.theme.dim.fg &&
      np.describe == "Not checked with the project's settings: Lake's lookup of this file was \
        stopped (Lean: Restart Engine asks Lake again)") np.describe
  let npTab (c : CheckRun) (ds : Array Diag) :=
    (withVerdict (withDoc base 0 ds (some (declsOf [.verified, .verified]))) 0 (.noProject "p")
      c).tabCheck? 0
  check "tab states: without the project's settings no acceptance of a second checker gives a \
      tick or a dash; errors found are still shown as errors"
    (tag (npTab .accepted #[]) == "noProject" &&
      tag (npTab .accepted #[warnDiag]) == "noProject" &&
      npTab .accepted #[errDiag] == some (.errors 1 0)) ""
  -- the gutter: a declaration a second checker accepted shows no tick there either
  let src := "theorem a1 : 1 = 1 := rfl\n\ntheorem a2 : 2 = 2 := sorry"
  let b := Buffer.ofString src
  let dd (n : String) (l : Nat) (st : UIDeclState) : UIDeclStatus :=
    { name := n, kind := "theorem", start := ⟨l, 0⟩, stop := ⟨l, 5⟩, sel := ⟨l, 8⟩, status := st,
      constants := #[n] }
  let dsts : UIDeclStatuses :=
    { decls := #[dd "a1" 0 .accomplished, dd "a2" 2 .sorry],
      text := (List.range b.lineCount).toArray.map b.getLine, version := 1,
      coveredThroughLine := 3, complete := true }
  let dsts := dsts.mergeKernel { accepted := true }
  let g0 : State := { State.ofDoc (({} : EditorDoc).readText src) 100 30 with }
  -- (the statuses those of the engine's run on this text, the re-check's acceptance of this text)
  let g0 := { g0 with docs := g0.docs.modify 0 fun d =>
    { d with declStatus := some { dsts with gen? := some d.editGen, run? := some 1 },
             declFresh := some d.buf.lines.size } }
  let withEngine (e : EngineRun) : State :=
    LeanTests.Support.saidAt g0 0 fun d v =>
      { v with engine := some (e, d.editGen), run := some 1,
               check := some (.accepted, d.editGen) }
  let glyphs (st : State) := [0, 2].map fun l => (Chrome.declMark st l).map (·.1)
  check "tab states: the gutter of a file checked without the project's settings shows no tick \
      and no dash; what was found (a sorry) stays"
    (glyphs (withEngine .ready) == [some "✓✓", some "?"] &&
      glyphs (withEngine (.noProject "p")) == [none, some "?"])
    s!"{glyphs (withEngine .ready)} {glyphs (withEngine (.noProject "p"))}"
  let waits := withEngine .awaitingLake
  check "tab states: before Lake answered for the file its tab reads as in the check, with no tick \
      and no dash beside a declaration, no tick in the bar and no color of a problem"
    (waits.tabCheck? 0 == some (.checking none) && glyphs waits == [none, some "?"] &&
      checkShown { waits with checkLabel := "check: con-leche ✓ 1 (1 ms)" } ==
        checkNotConfirmed &&
      statusItemSlot? { waits with engineRun := .awaitingLake,
                                        engineLabel := "supervised ⟳ [awaiting Lake]" }
        "supervised ⟳ [awaiting Lake]" == none)
    s!"{repr (waits.tabCheck? 0)} {glyphs waits}"

/-- The status bar's colours and the active tab's from one source. -/
def barColours (check : Check) : IO Unit := do
  let s := { base with engineRun := .ready, engineLabel := "supervised idle" }
  let c1 := { s with checkRun := .rejected "x" }
  let c2 := { s with checkRun := .declined "d" }
  let c3 := { s with checkRun := .noAnswer "fuel exhausted: whnfCore" }
  check "tab states: the check item is yellow when con-leche gave no answer, whatever its text says"
    (statusItemSlot? c3 "check: no answer: fuel exhausted: whnfCore" == some .statusItemWarning)
    s!"{repr (statusItemSlot? c3 "check: no answer: fuel exhausted: whnfCore")}"
  let e := { s with engineRun := .restricted, engineLabel := "engine: - (restricted)" }
  check "tab states: the check item is red when rejected and yellow when declined"
    (statusItemSlot? c1 "check: rejected: x" == some .statusItemError &&
      statusItemSlot? c2 "check: declined: d" == some .statusItemWarning)
    s!"{repr (statusItemSlot? c1 "check: rejected: x")} \
      {repr (statusItemSlot? c2 "check: declined: d")}"
  check "tab states: the engine item of a restricted folder is prominent"
    (statusItemSlot? e "engine: - (restricted)" == some .statusItemProminent)
    s!"{repr (statusItemSlot? e "engine: - (restricted)")}"

/-- The presets of the View menu's colour themes. -/
def presets : List (String × ThemeSpec) :=
  [("Dark 2026", .dark2026), ("Dark Modern", .darkModern), ("Dark+", .darkPlusGui),
   ("Dark 16", .dark16), ("Light+", .light), ("Light 2026", .light2026),
   ("IDEiL Dark", .ideilDark), ("IDEiL Light", .ideilLight)]

/-- The colours of the new states in every preset theme: defined, and the error and warning
colours read on the tab's background. -/
def colours (check : Check) : IO Unit := do
  let mut undefined : Array String := #[]
  let mut weak : Array String := #[]
  for (nm, sp) in presets do
    let s := base.setTheme sp
    for c in [TabCheck.kernelRejected "x", .noVerdict "y", .kernelPending, .outdated] do
      if (PxTabs.checkColor? s c).isNone then undefined := undefined.push s!"{nm} {c.mark}"
    let bg := s.theme.editor.bg
    for (what, col) in [("error", (s.theme.diag .error).fg),
        ("warning", (s.theme.diag .warning).fg)] do
      let r := ThemePalette.controlRatio s.theme bg col
      if r < 3 then weak := weak.push s!"{nm} {what} {r}"
  check "tab states: the new states have a colour in every preset theme" undefined.isEmpty
    s!"{undefined}"
  check "tab states: the error and warning colours read on the tab's background (3 : 1)"
    weak.isEmpty s!"{weak}"

/-- All checks of the unit. -/
def run (check : Check) : IO Unit := do
  active check
  others check
  texts check
  barColours check
  colours check

end LeanTests.TabCheckStates
