/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.TabCheckStates
import LeanTests.Support.Mouse
import LeanTests.Support.Said
import Ideil.UI.EngineBridge
import Ideil.Engine.Pool

/-!
# A positive mark only for a current verdict of that same document

A tab says "checked" (`TabCheck.passed`: the success colour, the `check-all` codicon, the hover
"Checked: no errors or warnings; this saved version was re-checked and accepted by …") only when
the engine reported, of that document and of the text as it is now (the report names the
generation it is about), a finished check with no errors or warnings, the buffer saved, and
con-leche's acceptance of that same text, and no re-check that rejected, declined, gave no answer
or failed; without that acceptance it is the dash, `TabCheck.elaborated`. This module checks that
rule:

1. The reproduction: a file the verified re-check rejected, then another tab shown,
   through the reducer (`State.reported`) as the engine bridge sends the items; the left
   tab keeps its own rejection, in its mark and its hover.
2. A tab whose text changed after its report (Replace in Files, a reload from disk, an edit) shows
   that it is out of date (`checking` on the active tab, `outdated` on another), never `passed`;
   a re-check's rejection of an earlier text says so.
3. A property over generated engine states: random sequences of engine reports for random
   documents, edits of random documents and tab switches; after every step, every tab that shows
   `passed` has, in an independent model of what was reported, a report of that same document at
   its current text generation saying `ready`, the re-check's `accepted` of that generation and no
   negative re-check, and its diagnostics are clean; every tab that shows `elaborated` has the
   same without an acceptance.
4. The bridge keeps a re-check's verdict label for a return only with the result it names
   (`EngineBridge.restoreKernel`).
5. The gutter's declaration marks: no tick for a document of which no engine item
   was reported, whatever its statuses say; a declaration below an edit loses its mark until the
   next statuses (`EditorDoc.declFresh`); one above keeps it.
6. The results of the `#cad` commands (`State.shownDiags`). A label such as "exact, not proved"
   stands alone only when the engine reported a finished check of the text as it is now, by the same
   rule as the tick. Else words stand before the result in each place that shows it.
7. A Lean file on the screen beside a focused tab that uses no engine, as a CAD view, is the
   followed one (`State.followed`): it has the tick and its results by the same rule. The file
   beside a Lean file in focus has neither.
-/

namespace LeanTests.VerdictCurrency

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)
open LeanTests.TabCheckStates (base withDoc declsOf)

/-- An engine report for `path` with the given items, about the text generation `gen?` (the
reducer records a `ready` and a re-check's verdict only with one). -/
def report (path : System.FilePath) (gen? : Option Nat := none) (e? : Option EngineRun := none)
    (c? : Option CheckRun := none) (ds? : Option (Array Diag) := none) : EngineUpdate :=
  { path := some path, gen := gen?, engineRun := e?, checkRun := c?, diagnostics := ds?,
    run := some 0 }

/-- Whether `c` is the state of an independent acceptance. -/
def isPassed : Option TabCheck → Bool
  | some (.passed _) => true
  | _ => false

/-- Whether `c` is the dash (no errors or warnings reported, no acceptance). -/
def isElaborated : Option TabCheck → Bool
  | some (.elaborated _) => true
  | _ => false

/-- `s` with tab `i` active (as a tab switch leaves it). -/
def showTab (s : State) (i : Nat) : State := { s with active := i }

/-- 1. The reproduction, through the reducer. -/
def qaCase (check : Check) : IO Unit := do
  let a := base.docs[0]!.doc.path
  let b := base.docs[1]!.doc.path
  -- `a.lean` active: checked, then the re-check rejects it
  let ga := base.docs[0]!.editGen
  let gb := base.docs[1]!.editGen
  let s := base.reported
    (report a (some ga) (some .ready) (some .none) (some #[]))
  let s := s.reported
    (report a (some ga) (c? := some (.rejected "sneaky: not type correct")))
  -- its declarations elaborated, each one merged as verified (the re-check's failing constant,
  -- added by a command, is no declaration's), as in the reproduction's file
  let s := s.reported { path := some a, declStatus := some (declsOf [.verified]) }
  check "verdicts: the active rejected file shows the rejection"
    (TabCheckStates.tag (s.tabCheck? 0) == "kernelRejected") s!"{repr (s.tabCheck? 0)}"
  -- `b.lean` shown: the bridge reports it (busy, then ready, then an accepted check)
  let s := showTab s 1
  let s := s.reported (report b none (some .busy) (some .none))
  let s := s.reported (report b (some gb) (some .ready) (ds? := some #[]))
  -- without the re-check's acceptance: the dash
  check "verdicts: the shown tab without the re-check's acceptance is elaborated, not passed"
    (isElaborated (s.tabCheck? 1)) s!"{repr (s.tabCheck? 1)}"
  let s := s.reported (report b (some gb) (c? := some .accepted))
  let r := s.tabCheck? 0
  check "verdicts: the rejected file keeps its rejection once another tab is active"
    (TabCheckStates.tag r == "kernelRejected" && !isPassed r) s!"{repr r}"
  let tip := (s.tabCheck? 0).map TabCheck.describe
  check "verdicts: its hover names the rejection, never \"accepted by the kernel\""
    (tip.any (fun t => (t.splitOn "Rejected by the re-check").length > 1 &&
      (t.splitOn "accepted").length == 1)) s!"{tip}"
  check "verdicts: the shown tab is its own: passed once the re-check accepted this text"
    (isPassed (s.tabCheck? 1)) s!"{repr (s.tabCheck? 1)}"
  -- the terminal UI's mark: `K✗`, not `✓`
  check "verdicts: the terminal mark of the left tab is K✗"
    ((s.tabCheck? 0).map TabCheck.mark == some "K✗") ""
  -- an inactive tab nothing was reported for has no mark (never passed on its declarations alone)
  let t := withDoc (showTab base 1) 0 #[] (some (declsOf [.verified]))
  check "verdicts: a tab no report was kept for shows nothing, not passed"
    (t.tabCheck? 0 == none) s!"{repr (t.tabCheck? 0)}"

/-- 2. Out-of-date reports. -/
def staleCases (check : Check) : IO Unit := do
  let a := base.docs[0]!.doc.path
  let g := base.docs[0]!.editGen
  let s := base.reported
    (report a (some g) (some .ready) (some .accepted) (some #[]))
  check "verdicts: a clean, saved file the re-check accepted passes" (isPassed (s.tabCheck? 0)) ""
  let w := base.reported
    (report a (some g) (some .ready) (some .none) (some #[]))
  check "verdicts: a clean file without the re-check's acceptance is elaborated, not passed"
    (isElaborated (w.tabCheck? 0)) s!"{repr (w.tabCheck? 0)}"
  -- an update that does not name the generation records no `ready` and no verdict
  let u := base.reported
    (report a none (some .ready) (some .accepted) (some #[]))
  check "verdicts: a report that names no generation records no ready and no verdict"
    ((u.verdictOf u.docs[0]!).engine.isNone &&
      (u.verdictOf u.docs[0]!).check.isNone) s!"{repr (u.verdictOf u.docs[0]!).engine}"
  -- an unsaved buffer is never passed, whatever was accepted of its text
  let dirty := { s with docs := s.docs.modify 0 fun d =>
    { d with doc := { d.doc with dirty := true } } }
  check "verdicts: an unsaved buffer is elaborated, never passed"
    (isElaborated (dirty.tabCheck? 0)) s!"{repr (dirty.tabCheck? 0)}"
  -- the active tab edited: the report is of the text before
  let e := s.modifyDoc fun d => { d with editGen := d.editGen + 1 }
  check "verdicts: an edited active tab is checking, not passed"
    (e.tabCheck? 0 == some (.checking none)) s!"{repr (e.tabCheck? 0)}"
  -- the same tab left, then changed (Replace in Files, a reload): outdated
  let o := (showTab s 1).modifyDoc fun d => d
  let o := { o with docs := o.docs.modify 0 fun d => { d with editGen := d.editGen + 1 } }
  check "verdicts: another tab whose text changed after its report is outdated"
    (o.tabCheck? 0 == some .outdated) s!"{repr (o.tabCheck? 0)}"
  check "verdicts: outdated has its own mark, hover and icon"
    (TabCheck.outdated.mark == "Δ" &&
      (TabCheck.outdated.describe.splitOn "not checked").length > 1 &&
      (PxTabs.checkIcon? .outdated).isSome) ""
  -- Replace in Files on a tab that is not shown moves its text generation on
  let r := (showTab s 1)
  let g0 := r.docs[0]!.editGen
  let r := { r with docs := r.docs.modify 0 fun d => { d with buf := Buffer.ofString "x y\n" } }
  let r := r.setSearch fun st => { st with query := "x", replacement := "z" }
  let hit : SearchHit := { path := a, pos := ⟨0, 0⟩, len := 1, text := "x y" }
  let (r2, _) := r.replaceInBufs #[(0, #[hit])] "z"
  check "verdicts: Replace in Files in a tab that is not shown makes its report out of date"
    (r2.docs[0]!.editGen > g0 && r2.tabCheck? 0 == some .outdated)
    s!"{r2.docs[0]!.editGen} {repr (r2.tabCheck? 0)} {r2.docs[0]!.buf.lines}"
  -- a reload from disk likewise
  let s1 := showTab s 1
  let rl := { s1 with docs := s1.docs.modify 0 (fun d =>
    RunDisk.reloadDoc d d.doc (Buffer.ofString "new\n")) }
  check "verdicts: a tab reloaded from disk is outdated"
    (rl.tabCheck? 0 == some .outdated) s!"{repr (rl.tabCheck? 0)}"
  -- an acceptance of an earlier text is no acceptance of this one
  let k := s.reported (report a (some g) (c? := some .accepted))
  let k := LeanTests.Support.saidAt
    { k with docs := k.docs.modify 0 fun d => { d with editGen := d.editGen + 1 } } 0
    fun d v => { v with engine := some (.ready, d.editGen) }
  check "verdicts: the re-check's acceptance of an earlier text is not passed"
    (!isPassed (k.tabCheck? 0)) s!"{repr (k.tabCheck? 0)}"
  -- con-leche giving no answer is no verdict, of this text or another
  let na := s.reported (report a (some g) (c? := some (.noAnswer "fuel exhausted: whnfCore")))
  check "verdicts: con-leche giving no answer is never passed nor rejected"
    (TabCheckStates.tag (na.tabCheck? 0) == "noVerdict") s!"{repr (na.tabCheck? 0)}"
  -- a re-check rejection of an earlier text says so
  let c := s.reported (report a (some g) (c? := some (.rejected "x")))
  let c := LeanTests.Support.saidAt
    { c with docs := c.docs.modify 0 fun d => { d with editGen := d.editGen + 1 } } 0
    fun d v => { v with engine := some (.ready, d.editGen) }
  let cr := c.tabCheck? 0
  check "verdicts: a re-check's rejection of an earlier text is shown as of an earlier version"
    (match cr with
      | some (.kernelRejected why) => (why.splitOn "earlier version").length > 1
      | _ => false) s!"{repr cr}"

/-- A small linear congruential generator. -/
def nextRand (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- What the independent model knows of one document: per item, the last value reported for it
with the text generation it was reported at, and whether its diagnostics are clean. -/
structure Known where
  /-- The engine item. -/
  engine : Option (EngineRun × Nat) := none
  /-- The re-check item. -/
  check : Option (CheckRun × Nat) := none
deriving Inhabited

/-- The model's record of an engine report for a document at text generation `gen`, the report
naming `g?`: an item that asserts something of one version (`ready`, a re-check's verdict) is
kept only at the named generation (without one the report's item is dropped); the others at
`gen`. -/
def Known.record (m : Known) (gen : Nat) (g? : Option Nat) (e? : Option EngineRun)
    (c? : Option CheckRun) : Known :=
  let upd {α : Type} (versioned : α → Bool) (x? : Option α) (old : Option (α × Nat)) :
      Option (α × Nat) :=
    match x?, g? with
    | some x, some g => some (x, g)
    | some x, none => if versioned x then old else some (x, gen)
    | none, _ => old
  { engine := upd (fun e => match e with | .ready => true | _ => false) e? m.engine
    check := upd (fun c => match c with
      | .accepted | .declined _ | .rejected _ | .failed _ | .noAnswer _ => true | _ => false)
      c? m.check }

/-- Whether the model's record has a re-check verdict that qualifies the file (a rejection,
refusal, missing answer or failure of the re-check of any generation) or something pending. -/
def Known.qualified (k : Known) : Bool :=
  match k.check with
    | some (.rejected _, _) | some (.declined _, _) | some (.failed _, _) => true
    | some (.noAnswer _, _) | some (.pending, _) | some (.running, _) => true
    | _ => false

/-- Whether the model has the re-check's acceptance of generation `gen`. -/
def Known.accepted (k : Known) (gen : Nat) : Bool :=
  match k.check with | some (.accepted, g) => g == gen | _ => false

/-- Whether the model allows `passed` for a saved document at generation `gen` with clean
diagnostics `clean`: ready at `gen`, the re-check's acceptance of `gen`, nothing qualifying it. -/
def allows (k : Known) (gen : Nat) (clean : Bool) : Bool :=
  clean &&
  (match k.engine with | some (.ready, g) => g == gen | _ => false) &&
  k.accepted gen && !k.qualified

/-- Whether the model allows `elaborated` for a saved document at generation `gen`: ready at
`gen` with clean diagnostics, nothing qualifying it, and no acceptance of `gen`. -/
def allowsElaborated (k : Known) (gen : Nat) (clean : Bool) : Bool :=
  clean &&
  (match k.engine with | some (.ready, g) => g == gen | _ => false) &&
  !k.accepted gen && !k.qualified

/-- 3. The property over generated engine states. -/
def property (check : Check) : IO Unit := do
  let engines : Array EngineRun := #[.none, .restricted, .busy, .ready, .ready, .ready, .stopped]
  let checks : Array CheckRun := #[.none, .off, .pending, .running, .accepted, .accepted,
    .declined "d", .rejected "r", .failed "f", .noAnswer "n", .unavailable "u"]
  let mut seed := 2026
  let mut bad : Array String := #[]
  let mut passedSeen := 0
  let mut elaboratedSeen := 0
  let mut steps := 0
  for _run in [0:400] do
    let mut s := base
    let mut model : Array Known := #[{}, {}, {}]
    let mut clean : Array Bool := #[true, true, true]
    for _ in [0:40] do
      steps := steps + 1
      seed := nextRand seed
      let op := (seed / 65536) % 10
      seed := nextRand seed
      let i := (seed / 65536) % 2  -- the two Lean documents
      let path := s.docs[i]!.doc.path
      let gen := s.docs[i]!.editGen
      if op < 5 then
        -- an engine report for document `i`, items chosen at random (some left out)
        seed := nextRand seed
        let e? := if seed % 3 == 0 then none else some engines[(seed / 7) % engines.size]!
        seed := nextRand seed
        let c? := if seed % 3 == 0 then none else some checks[(seed / 7) % checks.size]!
        -- the generation the report names: the text's now, an earlier one, or none
        seed := nextRand seed
        let g? : Option Nat :=
          match (seed / 11) % 5 with
          | 0 => none
          | 1 => some (gen - 1)
          | _ => some gen
        seed := nextRand seed
        let ds? : Option (Array Diag) :=
          if seed % 4 == 0 then some #[LeanTests.TabCheckStates.warnDiag]
          else if seed % 4 == 1 then some #[] else none
        -- the bridge reports the active document; a report about another is what a late poll of
        -- a tab just left carries
        s := s.reported (report path g? e? c? ds?)
        model := model.set! i (model[i]!.record gen g? e? c?)
        -- diagnostics land only for the active document
        if i == s.active then
          if let some ds := ds? then clean := clean.set! i ds.isEmpty
      else if op < 7 then
        -- the text of document `i` changes (an edit, Replace in Files, a reload)
        s := { s with docs := s.docs.modify i fun d => { d with editGen := d.editGen + 1 } }
      else
        -- a tab switch
        s := showTab s i
      for j in [0:2] do
        let d := s.docs[j]!
        let cl := clean[j]! && d.diagnostics.isEmpty
        if isPassed (s.tabCheck? j) then
          passedSeen := passedSeen + 1
          if !allows model[j]! d.editGen cl then
            bad := bad.push s!"tab {j} gen {d.editGen} {repr model[j]!.engine} \
              {repr model[j]!.check}"
        if isElaborated (s.tabCheck? j) then
          elaboratedSeen := elaboratedSeen + 1
          if !allowsElaborated model[j]! d.editGen cl then
            bad := bad.push s!"elaborated: tab {j} gen {d.editGen} {repr model[j]!.engine} \
              {repr model[j]!.check}"
  check s!"verdicts: property: a passed mark implies the re-check's acceptance of that document's \
      current text, an elaborated mark no acceptance ({steps} steps, {passedSeen} passed and \
      {elaboratedSeen} elaborated marks)"
    (bad.isEmpty && passedSeen > 50 && elaboratedSeen > 50) s!"{bad.toList.take 3}"

/-- 4. The bridge's labels on a return. -/
def bridge (check : Check) : IO Unit := do
  let snap : EngineBridge.Local :=
    { path := "/w/a.lean", lastCheckLabel := some "check: con-leche ✓ 3",
      lastCheckRun := some .accepted }
  let cur := EngineBridge.restoreDoc { path := "/w/a.lean" } snap
  let r := EngineBridge.restoreKernel cur snap 7 true
  check "verdicts: bridge: a pass label without the result it names is not brought back"
    (r.lastCheckRun.isNone && r.lastCheckLabel.isNone) ""
  let r2 := EngineBridge.restoreKernel cur snap 7 false
  check "verdicts: bridge: nor for another text" (r2.lastCheckRun.isNone) ""
  let pend := EngineBridge.restoreDoc { path := "/w/a.lean" }
    { snap with lastCheckRun := some .pending, lastCheckLabel := some "check: pending" }
  let r3 := EngineBridge.restoreKernel pend snap 7 false
  check "verdicts: bridge: a pending check comes back as it was"
    (r3.lastCheckRun == some .pending) ""

/-- 5. The gutter's marks after an edit above or below a declaration. -/
def gutter (check : Check) : IO Unit := do
  let text := "theorem a : True := trivial\n\ntheorem b : True := trivial\n"
  let lines := (Document.decode text).buf.lines
  let decl (n : String) (l : Nat) : UIDeclStatus :=
    { name := n, kind := "theorem", start := ⟨l, 0⟩, stop := ⟨l, 27⟩, sel := ⟨l, 8⟩,
      status := .accomplished, kernel := .verified, constants := #[n] }
  let ds : UIDeclStatuses :=
    { decls := #[decl "a" 0, decl "b" 2], text := lines, complete := true,
      gen? := some base.docs[0]!.editGen, run? := some 0 }
  let s := { base with docs := base.docs.modify 0 fun d => d.readText text }
  let s := s.reported { path := some s.docs[0]!.doc.path, declStatus := some ds }
  -- statuses alone are no statement that the engine finished this text: no engine item was
  -- reported of the document, so the tick is not shown
  let dash := { ds with decls := ds.decls.map fun d => { d with kernel := .notRun } }
  let sDash := s.reported { path := some s.docs[0]!.doc.path, declStatus := some dash }
  check "verdicts: gutter: while no engine says anything of the document a verified or \
      elaborated declaration shows no tick and no dash"
    ((s.verdictOf s.docs[0]!).engine.isNone && (Chrome.declMark s 0).isNone &&
      (Chrome.declMark s 2).isNone && (Chrome.declMark sDash 0).isNone)
    s!"{(Chrome.declMark s 0).map (·.1)} {(Chrome.declMark sDash 0).map (·.1)}"
  -- a `ready` that names no generation is dropped by the reducer: still no tick
  let sDrop := s.reported (report s.docs[0]!.doc.path none (some .ready))
  check "verdicts: gutter: a ready report that names no generation brings no tick"
    ((sDrop.verdictOf sDrop.docs[0]!).engine.isNone && (Chrome.declMark sDrop 0).isNone) ""
  let s := s.reported
    (report s.docs[0]!.doc.path (some s.docs[0]!.editGen) (some .ready))
  check "verdicts: gutter: the engine's finished check alone brings no tick: the statuses' own \
      verified state is not the document's acceptance"
    ((Chrome.declMark s 0).map (·.2) == some .elaborated) ""
  let s := s.reported
    (report s.docs[0]!.doc.path (some s.docs[0]!.editGen) none (some .accepted))
  check "verdicts: gutter: both declarations are marked once the engine stated this text finished \
      and the re-check accepted it"
    ((Chrome.declMark s 0).map (·.2) == some .proved &&
      (Chrome.declMark s 2).map (·.2) == some .proved) ""
  -- one rule for the tab, the gutter, the bar and the press: each loses the acceptance with it
  let agree (t : State) : Bool :=
    let d := t.docs[0]!
    let tab := isPassed (t.tabCheck? 0)
    let tick := (Chrome.declMark t 0).map (·.2) == some .proved
    let words := ((Chrome.declShown t 0).map State.declStatusText).any
      (·.endsWith ", accepted by a second checker")
    let bar := ((checkShown { t with checkLabel := "check: con-leche ✓ 2" }).splitOn "✓").length > 1
    let acc := d.recheckAccepted (t.verdictOf d)
    tab == acc && tick == acc && words == acc && bar == acc
  let path := s.docs[0]!.doc.path
  let gen := s.docs[0]!.editGen
  let variants : List (String × State) :=
    [("accepted", s),
     ("a re-check asked for", s.reported (report path none none (some .pending))),
     ("a re-check running", s.reported (report path none none (some .running))),
     ("con-leche gave no answer",
       s.reported (report path (some gen) none (some (.noAnswer "fuel exhausted: whnfCore")))),
     ("the engine checking again", s.reported (report path none (some .busy))),
     ("the engine stopped", s.reported (report path none (some .stopped))),
     ("no longer confirmed", s.reported (report path none (some (.unconfirmed "w")))),
     ("restricted", s.reported (report path none (some .restricted))),
     ("its file renamed", s.modifyDoc fun d => d.withPath "/w/renamed.lean" "renamed.lean"),
     ("its tab closed and opened again", s.modifyDoc fun d => { d with uid := d.uid + 100 }),
     ("no project settings", s.reported (report path (some gen) (some (.noProject "p")))),
     ("an acceptance of another version",
       s.reported (report path (some (gen + 1)) none (some .accepted))),
     ("unsaved changes", s.modifyDoc fun d => { d with doc := { d.doc with dirty := true } }),
     ("a check in progress", s.modifyDoc fun d => { d with progressLine := some 0 })]
  let off := variants.filter fun (_, t) => !agree t
  check "verdicts: one rule: the tab's double tick, the gutter's tick, the words of a press on it \
      and the bar's check item show the acceptance in exactly the same states"
    (off.isEmpty && s.docs[0]!.recheckAccepted (s.verdictOf s.docs[0]!) &&
      (variants.drop 1).all fun (_, t) => !t.docs[0]!.recheckAccepted (t.verdictOf t.docs[0]!))
    s!"{off.map (·.1)}"
  -- a tab re-pointed at another file has nothing an engine said of the old name: nothing is said
  -- of it, its tab says no engine is kept for it, and no declaration keeps a mark
  let moved := s.modifyDoc fun d => d.withPath "/w/renamed.lean" "renamed.lean"
  check "verdicts: a tab given another path has no verdict (its tab says it is not confirmed), \
      keeps its text and its version tag, and shows no mark beside a declaration"
    ((moved.verdictOf moved.docs[0]!).engine.isNone &&
      moved.tabCheck? 0 == some (.unconfirmed State.notKeptWhy) && moved.docs[0]!.editGen == gen &&
      moved.docs[0]!.buf.lines == s.docs[0]!.buf.lines && (Chrome.declMark moved 0).isNone &&
      (Chrome.declMark moved 2).isNone)
    s!"{repr (moved.tabCheck? 0)}"
  -- the dash is the word of an engine that runs: none beside a declaration of a document whose
  -- engine is stopped, gone, no longer confirmed or refused; what was found wrong stays. While
  -- the engine checks again, the dash stays only when the engine confirmed this visit in the run
  -- its statuses were asked in (or an earlier one): never from an engine that confirmed nothing
  let confirmedDash := sDash.reported (report path (some gen) (some .ready))
  let dashOf (e : EngineRun) :=
    (Chrome.declMark (confirmedDash.reported (report path none (some e))) 0).map (·.2)
  let unconfirmedBusy :=
    (Chrome.declMark (sDash.reported (report path none (some .busy))) 0).map (·.2)
  let againBusy :=
    (Chrome.declMark (((confirmedDash.reported (report path none (some .stopped))).reported
      (report path none (some .busy)))) 0).map (·.2)
  let bad := { ds with
    decls := ds.decls.map fun d => { d with status := .error, kernel := .notRun } }
  let sBad := (s.reported { path := some path, declStatus := some bad }).reported
    (report path none (some .stopped))
  check "verdicts: gutter: no dash beside a declaration while the document's engine is stopped, no \
      longer confirmed, restricted or none; a busy engine's dash stays only after it confirmed \
      the visit, and a stopped engine's error stays"
    (dashOf .stopped == none && dashOf (.unconfirmed "w") == none && dashOf .restricted == none &&
      dashOf .none == none && dashOf .busy == some .elaborated && unconfirmedBusy == none &&
      againBusy == none && (Chrome.declMark sBad 0).map (·.2) == some .failed)
    s!"{repr (dashOf .stopped)} {repr (dashOf .busy)} {repr unconfirmedBusy} {repr againBusy} \
      {repr ((Chrome.declMark sBad 0).map (·.2))}"
  -- statuses whose count of leading current lines is not known (after a reload) mark nothing
  let sDash := sDash.reported (report path (some gen) (some .ready))
  let stale := sDash.modifyDoc fun d => { d with declFresh := none }
  check "verdicts: gutter: statuses with no count of the lines they still describe mark nothing"
    ((Chrome.declMark sDash 0).isSome && (Chrome.declMark stale 0).isNone) ""
  -- the statuses are of one run of the engine: a finished check reported in a later run draws no
  -- tick from them, also when a report carried them together with a busy item
  let later := s.reported { report path (some gen) (some .ready) with run := some 1 }
  let both := (s.reported { report path none (some .busy) with declStatus := some ds }
    ).reported { report path (some gen) (some .ready) with run := some 1 }
  let fresh := later.reported
    { path := some path, gen := some gen, run := some 1,
      declStatus := some { ds with run? := some 1 } }
  check "verdicts: one rule: statuses of a run before draw no tick beside the finished check of a \
      later run, in whatever order their reports came; the later run's statuses do"
    ((Chrome.declMark later 0).map (·.2) == some .elaborated &&
      (Chrome.declMark both 0).map (·.2) == some .elaborated &&
      (Chrome.declMark fresh 0).map (·.2) == some .proved)
    s!"{(Chrome.declMark later 0).map (·.1)} {(Chrome.declMark both 0).map (·.1)} \
      {(Chrome.declMark fresh 0).map (·.1)}"
  -- an edit on the blank line between them (the dash: a tick is of the text before any edit)
  let (e, _) := (sDash.modifyDoc fun d => { d with buf := d.buf.setCursor ⟨1, 0⟩ }).edit
    (fun b => b.insertText "-- x")
  check "verdicts: gutter: an edit above keeps the mark of a declaration above it, not below"
    ((Chrome.declMark e 0).isSome && (Chrome.declMark e 2).isNone)
    s!"{e.cur.declFresh} {(Chrome.declMark e 2).isSome}"

/-- 6. The empty Problems tab never reads as "checked and clean" while open Lean files are not. -/
def problemsText (check : Check) : IO Unit := do
  -- the Markdown file as opening it makes it (its language from its name)
  let b := { base with docs := base.docs.modify 2 (·.withLang) }
  check "verdicts: the empty Problems tab counts the open Lean files without a finished check"
    (b.problemsEmptyText ==
      "No problems found in the open files or the last build; 2 open Lean files are not checked")
    b.problemsEmptyText
  let s := b.reported
    (report base.docs[0]!.doc.path (some base.docs[0]!.editGen) (some .ready))
  let s := s.reported
    (report base.docs[1]!.doc.path (some base.docs[1]!.editGen) (some .ready))
  check "verdicts: with every open Lean file checked it says no problems, plainly"
    (s.problemsEmptyText == "No problems in the open files or the last build") s.problemsEmptyText

/-- The rules the board itself holds, without a bridge: a row is read only by the tab it is of, a
published board replaces the one held, and a finished check reads as one only for the followed
tab. -/
def boardRules (check : Check) : IO Unit := do
  let v : DocVerdict :=
    { engine := some (.ready, 0), check := some (.accepted, 0) }
  let b := Board.ofRows #[{ path := "/w/a.lean", uid := 5, verdict := v }]
  check "verdicts: the board's row of a path is read only by the tab it is of: the same path with \
      another tab's identity, with no identity, and another path with that identity read nothing"
    (b.find? "/w/a.lean" 5 == some v && (b.find? "/w/a.lean" 6).isNone &&
      (b.find? "/w/a.lean" 0).isNone && (b.find? "/w/b.lean" 5).isNone) ""
  let s : State := { base with board := b }
  let s1 := s.applyEngineUpdate
    { board := some (Board.ofRows #[{ path := "/w/c.lean", uid := 7, verdict := v }]) }
  check "verdicts: a published board replaces the one held as a whole: a row the new board does \
      not have is gone"
    ((s1.board.find? "/w/a.lean" 5).isNone && s1.board.find? "/w/c.lean" 7 == some v &&
      s1.board.toRows.size == 1) s!"{s1.board.toRows.size} rows"
  check "verdicts: a finished check read for a tab that is not the followed one is no finished \
      check: the engine item reads seen, and the rule of the tick fails"
    (v.notFollowed.engine == some (.seen, 0) && v.finishedAt 0 && v.recheckAccepted 0 false &&
      !v.notFollowed.finishedAt 0 && !v.notFollowed.recheckAccepted 0 false)
    s!"{repr v.notFollowed.engine}"
  -- two tabs at two paths, each with a row that says `ready`: only the followed one reads it
  let two := LeanTests.Support.saidAt (LeanTests.Support.saidAt base 0 fun _ _ => v) 1 fun _ _ => v
  let two := { two with active := 0 }
  check "verdicts: of two tabs whose rows both say ready, only the followed tab reads ready; the \
      other reads seen, whatever the board holds"
    (two.docs.size ≥ 2 && (two.verdictOf two.docs[0]!).engine == some (.ready, 0) &&
      (two.verdictOf two.docs[1]!).engine == some (.seen, 0) &&
      (({ two with active := 1 }).verdictOf two.docs[0]!).engine == some (.seen, 0))
    s!"{repr (two.verdictOf two.docs[0]!).engine} {repr (two.verdictOf two.docs[1]!).engine}"

/-- Results of `#cad` with the labels that `CadView.Cad.reportText` gives them, and those of parts
of several bodies in each form of the first line (`CadView.Cad.totalText`). -/
def cadResults : Array String :=
  #["volume 24, exact, not proved\narea 52, exact, not proved",
    "volume about 0.181985, approximate\narea about 3.1, approximate",
    "volume 12.5664 ± 0.0005, guaranteed, for a recipe marked rounded",
    "volume 12.5664 ± 0.0005, guaranteed",
    "2 bodies, volume 64, exact, not proved (64.0000 ± 0.0001, computed bounds, not \
      proved)\n  a: 32, exact, not proved\n  b: 32, exact, not proved",
    "1 body, volume about 3.1, approximate\n  a: about 3.1, approximate",
    "2 bodies, 1 without a volume\n  a: 32.0000 ± 0.0001, guaranteed\n  b: no volume",
    "12 bodies, 3 still being measured, 1 without a volume\n  a: 32, exact, not proved",
    "2 bodies, 1 in floating point, so the volumes are not added up\n  a: 32, exact, not proved",
    "2 bodies, no volume for all of them together\n  a: 32, exact, not proved",
    "2 bodies, no volume for all of them together: a and b overlap\n  a: 32, exact, not proved"]

/-- Messages that are no such results: without a label, without the volume at the start, or with
the label on another line. -/
def notResults : Array String :=
  #["volume 24", "the volume 24, exact, not proved", "volume control\n8, exact, not proved",
    "bodies, volume 24, exact, not proved", "2 bodies are here", "2 bodies, of course",
    "the 2 bodies, volume 24, exact, not proved"]

/-- Messages of a document, with `lead` before each result: the results, the others, and the texts
of the results as errors. -/
def cadMessages (lead : String := "") : Array Diag :=
  let message (severity : Severity) (l : Nat) (m : String) : Diag :=
    { start := ⟨l, 0⟩, stop := ⟨l, 4⟩, severity, message := m }
  cadResults.mapIdx (fun i m => message .info i (lead ++ m)) ++
    notResults.map (message .info 2) ++ cadResults.map (message .error 3)

/-- A terminal editor with `a.lean` in front of `b.lean`, the infoview, and the Problems list. The
engine finished `a.lean`, which has the first two results of `cadResults`. -/
def drawing : State :=
  let doc (p : String) : EditorDoc :=
    { buf := Buffer.ofString "#cad a\n#cad b\n", doc := { path := s!"/w/{p}" } }
  let s : State := { docs := #[doc "a.lean", doc "b.lean"], cols := 360, rows := 40 }
  let s := (Command.run .problems
    { s with prefs := { s.prefs with infoview := true, infoWidth := 130 } }).1
  let d := s.docs[0]!
  s.reported (report d.doc.path (some d.editGen) (some .ready)
    (ds? := some (cadMessages.extract 0 2)))

/-- What stands before each "volume 24" in the rows of the screen that `s` draws. -/
def beforeVolumes (s : State) : List String :=
  let scr := render s s.cols s.rows
  (List.range s.rows).flatMap fun r => ((scr.rowText r).splitOn "volume 24").dropLast

/-- 7. A tab without an engine has the focus, and a Lean file is beside it on the screen. -/
def besideCases (check : Check) : IO Unit := do
  let a := base.docs[0]!
  let a := { a with uid := 71 }.readText a.buf.toString
  let b := { base.docs[1]! with uid := 72 }
  let path := a.doc.path
  let view : EditorDoc :=
    { a with uid := 77, kind := .cad path, lang := .text, readOnly := true, diagnostics := #[],
             doc := { a.doc with path := RunCad.viewPath path } }
  let s : State := { base with docs := #[view, b], active := 0, cols := 200, errorLens := true,
                               other? := some { docs := #[a], active := 0 } }
  -- (the results alone: a tab whose messages have an error has no tick)
  let results (lead : String := "") : Array Diag :=
    (cadMessages lead).filter (·.severity == .info)
  let whole := report path (some a.editGen) (some .ready) (some .accepted) (some results)
  let done := s.reported whole
  let file (s : State) : EditorDoc := (s.otherCur?).getD default
  let tick (s : State) : Bool := isPassed (s.inactiveLook.tabCheck? 0)
  check "beside: the file beside a CAD view is the followed tab, and the bridge reads it"
    (done.follows (file done) && !done.follows done.cur && done.engineView.cur.uid == a.uid &&
      done.inactiveLook.follows done.inactiveLook.cur) ""
  check "beside: its messages arrive there, not in the view, and the focus stays"
    ((file done).diagnostics == results && done.cur.diagnostics.isEmpty &&
      done.cur.uid == 77 && done.activeGroup == s.activeGroup) ""
  check "beside: its results stand without words, and its tab has the tick"
    (done.shownDiags (file done) == results && tick done)
    s!"{repr (done.inactiveLook.tabCheck? 0)}"
  let why := "Dimensions was rebuilt since this file was checked"
  let old := done.reported (report path none (some (.unconfirmed why)))
  check "beside: an import that was built again takes the tick, and words stand before the results"
    (!tick old && old.shownDiags (file old) == results s!"{why}: ") ""
  let edited := { done with other? := done.other?.map fun g =>
    { g with docs := g.docs.modify 0 fun d => { d with editGen := d.editGen + 1 } } }
  check "beside: an edit of the file takes the tick, and words stand before the results"
    (!tick edited && edited.shownDiags (file edited) == results "from the last check: ") ""
  -- a Lean file gets the focus in the group of the view: it alone is followed
  let other := { done with active := 1 }
  check "beside: with a Lean file in focus, the file beside it is not followed: no tick, and words"
    (other.follows other.cur && !other.follows (file other) && other.engineView.cur.uid == b.uid &&
      !tick other && other.shownDiags (file other) == results "from the last check: ") ""
  let nav := s.reported { whole with definitions := some (3, #[]) }
  check "beside: an answer about the cursor of the file beside does not act on the focused tab"
    (nav.navInbox.size == s.navInbox.size) ""
  -- the words for a file on the screen
  let said (why : String) : String :=
    match (EngineBridge.besideWords { engine := some (.unconfirmed why, 1) }).engine with
    | some (.unconfirmed w, _) => w
    | _ => ""
  check "beside: no word calls a file on the screen hidden, and other reasons stay as they are"
    (!(said EngineBridge.hiddenBusyWhy).contains "hidden" &&
      !(said EngineBridge.pendingWhy).contains "hidden" && said why == why) ""

/-- 6. The results of the `#cad` commands. -/
def cad (check : Check) : IO Unit := do
  let a := base.docs[0]!.doc.path
  let g := base.docs[0]!.editGen
  let ready := base.reported (report a (some g) (some .ready) (ds? := some cadMessages))
  let shown (s : State) : Array Diag := s.shownDiags s.docs[0]!
  let texts (s : State) : Array String := (shown s).map (·.message)
  let last := "from the last check: "
  let why := "Dimensions was rebuilt since this file was checked"
  check "cad: the results of a finished check of this text stand as they are"
    (shown ready == cadMessages) s!"{texts ready}"
  let cases : List (String × State × String) :=
    [("a finished check of another text",
        ready.reported (report a (some (g + 1)) (some .ready)), last),
      ("an edit", ready.modifyDoc fun d => { d with editGen := d.editGen + 1 }, last),
      ("another tab in front", showTab ready 1, last),
      ("nothing reported", withDoc base 0 cadMessages none, last),
      ("an import that was built again", ready.reported (report a none (some (.unconfirmed why))),
        s!"{why}: "),
      ("a finished check without the project's settings",
        ready.reported (report a (some g) (some (.noProject "p"))), "p: "),
      ("such a check of another text",
        ready.reported (report a (some (g + 1)) (some (.noProject "p"))), last),
      ("inputs that are not all watched",
        ready.reported (report a (some g) (some (.uncovered "c"))), "c: "),
      ("Lake's answer to come", ready.reported (report a (some g) (some .awaitingLake)),
        "not confirmed yet: "),
      ("a check that runs", ready.reported (report a none (some .busy)), "not confirmed yet: ")] ++
    ([.stopped, .restricted, .unread, .seen, .none] : List EngineRun).map fun e =>
      (s!"{repr e}", ready.reported (report a none (some e)), last)
  -- a `#cad` with a warning: its volume and label come first after the line, then the warning
  let volume := "volume 4.93481 ± 0.00003, guaranteed"
  let warned : Array Diag :=
    #[{ start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .warning, message := "no boundary\nmore" },
      { start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .info, message := volume ++ "\nmore" }]
  let wide (s : State) : State := { s with cols := 200, errorLens := true }
  let warnedReady := wide <|
    base.reported (report a (some g) (some .ready) (ds? := some warned))
  let lensOf (s : State) : String :=
    let scr := render s s.cols s.rows
    let l := layout s
    ((scr.rowText l.text.y).drop l.text.x).toString
  let has (s : State) (t : String) : Bool := (lensOf s).contains t
  check "cad: a warning on the line comes after the volume and its label"
    (has warnedReady (volume ++ "  no boundary")) (lensOf warnedReady)
  check "cad: the volume before a warning keeps the words of a result that is not confirmed"
    (has (warnedReady.modifyDoc fun d => { d with editGen := d.editGen + 1 })
      (last ++ volume ++ "  no boundary")) ""
  check "cad: the messages of a line with a warning keep their order and text"
    (shown warnedReady == warned &&
      (warnedReady.diagsOnLine 0)[0]?.any (·.severity == .warning)) ""
  check "cad: a warning beside another information message stands alone after the line"
    (let s := wide <| base.reported (report a (some g) (some .ready)
      (ds? := some (warned.modify 1 ({ · with message := "a note" }))))
     has s "no boundary" && !has s "a note") ""
  for (what, s, lead) in cases do
    check s!"cad: {what}: words stand before each result, and before no other message"
      (shown s == cadMessages lead) s!"{texts s}"
  -- the error of a `#guard_msgs` that does not match quotes what the command said
  let guard : Diag :=
    { start := ⟨0, 0⟩, stop := ⟨0, 4⟩, severity := .error
      message := "❌️ Docstring on `#guard_msgs` does not match generated message:\n\n\
      + info: volume 24, exact, not proved" }
  let guarded := base.reported (report a (some g) (some .ready) (ds? := some #[guard]))
  let edited := guarded.modifyDoc fun d => { d with editGen := d.editGen + 1 }
  check "cad: a failed #guard_msgs that quotes a result has the words when it is not confirmed"
    (shown guarded == #[guard] && texts edited == #[last ++ guard.message])
    s!"{texts guarded} {texts edited}"
  -- what is drawn: the message after the line, the infoview, the Problems list, the message line
  -- (F8 goes to the second result, and then to the first)
  let first (s : State) : State := ((s.diagNav true).1.diagNav true).1
  let front := first drawing
  let drawn := beforeVolumes front
  check "cad: the screen shows a confirmed result in each place as it is"
    (drawn.length == 4 && drawn.all fun x => !x.endsWith ": from the last check: ") s!"{drawn}"
  let path := drawing.docs[0]!.doc.path
  let outdated := drawing.reported (report path none (some (.unconfirmed why)))
  let led := beforeVolumes (first outdated)
  check "cad: the screen has the words before the result in each of these places"
    (led.length == drawn.length && led.all (·.endsWith s!"{why}: ")) s!"{led}"
  let hidden := beforeVolumes (showTab drawing 1)
  check "cad: the list has them before the result of a hidden tab"
    (hidden.length == 1 && hidden.all (·.endsWith last)) s!"{hidden}"
  let split := (drawing.moveTabToOther 1).1
  let beside := beforeVolumes split
  check "cad: the list and the line have them in the other half of a split"
    (split.isSplit && split.cur.doc.path != path && beside.length == 2 &&
      beside.all (·.endsWith last)) s!"{beside}"
  -- a text that a key wrote, and then an update of the engine bridge, which has the new board
  let quote := front.message
  let after (message : String) (then_ : State) (ds? : Option (Array Diag)) : String :=
    (({ drawing with message, toastSeen := message }).applyEngineUpdate
      { path := some path, board := some then_.board, diagnostics := ds? }).message
  check "cad: the message line quotes a confirmed result while it is confirmed"
    (quote.contains "volume 24, exact, not proved" && after quote drawing none == quote)
    s!"{quote} | {after quote drawing none}"
  check "cad: the message line does not keep a result that is not confirmed any more"
    (after quote outdated none == "") (after quote outdated none)
  check "cad: the message line does not keep a result when the check has others"
    (after quote drawing (some #[]) == "") (after quote drawing (some #[]))
  check "cad: the message line keeps another text"
    (after "Saved a.lean" outdated (some #[]) == "Saved a.lean")
    (after "Saved a.lean" outdated (some #[]))
  -- a text that a key or a press on the gutter wrote, and then the tab is left with the mouse,
  -- which does not clear the message line
  let step (s : State) (e : Event) : State := (update s e).1
  let press (s : State) (at_ : Layout → Nat × Nat) : State :=
    let (x, y) := at_ (layout s)
    step s (LeanTests.Support.Mouse.press x y)
  let key (s : State) : State := step (step s (.key (.fn 8))) (.key (.fn 8))
  let mark (s : State) : State := press s fun l => (l.gutter.x + l.gutter.w - 1, l.gutter.y)
  let halves := ((drawing.moveTabToOther 1).1.focusGroup 0).1
  let toTab (s : State) : State := press s fun l =>
    let items := (s.tabBarItems l.tabBar.w).2.2
    (l.tabBar.x + ((items.find? (·.1 == 1)).map (·.2.1)).getD 0 + 2, l.tabBar.y)
  let toHalf (s : State) : State := press s fun l => (l.splitBorder.x + 20, l.gutter.y + 9)
  for (written, write) in [("F8", key), ("the gutter", mark)] do
    for (left, s, leave) in [("another tab", drawing, toTab), ("the other half", halves, toHalf)] do
      let s := PxDialog.noteMessage (write s)
      let s' := leave s
      check s!"cad: {written}, then a press on {left}: the message line does not keep the result"
        (State.quotesCadResult s.message && s.cur.doc.path == path && s'.cur.doc.path != path &&
          s'.message == "" && s'.toastSeen == "") s!"{s.message} | {s'.message} | {s'.toastSeen}"
  -- the text of the tab changes without a key: its file is loaded again
  let again := (key drawing).modifyDoc fun d => { d with editGen := d.editGen + 1 }
  let ready := again.reported (report path (some again.cur.editGen) (some .ready))
  let checked := again.applyEngineUpdate
    { path := some path, board := some ready.board, diagnostics := some (cadMessages.extract 1 2) }
  check "cad: the message line does not keep a result of the text before"
    (State.quotesCadResult again.message && checked.message == "")
    s!"{again.message} | {checked.message}"
  -- the older toasts of the pixel window
  let stacked (message : String) : Array String :=
    let s := PxDialog.noteMessage { drawing with message, nowMs := 1000 }
    (PxDialog.noteMessage { s with message := "Reloaded", nowMs := 9000 }).toastStack.map (·.1)
  check "cad: no older toast quotes a result, and one with another text stays"
    (stacked quote == #[] && stacked "Saved a.lean" == #["Saved a.lean"])
    s!"{stacked quote} {stacked "Saved a.lean"}"
  let passed := s!"{Comparator.passWords}: 1 declarations, 0 sorry, axioms of top: none"
  check "audit: no older toast says that the statements match"
    (stacked passed == #[]) s!"{stacked passed}"

/-- All checks of the unit. -/
def run (check : Check) : IO Unit := do
  boardRules check
  qaCase check
  staleCases check
  property check
  bridge check
  gutter check
  problemsText check
  cad check
  besideCases check

end LeanTests.VerdictCurrency
