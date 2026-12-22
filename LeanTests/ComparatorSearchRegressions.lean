/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Keys
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Render
import Ideil.Project.Setup
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.EngineBridge.Poll
import Ideil.UI.Panel

/-!
# Regression checks: Comparator verdicts, paste into Find in Files, status bar

Regression checks for the Comparator audit's incomplete answers and its flow, manifest package
directories, pasting into the Find in Files box and the palette, and the chrome status bar's
`1 fix` item, run from `LeanTests/Gui.lean`'s `main` on pure state and the stub backend.
-/

namespace ComparatorSearchRegressions

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check evs)

private def docAt (path text : String) (existed : Bool := true) : EditorDoc :=
  { buf := Buffer.ofString text, doc := { path := path, existed } }

private def decl (name kind : String) (line : Nat) (ty : String) : UIAuditDecl :=
  { name, kind, line, typeText := ty, hasSorry := false, axioms := #["propext"] }

private def chal : Array UIAuditDecl := #[decl "double" "definition" 2 "Nat → Nat",
  decl "double_eq" "theorem" 4 "∀ (n : Nat), double n = 2 * n"]

private def errDiag : Diag :=
  { start := ⟨5, 0⟩, stop := ⟨5, 3⟩, severity := .error, message := "unknown module prefix" }

/-- What the engines say of the two tabs of `s` (`State.board`): `chal` and `sol` for the present
text of the tab (`none`: no row). -/
def saying (s : State) (chal sol : Option EngineRun) : State :=
  let rows := s.docs.filterMap fun d => do
    if d.kind.isDiff then none
    let path := d.doc.path.toString
    let run ← if path == "/p/Solution.lean" then sol else chal
    some { path, uid := d.uid, verdict := { engine := some (run, d.editGen) } }
  { s with board := Board.ofRows rows }

/-- Two tabs (Challenge active), each checked by a supervised engine that watches its imports. -/
def pairState (chalBusy : Bool := false) : State :=
  let ch := docAt "/p/Challenge.lean" "def double (n : Nat) : Nat := n + n\n"
  let sl := docAt "/p/Solution.lean" "import P\ndef double (n : Nat) : Nat := n + n\n"
  let ch := if chalBusy then { ch with progressLine := some 0 } else ch
  let docs := #[{ ch with uid := 4, importStamp? := some 3 },
    { sl with uid := 5, importStamp? := some 3 }]
  let s := { State.ofDoc ch 120 40 with docs, active := 0, engineLabel := "supervised idle" }
  saying s (some .ready) (some .ready)

/-- Answer the pending audit request of the active tab. -/
def answer (s : State) (ds : Array UIAuditDecl) (ready : Bool := true)
  (diags? : Option (Array Diag) := none) : State :=
  s.applyEngineUpdate
    { path := some s.doc.path, audit := some (s.navReqId, ds), auditReady := some ready,
      diagnostics := diags?,
      auditErrors := some ((diags?.getD #[]).filter (·.severity == .error)).size }

/-- The checks of the Comparator audit: the incomplete reasons, when it is asked, and the no-pair
messages. -/
def auditTests (check : Check) : IO Unit := do
  let e (ds : Array UIAuditDecl) (ready := true) (errors := 0) : AuditCacheEntry :=
    { path := "", version := default, decls := ds, ready, errors }
  -- every reason of `Comparator.incomplete?`
  check "Challenge not elaborated is incomplete"
    (Comparator.incomplete? (e #[] false) (e chal) ==
      some "engine answered nothing for Challenge.lean (still elaborating?)") ""
  check "empty Challenge is incomplete"
    (Comparator.incomplete? (e #[]) (e chal) == some "Challenge.lean has no declarations") ""
  check "Solution not elaborated is incomplete"
    (Comparator.incomplete? (e chal) (e #[] false) ==
      some "engine answered nothing for Solution.lean (still elaborating?)") ""
  check "Solution with errors is incomplete"
    (Comparator.incomplete? (e chal) (e chal (errors := 2)) == some "Solution.lean has errors: 2")
      ""
  check "Comparator: a Challenge with errors gives no match verdict"
    (Comparator.incomplete? (e chal (errors := 1)) (e chal) == some "Challenge.lean has errors: 1")
      ""
  let gap := some "imports not built: A"
  check "Comparator: a file whose imports Lake does not confirm gives no verdict"
    (Comparator.incomplete? { e chal with gap? := gap } (e chal) ==
        some "Challenge.lean: imports not built: A" &&
      Comparator.incomplete? (e chal) { e chal with gap? := gap } ==
        some "Solution.lean: imports not built: A") ""
  check "comparator: complete answers compare as complete"
      (Comparator.incomplete? (e chal) (e chal) == none) ""
  -- a save drops the kept answers of the other files (they may name what it defined)
  let kept : State := { (pairState (chalBusy := false)) with
    auditCache := #[{ e chal with path := "/w/Challenge.lean" },
                    { e chal (ready := false) with path := "/w/Other.lean" }] }
  let saved := kept.markSaved { path := "/w/Lib.lean" }
  check "Comparator: a save drops the kept answers of other files, not one still awaited"
    (saved.auditCache.map (·.path.toString) == #["/w/Other.lean"]) s!"{saved.auditCache.size}"
  -- the flow: Challenge opened first and still elaborating, audited at once
  let s0 := pairState (chalBusy := true)
  let (s1, _) := Command.comparatorAudit.run s0
  let (s2, _) := s1.update (.tick 10)
  check "the audit waits while the Challenge elaborates"
    (s2.navReq?.isNone && s2.message == "Comparator: waiting for Challenge.lean to elaborate…" &&
      s2.comparator?.isSome) s2.message
  -- elaboration done: it asks; an answer without a finished elaboration is asked again
  let s3 := s2.modifyDoc fun d => { d with progressLine := none }
  let (s4, _) := s3.update (.tick 20)
  check "comparator: the audit is asked once when the engine is idle"
      ((s4.navReq?.map (·.kind)) == some .audit) ""
  -- only Lake's answer about the file is missing: that wait does not end the audit
  let late := Comparator.waitCapMs + 1000
  let (w1, _) := { s4 with engineRun := .awaitingLake }.update (.tick late)
  let (w2, _) := { w1 with engineRun := .ready }.update (.tick (late + 1000))
  let (w3, _) := w2.update (.tick (late + Comparator.waitCapMs + 2000))
  -- (another request can take the slot meanwhile; the audit then asks again with its own number)
  let asked (s : State) := s.navReq?.map fun q => (q.kind, q.audit)
  check "the audit waits for Lake's answer longer than for an engine"
    (w1.message == "Comparator: waiting for Lake's answer about Challenge.lean…" &&
      (asked w2).any (·.1 == .audit) && asked w2 == asked s4 && w2.auditCache.isEmpty &&
      w3.auditCache.any (!·.ready))
    s!"{w1.message} {w2.auditCache.size} {w3.auditCache.size}"
  let (s5, _) := (answer s4 #[] (ready := false)).update (.tick 30)
  let (s6, _) := s5.update (.tick 40)
  check "an unready answer is asked again"
    ((s6.navReq?.map (·.kind)) == some .audit && s6.navReqId != s4.navReqId &&
      s6.auditCache.isEmpty) s6.message
  -- still nothing after the 60 s cap: the verdict says so, no ✓ and no diff tab
  let (s7, _) := (answer s6 #[] (ready := false)).update (.tick (40 + Comparator.waitCapMs + 1))
  let (s8, _) := s7.update (.tick (Comparator.waitCapMs + 100))
  let s9 := answer s8 chal
  let (s10, _) := s9.update (.tick (Comparator.waitCapMs + 200))
  let (s11, _) := s10.update (.tick (Comparator.waitCapMs + 300))
  check "never a ✓ for an engine that answered nothing"
    (s11.comparator?.isNone &&
     s11.message ==
       "✗ Audit incomplete: engine answered nothing for Challenge.lean (still elaborating?)" &&
     !s11.cur.kind.isDiff && s11.panel.tab == .audit && s11.panel.auditRows.size == 1) s11.message
  -- an elaborated but empty Challenge
  let run (s : State) (ca sa : Array UIAuditDecl) (sdiags : Array Diag := #[]) : State := Id.run do
    let (s, _) := Command.comparatorAudit.run s
    let (s, _) := s.update (.tick 1)
    let (s, _) := (answer s ca).update (.tick 2)
    let (s, _) := s.update (.tick 3)
    let (s, _) := (answer s sa (diags? := some sdiags)).update (.tick 4)
    let (s, _) := s.update (.tick 5)
    return s
  let se := run (pairState) #[] chal
  check "empty Challenge → Audit incomplete"
    (se.message == "✗ Audit incomplete: Challenge.lean has no declarations" && !se.cur.kind.isDiff)
      se.message
  let sr := run (pairState) chal chal #[errDiag, errDiag]
  check "Solution with errors → Audit incomplete"
    (sr.message == "✗ Audit incomplete: Solution.lean has errors: 2" && !sr.cur.kind.isDiff)
      sr.message
  let sk := run (pairState) chal chal
  check "complete answers still give the ✓ and the diff"
    (sk.message.startsWith "✓ Printed statements match: 2 declarations" && sk.cur.kind.isDiff)
    sk.message
  -- the rows rest on the two texts and on the files that the two imports read
  let after (f : EditorDoc → EditorDoc) (s : State) : State :=
    let docs := s.docs.map fun d =>
      if !d.kind.isDiff && d.doc.path.toString == "/p/Solution.lean" then f d else d
    ({ s with docs }.update (.tick 6)).1
  let stamped (n : UInt64) : EditorDoc → EditorDoc := ({ · with importStamp? := some n })
  let audited := run (after (stamped 7) pairState) chal chal
  let same := after (stamped 7) audited
  let other := after (stamped 8) audited
  check "Comparator: the result goes away when an import of the pair reads other files"
    (!same.panel.auditRows.isEmpty && other.panel.auditRows.isEmpty &&
      other.message == "Comparator: the imports of Solution.lean changed after the audit; \
        run it again") other.message
  let edited (s : State) : State := after (fun d => { d with editGen := d.editGen + 1 }) s
  let beside := audited.markSaved { path := "/p/Lib.lean" }
  check "Comparator: the result goes away with an edit, also after another file was saved"
    ((edited audited).panel.auditRows.isEmpty && !beside.panel.auditRows.isEmpty &&
      (edited beside).panel.auditRows.isEmpty) s!"{beside.panel.auditRows.size}"
  check "Comparator: which reasons of an engine item end a result"
    ([EngineBridge.rebuiltWhy "A", EngineBridge.builtWhy, EngineBridge.settingsWhy].all
        (EngineRun.unconfirmed · |>.outdated) &&
      !(EngineRun.unconfirmed EngineBridge.noAnswerWhy).outdated && !EngineRun.seen.outdated) ""
  -- a `✓` is there only while an engine watches the imports of each file, and they are the ones of
  -- the audit: every state of the engine item, for each of the two files (the pair is hidden behind
  -- the diff)
  let ticks (s : State) : Bool :=
    s.message.contains "✓" || s.panel.auditRows.any (·.text.contains "✓")
  let whole (s : State) : Bool := s.message.startsWith "✓ Printed statements match" &&
    s.panel.auditRows.size == 3 && s.panel.auditRows.all fun r => r.text.contains "✓" && r.held
  let words (why : String) (s : State) : Bool := !ticks s && s.panel.auditRows.size == 3 &&
    s.panel.auditRows.all (!·.held) && s.message ==
      s!"· Matched when the audit ran, not confirmed now ({why}): 2 declarations, 0 sorry, \
        axioms of double_eq: propext"
  let gone (s : State) : Bool := !ticks s && s.panel.auditRows.isEmpty
  for name in ["Challenge.lean", "Solution.lean"] do
    -- (the state is reached by an update of the engine alone: no frame shows the pass before)
    let now (run : Option EngineRun) : State :=
      let other := some EngineRun.ready
      let s := if name == "Challenge.lean" then saying audited run other
        else saying audited other run
      audited.applyEngineUpdate { board := some s.board }
    let step (s : State) : State := (s.update (.tick 6)).1
    let noStamp : State := { audited with docs := audited.docs.map fun d =>
      if d.doc.path.toString == s!"/p/{name}" then { d with importStamp? := none } else d }
    let rows : Array Board.Row := audited.docs.filterMap fun d =>
      let path := d.doc.path.toString
      let gen := if path == s!"/p/{name}" then d.editGen + 1 else d.editGen
      if d.kind.isDiff then none
      else some { path, uid := d.uid, verdict := { engine := some (.ready, gen) } }
    let otherText : State := { audited with board := Board.ofRows rows }
    let unwatched : State := { audited with auditOf := audited.auditOf.map fun e =>
      if e.path.toString == s!"/p/{name}" then { e with importStamp? := none } else e }
    let expected : Array (String × (State → Bool) × State) := #[
      ("ready", whole, now (some .ready)),
      ("seen", whole, now (some .seen)),
      ("busy", words s!"{name} is being checked", now (some .busy)),
      ("awaitingLake", words s!"{name} is being checked", now (some .awaitingLake)),
      ("unread", words s!"{name} is being checked", now (some .unread)),
      ("restricted", words s!"{name} is in restricted mode", now (some .restricted)),
      ("stopped", words s!"the engine of {name} stopped", now (some .stopped)),
      ("no engine", words s!"no engine is kept for {name}", now (some .none)),
      ("no row", words s!"no engine is kept for {name}", now none),
      ("no answer", words s!"{name}: {EngineBridge.noAnswerWhy}",
        now (some (.unconfirmed EngineBridge.noAnswerWhy))),
      ("another run", words s!"{name}: {EngineBridge.newRunWhy}",
        now (some (.unconfirmed EngineBridge.newRunWhy))),
      ("the external engine", words s!"no engine watches the imports of {name}", step noStamp),
      ("ready, of another text", words s!"{name} is being checked", step otherText),
      ("the external engine in the audit", words s!"no engine watched the imports of {name}",
        step unwatched),
      ("an import built again", gone, now (some (.unconfirmed (EngineBridge.rebuiltWhy "A")))),
      ("a build", gone, now (some (.unconfirmed EngineBridge.builtWhy))),
      ("the settings", gone, now (some (.unconfirmed EngineBridge.settingsWhy))),
      ("not built", gone, now (some (.noProject "imports not built: A"))),
      ("not watched", gone, now (some (.uncovered "no list"))),
      ("the tab closed", gone,
        step { audited with docs := audited.docs.filter (·.doc.path.toString != s!"/p/{name}")
                            active := 0 })]
    for (what, ok, s) in expected do
      check s!"Comparator: the result while an engine says of {name}: {what}"
        (whole audited && ok s && ok (step s))
        s!"{s.message} {(step s).panel.auditRows.map (·.text)}"
    -- the pass is there again when the engine confirms the same imports
    let back := (now (some .busy)).applyEngineUpdate { board := some audited.board }
    check s!"Comparator: the pass is back when {name} is checked over the same imports" (whole back)
      back.message
  -- a file whose tab was left before its re-check ended: the audit does not rest on that check
  let some first := audited.docs.find? (·.doc.path.toString == "/p/Challenge.lean") | return
  let recheckOwed (finished : Option Nat) : IO (DocVerdict × Option String × Option String) := do
    let engine : Ideil.Engine.Engine := {
      openDoc := fun _ _ => pure (), update := fun _ _ => pure (), diagnostics := pure #[],
      status := pure { busy := false, label := "embedded", progressLine := none,
                       lastError := none, finished },
      goalsAt := fun _ => pure none, waitIdle := fun _ => pure true, restart := pure (),
      shutdown := pure () }
    let verdict : DocVerdict :=
      { engine := some (.ready, first.editGen), check := some (.pending, first.editGen) }
    let run := (← engine.status).run
    EngineBridge.liveVerdict engine
      { uid := first.uid, verdict, run, version := some 0, lines := first.buf.lines } true
      first.buf.lines
  let shown (v : DocVerdict) : State := audited.applyEngineUpdate {
    board := some <| Board.ofRows <| audited.docs.filterMap fun d =>
      if d.kind.isDiff then none
      else some { path := d.doc.path.toString, uid := d.uid,
                  verdict := if d.uid == first.uid then v.notFollowed
                    else { engine := some (.ready, d.editGen) } } }
  let (owed, _, back?) ← recheckOwed (some 0)
  let (other, _, otherBack?) ← recheckOwed (some 1)
  check "Comparator: the pass stands while only the re-check of the other file did not end"
    (whole (shown owed) && back?.isNone &&
      owed.engine == some (.unconfirmed EngineBridge.pendingWhy, first.editGen) &&
      words s!"Challenge.lean: {EngineBridge.notStatedWhy}" (shown other) &&
      otherBack? == some EngineBridge.notStatedWhy)
    s!"{(shown owed).message} {repr owed} {(shown other).message} {repr other}"
  -- an audit that ends when the engine of its first file is gone has no `✓`
  let late := run (saying pairState none (some .ready)) chal chal
  check "Comparator: a pass without an engine for the Challenge says so at once"
    (words "no engine is kept for Challenge.lean" late) late.message
  -- Lake is asked one time for each audit: a request that is made again has its number
  let (again, _) := Command.comparatorAudit.run { sk with active := 0 }
  let (again, _) := again.update (.tick 7)
  let number (s : State) : Nat := ((s.navReq?.map (·.audit)).getD 0)
  check "Comparator: a request that is made again belongs to the same audit"
    (number s4 != 0 && number s4 == number s6 && number again != 0 && number again != number sk)
    s!"{number s4} {number s6} {number sk} {number again}"
  -- Lean reads the file as another text than the tab shows: no answer is about the file
  let differs := { pairState with docs := pairState.docs.map fun d =>
    { d with doc := { d.doc with leanDiffers := d.doc.path.toString == "/p/Solution.lean" } } }
  let (differs, _) := (Command.comparatorAudit.run differs).1.update (.tick 1)
  check "Comparator: a file that Lean reads differently gives no verdict"
    (differs.comparator?.isNone && differs.message.startsWith
      "✗ Audit incomplete: Solution.lean: the file has a carriage return") differs.message
  -- the Challenge is missing (scan) / opened but not on disk
  let sol := docAt "/w/C/Solution.lean" "theorem t : True := trivial\n"
  let sp0 := { (State.ofDoc sol 120 40) with engineLabel := "supervised idle" }
  let sp := { sp0 with tree := FileTree.ofRoot "/w" "/w", scan := some #["C/Solution.lean"] }
  let (sp1, cp1) := Command.comparatorAudit.run sp
  -- `checkDisk` first
  check "no Challenge.lean in the scan → no-pair message"
    (sp1.message == "Comparator: no Challenge.lean next to Solution.lean" && sp1.comparator?.isNone
      && (cp1.filter (· != .checkDisk true)).isEmpty) sp1.message
  let sq := { (State.ofDoc sol 120 40) with engineLabel := "supervised idle" }
  let (sq1, _) := Command.comparatorAudit.run sq
  -- the active Solution is asked first; then the Challenge is opened
  let (sq1, _) := sq1.update (.tick 1)
  let (sq1, _) := (answer sq1 chal).update (.tick 2)
  let (sq2, cq2) := sq1.update (.tick 3)
  let opened := cq2.any fun c =>
    match c with | .openFile p .. => p.toString == "/w/C/Challenge.lean" | _ => false
  -- the shell opens the missing file as an empty, never-saved tab
  let sq3 := sq2.openDoc (docAt "/w/C/Challenge.lean" "" (existed := false))
  let (sq4, _) := sq3.update (.tick 2)
  check "a pair file that is not on disk → no-pair message, its tab closed"
    (opened && sq4.message == "Comparator: no Challenge.lean next to Solution.lean" &&
      sq4.comparator?.isNone &&
     sq4.docs.size == 1 && !sq4.cur.kind.isDiff) s!"{sq4.message} {sq4.docs.size}"

/-- The checks of the Lake manifest's package directories. -/
def setupTests (check : Check) : IO Unit := do
  let m := "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [" ++
    "{\"type\": \"git\", \"name\": \"mathlib\", \"subDir\": null}," ++
    "{\"type\": \"git\", \"name\": \"sub\", \"subDir\": \"lib\"}," ++
    "{\"type\": \"path\", \"name\": \"loc\", \"dir\": \"../loc\"}]}"
  let ds := Ideil.Project.manifestPackageDirs "/r" m
  check "comparator: manifest package directories are listed"
    (ds.map (·.toString) == #["/r/.lake/packages/mathlib", "/r/.lake/packages/sub/lib",
      "/r/../loc"]) s!"{ds}"
  check "bad manifest → none" (Ideil.Project.manifestPackageDirs "/r" "nope").isEmpty ""
  check "appendNew keeps order, drops duplicates"
    ((Ideil.Project.appendNew #["/a", "/b"] #["/b", "/c"]).map (·.toString) == #["/a", "/b", "/c"])
      ""

private def queryOf (s : State) : String :=
  match s.overlay with
  | some (.quickPick q) => q.query
  | _ => "<closed>"

private def keys (s : State) (ks : List Key) : State :=
  ks.foldl (fun s k => (s.updateKey k).1) s

/-- The checks of paste in the Find in Files box and the palette (the text as typed). -/
def inputTests (check : Check) : IO Unit := do
  let g0 : State :=
    { (State.ofDoc { buf := Buffer.ofString "def a := 1" } 140 40) with isGui := true }
  let (f0, _) := Command.findInFiles.run g0
  -- Cmd-V (the GUI sends Ctrl-V with `cmd`) asks for the clipboard; the paste lands in the box
  let (_, cv) := update f0 (.key (.ctrl 'v') { ctrl := true, cmd := true })
  let (f1, _) := update f0 (.key (.paste "ℝ") {})
  check "Cmd-V in Find in Files asks for the clipboard" (cv.contains .requestPaste)
    s!"{repr cv}"
  check "the paste goes into the box" (queryOf f1 == "ℝ") (queryOf f1)
  -- Edit ▸ Paste from the menu bar keeps the box open and pastes into it
  let (fm, cm) := update f0 (.app (.command .paste))
  check "menu Paste with the box open" (cm.contains .requestPaste && queryOf fm == "")
    s!"{repr cm} {queryOf fm}"
  -- the palette too
  let (p0, _) := Command.palette.run g0
  let (_, cp) := update p0 (.key (.ctrl 'v') { ctrl := true, cmd := true })
  check "Cmd-V in the palette" (cp.contains .requestPaste) s!"{repr cp}"
  -- the box takes the text as typed: Unicode abbreviations expand in the editor only (VS Code's
  -- inputs; `LeanTests/SearchScale.lean` has the full table), a pasted `ℝ` is searched for
  let qs (ks : List Key) := queryOf (keys f0 ks)
  check "\\R Space stays as typed" (qs [.char '\\', .char 'R', .char ' '] == "\\R ")
    (qs [.char '\\', .char 'R', .char ' '])
  let (fx, cx) := (keys f1 []).updateKey .enter
  check "a pasted ℝ, Enter searches for ℝ"
    (fx.overlay.isNone && fx.panel.search.query == "ℝ") s!"{fx.panel.search.query} {repr cx}"
  -- the GUI loop: the stub clipboard reaches the box through `requestPaste`
  let rec_ ← Stub.new 140 40
  let b := Stub.backend rec_
  let some sh ← step b {} { st := f0 } | check "stub step" false ""; return
  rec_.clipRef.set (some "∑ x")
  rec_.keys.set #[.ctrl 'v']
  let some sh ← step b {} sh | check "stub paste step" false ""; return
  check "GUI loop: Ctrl-V pastes the clipboard into Find in Files" (queryOf sh.st == "∑ x")
    (queryOf sh.st)

/-- The checks of the status bar's fix part, the commit summary, the git status jobs, change
navigation, diff breadcrumbs and truncation rows. -/
def p3Tests (check : Check) : IO Unit := do
  -- at the default 140-column GUI window with the chrome status items the `1 fix`
  -- part stays (Spaces / UTF-8 / LF / `{} lean4` go first)
  let ca : UICodeAction :=
    { title := "Try this: exact Nat.add_comm a b", kind? := some "quickfix", isPreferred := true,
                             unavailable? := none, edits := #[] }
  let d0 := docAt "/r/RokickiConstant/QaActions.lean"
    "import Mathlib\n\ntheorem t (a b : ℕ) : a + b = b + a := by\n  exact?\n"
  let d0 := { d0 with buf := d0.buf.setCursor ⟨3, 2⟩, codeActions := some (3, 0, #[ca]) }
  let g : State := { (State.ofDoc d0 140 40) with isGui := true }
  let g :=
    { g with engineLabel := "supervised idle (pid 60204) rss=5482M" }
  let g := { g with checkLabel := "check: -" }
  let g :=
    { g with prefs := { g.prefs with chrome := { g.prefs.chrome with statusItems := true } } }
  let st := statusText g
  check "`1 fix (Cmd-.)` kept in a 140-column chrome status bar"
    ((st.splitOn "1 fix (Cmd-.)").length > 1 && st.length ≤ 140) st
  -- the commit summary
  check "git: the commit summary is shortened to hash and subject"
      (State.commitSummary "[main c170035] qa9 commit from IDEiL" ==
    "c170035 qa9 commit from IDEiL" &&
    State.commitSummary "[main (root-commit) 1a2b3c4] first" == "1a2b3c4 first" &&
      State.commitSummary "nothing" == "nothing") ""
  let gs : State :=
    { (State.ofDoc (docAt "/r/a.lean" "x") 100 30) with tree := FileTree.ofRoot "/r" "/r" }
  let gs := { gs with git := { enabled := true, want := false } }
  let (gc, _) := update gs
    (.app (.gitDone "commit" 0 "[main c170035] qa9 commit from IDEiL\n 1 file changed\n"))
  check "git: the commit message reads Committed, hash and subject"
    (gc.message == "Committed: c170035 qa9 commit from IDEiL") gc.message
  -- a terminal command finishing (pty busy → idle) and a tab switch ask for a status
  let statusJobs (cs : Array Cmd) := cs.filter fun | .io (.gitStatus ..) => true | _ => false
  let (_, cb) := update gs (.app (.ptyBusy 0 false))
  let (_, cb2) := update gs (.app (.ptyBusy 0 true))
  check "pty idle asks for a git status"
    ((statusJobs cb).size == 1 && (statusJobs cb2).isEmpty) s!"{repr cb}"
  let gt := { gs with docs := gs.docs.push (docAt "/r/b.lean" "y") }
  let (_, ct) := gt.switchTab 1 |> fun (s, c) => let (s', c') := s.gitKick (.tick 0)
                                                  c; (s', c ++ c')
  check "a tab switch asks for a git status" ((statusJobs ct).size == 1) s!"{repr ct}"
  -- F8 / Shift-F8 in a diff tab; `N changes` in the status
  let left := (List.range 30).toArray.map (s!"l{·}")
  let right := (left.set! 5 "changed5").set! 20 "changed20"
  let dd := DiffData.make "HEAD" "a.lean" left right
  let (sd, _) := gs.openDiffDoc dd (State.diffDocPath "/r/a.lean" "HEAD") "a.lean ⇄ HEAD"
  check "diff: the change starts are counted" (dd.changeStarts.size == 2) s!"{dd.changeStarts}"
  let (s1, _) := sd.updateKey (.fn 8)
  let (s2, _) := s1.updateKey (.fn 8)
  let (s3, _) := s2.updateKey (.fn 8)
  let (s4, _) := s3.keyEvent (.fn 8) { shift := true }
  let r0 := dd.changeStarts[0]!
  let r1 := dd.changeStarts[1]!
  check "F8 goes to the next change, wraps; Shift-F8 back"
    (s1.buf.cur.line == r0 && s1.message == "Change 1/2" && s2.buf.cur.line == r1 && s2.message ==
      "Change 2/2" &&
     s3.buf.cur.line == r0 && s4.buf.cur.line == r1)
       s!"{s1.buf.cur.line} {s2.buf.cur.line} {s3.buf.cur.line} {s4.buf.cur.line} {s1.message}"
  check "`2 changes` in the status" (((statusText sd).splitOn "2 changes").length > 1)
    (statusText sd)
  -- a diff tab's breadcrumbs are its title
  let crumbs := (Chrome.breadcrumbParts sd).map (·.1)
  check "diff: the diff tab breadcrumb names the file and HEAD"
      (crumbs == #["a.lean ⇄ HEAD"]) s!"{crumbs}"
  let (sc, _) := gs.compareDiff "/r/a.lean" #["z"] "Bee.lean" "/private/tmp/work/gr/Bee.lean"
  check "compare: the compare tab breadcrumb names both files"
      ((Chrome.breadcrumbParts sc).map (·.1) ==
    #["a.lean ⇄ Bee.lean"])
    s!"{(Chrome.breadcrumbParts sc).map (·.1)}"
  -- a capped search ends with a truncation row
  let hits := (List.range 3).toArray.map fun i =>
    ({ path := "/r/a.lean", pos := ⟨i, 0⟩, len := 1, text := "e" } : SearchHit)
  let sst : SearchState := { query := "e", hits, truncated := true, root := "/r" }
  let ss := { gs with panel := { gs.panel with tab := .search, search := sst } }
  let ss := { ss with build := { ss.build with visible := true } }
  let scr := render ss 100 30
  let rows := (List.range 30).map scr.rowText
  check "truncation row and label"
    (rows.any (fun t => (t.splitOn "… Results cut at 20,000").length > 1) &&
    rows.any fun t => (t.splitOn "Search (3+)").length > 1) s!"{rows}"
  check "the row is reachable" (ss.panelListSize == 4) ""

/-- The regression checks of the module. -/
def run (check : Check) : IO Unit := do
  auditTests check
  setupTests check
  inputTests check
  p3Tests check

end ComparatorSearchRegressions
