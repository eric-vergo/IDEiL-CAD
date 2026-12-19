/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Keys
import IdeilGui.Loop
import IdeilGui.Render
import Ideil.UI.EngineBridge
import Ideil.Project.Search
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Events
import LeanTests.Support.Said

/-!
# Regression checks: declaration marks, disk reload, New File, audit rows

Regression checks for declaration marks, the reload rule for files changed on disk, New File and
Save As, file-local rename, the audit's axiom rows, the Search tab after an undo and the quit's
child processes, run from `LeanTests/Gui.lean`'s `main` on pure state and the stub backend.
-/

namespace EditorFileRegressions

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check frame withTempDir)

private def docAt (path text : String) : EditorDoc :=
  { buf := Buffer.ofString text, doc := { path := path } }
private def rows (scr : Screen) : List String := (List.range scr.rows).map scr.rowText

/-- The regression checks of the module. -/
def run (check : Check) : IO Unit := do
  -- documented / attributed / private declarations get their mark on the keyword line
  -- (the ranges and selections are those of `tests/engine/fixtures/docdecl.status.expected`)
  let src :=
    "/-- A documented theorem. -/\ntheorem a1 : 1 = 1 := rfl\n\ntheorem a2 : 2 = 2 := rfl\n\n/-- \
    Documented, attributed and private:\nthe keyword is on line 9. -/\n@[simp]\nprivate theorem a3 \
    : 3 = 3 := by\n  rfl\n\n/-- doc -/ protected def B.b4 : Nat := 4"
  let b := Buffer.ofString src
  let lines := (List.range b.lineCount).toArray.map b.getLine
  let dd (n : String) (s e sl : Nat) (sc : Nat) (st : UIDeclState) : UIDeclStatus :=
    { name := n, kind := "theorem", start := ⟨s, 0⟩, stop := ⟨e, 5⟩, sel := ⟨sl, sc⟩, status := st,
      constants := #[n] }
  let decls := #[dd "a1" 0 1 1 8 .accomplished, dd "a2" 3 3 3 8 .accomplished,
    dd "a3" 5 9 8 16 .accomplished, dd "B.b4" 11 11 11 25 .ok]
  let ds : UIDeclStatuses :=
    { decls, text := lines, version := 1, coveredThroughLine := 12, complete := true }
  let marks := (List.range b.lineCount).map fun l => (Chrome.declAt ds b l).map (·.name)
  check "decl marks on the keyword lines of documented/attributed/private decls"
    (marks == [none, some "a1", none, some "a2", none, none, none, none, some "a3", none, none,
      some "B.b4"])
    s!"{marks}"
  -- an edit inside the documented multi-line declaration still clears its mark
  let b2 := Buffer.ofString (src.replace "  rfl" "  rfl -- x")
  check "edit inside a documented decl clears its mark"
    ((Chrome.declAt ds b2 8).isNone && (Chrome.declAt ds b2 1).isSome) ""
  let st : State := LeanTests.Support.acknowledged (State.ofDoc { buf := b } 100 30)
  -- (the engine stated this text finished, and the statuses are of that run and text: the tick
  -- needs them)
  let st := { st with docs := st.docs.modify 0 fun d =>
    { d with declStatus := some { ds with gen? := some d.editGen, run? := some 0 },
             declFresh := some d.buf.lines.size } }
  let st := LeanTests.Support.saidAt st 0 fun d v =>
    { v with engine := some (.ready, d.editGen), run := some 0 }
  -- (without the re-check's acceptance a proof is a dash; with it, the tick)
  let stAcc := LeanTests.Support.saidAt st 0 fun d v =>
    { v with check := some (.accepted, d.editGen) }
  check "a file verdict without the checked declaration table gives no gutter tick"
    ((Chrome.declMark stAcc 1).map (·.1) != some "✓✓") ""
  let judged (complete : Bool) := stAcc.modifyDoc fun d =>
    { d with declStatus := d.declStatus.map fun xs =>
        { xs.mergeKernel { accepted := true } with complete } }
  check "a partial declaration table cannot supply a gutter tick"
    ((Chrome.declMark (judged false) 1).map (·.1) != some "✓✓") ""
  let stAcc := judged true
  check "declMark ✓✓ on a1"
    ((Chrome.declMark stAcc 1).map (·.1) == some "✓✓" &&
      (Chrome.declMark st 1).map (·.1) == some "–")
    s!"{repr ((Chrome.declMark stAcc 1).map (·.1))} {repr ((Chrome.declMark st 1).map (·.1))}"
  -- input prompts in the command bar show their title (both shells)
  for gui in [false, true] do
    let r0 :=
      { State.ofDoc (docAt "/w/a.lean" "theorem t : True := trivial") 120 40 with isGui := gui }
    let r0 := (r0.withBar (some "on")).withChrome (some "on")
    let (r1, _) := Command.run .replaceInFiles r0
    let txt := String.intercalate "\n" (rows (frame r1))
    check s!"Replace in Files title drawn under the command bar (gui {gui})"
      ((txt.splitOn "Replace in Files: find").length == 2 && !(barAnchor (layout r1)).isNone) txt
    let long :=
      "Replace \"double\" → \"twice\": 8 matches in 2 files? (Enter confirms, Esc cancels)"
    let r2 := r0.openQuickPick (.input long fun _ => none)
    let txt2 := String.intercalate "\n" (rows (frame r2))
    check s!"replace confirmation shows its match count (gui {gui})"
      ((txt2.splitOn "8 matches in 2 files?").length == 2 && (txt2.splitOn "Esc cancels)").length ==
        2) txt2
  -- a declined check naming a `sorry` theorem is not a kernel failure (`?`, not `✗`)
  let vd (o : Ideil.Kernel.Verify.Outcome) : Ideil.Kernel.Verify.Verdict :=
    { outcome := o, failingDecl? := some `todo }
  let fd := EngineBridge.kernelFacts (some (1, vd .declined)) 1
  let fr := EngineBridge.kernelFacts (some (1, vd .rejected)) 1
  let todo : UIDeclStatus :=
    { name := "todo", kind := "theorem", start := ⟨9, 0⟩, stop := ⟨9, 30⟩, sel := ⟨9, 8⟩,
      status := .sorry, constants := #["todo"] }
  let gl (f : KernelFacts) :=
    (Chrome.declGlyph { todo with kernel := kernelStateOf f todo.constants }).map (·.1)
  check "declined check: sorry theorem keeps `?`" (gl fd == some "?") s!"{gl fd}"
  check "rejected check: the named theorem is `✗`" (gl fr == some "✗") s!"{gl fr}"
  -- the reload rule (pure part)
  let clean : EditorDoc :=
    { buf := Buffer.ofString "a\nb\nc",
      doc := { path := "/w/x.lean", existed := true, mtime := some (10, 5) } }
  let dirty := { clean with doc := { clean.doc with dirty := true } }
  -- what a look at the path finds: the file at a modification time
  let at_ (sec ns : Nat) : Found := .file { dev := 1, ino := 7, size := 5, mtime := (sec, ns) }
  check "disk: same mtime keeps" (RunDisk.decide clean (at_ 10 5) == .keep) ""
  check "disk: clean tab, new mtime reloads" (RunDisk.decide clean (at_ 11 0) ==
    .reload) ""
  check "disk: modified tab gets the notice, once"
    (RunDisk.decide dirty (at_ 11 0) == .notice &&
     RunDisk.decide { dirty with diskNoticed := some (11, 0) } (at_ 11 0) == .keep) ""
  check "disk: Revert File reloads a modified tab"
    (RunDisk.decide dirty (at_ 10 5) (force := true) == .reload) ""
  check "disk: a file that is gone is said once, for a clean and for a modified tab; the tab then \
      has unsaved changes and records no file"
    (RunDisk.decide clean .absent == .gone && RunDisk.decide dirty .absent == .gone &&
     (RunDisk.goneDoc clean).doc.dirty && (RunDisk.goneDoc clean).doc.mtime == none &&
     (RunDisk.goneDoc clean).doc.recorded == .absent &&
     RunDisk.decide (RunDisk.goneDoc clean) .absent == .keep &&
     RunDisk.decide (RunDisk.goneDoc clean) (at_ 12 0) == .notice &&
     RunDisk.goneText clean == "x.lean: file deleted on disk (Save writes it again)") ""
  -- the same identity: a file replaced by another of the same time but another inode or size
  let full : EditorDoc :=
    { clean with doc := clean.doc.withFile { dev := 1, ino := 7, size := 5, mtime := (10, 5) } }
  check "disk: a file replaced by another with the same time is a change (inode, size)"
    (RunDisk.decide full (at_ 10 5) == .keep &&
     RunDisk.decide full (.file { dev := 1, ino := 8, size := 5, mtime := (10, 5) }) == .reload &&
     RunDisk.decide full (.file { dev := 1, ino := 7, size := 6, mtime := (10, 5) }) == .reload)
    ""
  check "disk: a theme-editor tab and an untitled tab keep"
    (RunDisk.decide { clean with kind := .themeEditor } .absent == .keep &&
     RunDisk.decide { clean with kind := .themeEditor } (at_ 11 0) == .keep &&
     RunDisk.decide { clean with untitled := true } (at_ 11 0) == .keep) ""
  -- a tab opened on a path where no file was: a file that appears there is a change on disk
  let none_ : EditorDoc := { clean with doc := { path := "/w/x.lean" } }
  check "disk: a file appearing at a tab's missing path reloads a clean tab, tells a modified one"
    (RunDisk.decide none_ .absent == .keep && RunDisk.decide none_ (at_ 11 0) == .reload &&
     RunDisk.decide { none_ with doc := { none_.doc with dirty := true } } (at_ 11 0) ==
       .notice) ""
  -- a folder in the file's place: a change, which the read then reports (`failedDoc`)
  check "disk: something that is not a file in its place is a change"
    (RunDisk.decide clean (.other { dev := 1, ino := 9, size := 64, mtime := (12, 0) }) ==
      .reload) ""
  let fd := RunDisk.failedDoc clean (at_ 13 0) "not valid UTF-8 text"
  check "disk: a failed reload keeps the text, counts as modified, says it once, keeps the record"
    (fd.buf.lines == clean.buf.lines && fd.doc.dirty && fd.savedLines.isNone &&
     fd.reloadFailed == some "not valid UTF-8 text" && fd.doc.mtime == some (10, 5) &&
     RunDisk.decide fd (at_ 13 0) == .keep && RunDisk.decide fd (at_ 14 0) == .notice &&
     RunDisk.failedText clean "not valid UTF-8 text" == "x.lean: the file on disk can no \
       longer be read (not valid UTF-8 text); the tab keeps its text") ""
  let moved := { clean with buf := clean.buf.setCursor ⟨2, 1⟩, scrollLine := 2 }
  let r := RunDisk.reloadDoc moved { path := "/w/x.lean", existed := true, mtime := some (11, 0) }
    (Buffer.ofString "new\nlonger line")
  check "disk: reload keeps the cursor where the new text allows, drops dirty"
    (r.buf.lines == #["new", "longer line"] && r.buf.cur == ⟨1, 1⟩ && !r.doc.dirty &&
      r.scrollLine == 1 &&
     r.doc.mtime == some (11, 0)) s!"{repr r.buf.cur} {r.scrollLine}"
  let (_, rc) := Command.run .comparatorAudit (State.ofDoc clean 100 30)
  let (_, fc) := Command.run .refreshTree (State.ofDoc clean 100 30)
  check "disk: audit and F5 re-read the tabs first"
    (rc[0]? == some (.checkDisk true) && fc[0]? == some (.checkDisk true)) s!"{repr rc} {repr fc}"
  -- File > New File: an untitled tab, Save asks for the path
  let nf0 :=
    { State.ofDoc (docAt "/w/a.lean" "def a := 1") 100 30 with tree := FileTree.ofRoot "/w" "/w" }
  let (nf1, nc1) := Command.run .newFile nf0
  check "New File: untitled-1.lean, modified, active"
    (nf1.docs.size == 2 && nf1.active == 1 && nf1.cur.untitled && nf1.cur.doc.dirty &&
     nf1.cur.doc.path.toString == "untitled-1.lean" && nc1.contains .docSwitched)
       s!"{nf1.cur.doc.path}"
  let (nf2, _) := Command.run .newFile nf1
  check "New File twice: untitled-2.lean" (nf2.cur.doc.path.toString == "untitled-2.lean")
    s!"{nf2.cur.doc.path}"
  let (ns1, sc1) := Command.run .save nf1
  let askTitle := match ns1.overlay with | some (.quickPick q) => q.title | _ => ""
  check "Save of an untitled tab asks for a path"
    (sc1.isEmpty && askTitle.startsWith "Save untitled-1.lean as") askTitle
  let (ns2, sc2) := Command.run .save { nf1 with pickAccepted? := some "sub/new" }
  let named := RunDisk.adoptPath ns2 "/w/sub/new.lean"
  check "Save As asks the shell to save where nothing is expected; the tab keeps its name until \
      the write succeeds, then takes the new one"
    (ns2.cur.untitled && sc2 == #[.saveAs "/w/sub/new.lean" .absent] &&
      named.cur.doc.path.toString == "/w/sub/new.lean" && !named.cur.untitled &&
      named.cur.doc.recorded == .absent)
    s!"{ns2.cur.doc.path} {repr sc2}"
  -- rename / references are file-local and say so; other files are counted textually
  check "mentionsWord: whole identifiers only"
    (Search.mentionsWord "exact chi4_natCast x" "chi4_natCast" && Search.mentionsWord
      "(Foo.chi4_natCast)" "chi4_natCast" &&
     !Search.mentionsWord "chi4_natCast₂ chi4_natCast'" "chi4_natCast" && !Search.mentionsWord
       "mychi4_natCast" "chi4_natCast")
    ""
  check "references: the mentions message is complete when the search ends"
    (State.mentionsText s!"3 references in this file (Enter jumps); {State.mentionsPending}"
      "chi4" 2 ==
      "3 references in this file (Enter jumps); 2 other files mention chi4: Find in Files") ""
  withTempDir fun mt => do
    Ideil.Rt.IO.writeFile (mt / "A.lean") "theorem chi4 : True := trivial\n"
    Ideil.Rt.IO.writeFile (mt / "B.lean") "example : True := chi4\n"
    Ideil.Rt.IO.writeFile (mt / "C.lean") "example : True := chi4'\n"
    let nm ← Ideil.Project.Search.filesMentioning mt "chi4" (mt / "A.lean")
    check "filesMentioning counts the other .lean files" (nm == 1) s!"{nm}"
  -- an axiom the Solution declares is listed once, where it is used, and not as a helper
  let ad (n k : String) (l : Nat) (ax : Array String := #[]) : UIAuditDecl :=
    { name := n, kind := k, line := l, typeText := "T", hasSorry := false, axioms := ax }
  let rep := Comparator.compare #[ad "rho_irrational" "theorem" 0]
    #[ad "qa_ax" "axiom" 0 #["qa_ax"], ad "rho_irrational" "theorem" 1 #["qa_ax"]]
  let axRow := (rep.rows.find? (·.text.startsWith "qa_ax")).map (·.text)
  check "audit: extra axiom once, the axiom row is not a helper"
    (rep.verdict == "✗ Solution differs: extra axioms: qa_ax (in rho_irrational)" &&
     (axRow.any fun t => (t.splitOn "axiom (not in Challenge)").length == 2 &&
       (t.splitOn "helper").length == 1))
    s!"{rep.verdict} / {axRow}"
  let rep2 := Comparator.compare #[ad "t" "theorem" 0]
    #[ad "qa_ax" "axiom" 0 #["qa_ax"], ad "t" "theorem" 1]
  check "audit: an unused declared axiom still fails the audit"
    (rep2.verdict == "✗ Solution differs: extra axioms: qa_ax (declared, unused)") rep2.verdict
  -- a diff tab drops the infoview (the preference is kept)
  let dv0 := { State.ofDoc (docAt "/w/a.lean" "def a := 1") 120 40 with }
  let dv0 := dv0.setShowGoals true
  let dd := DiffData.make "a.lean" "HEAD" #["def a := 1"] #["def a := 2"]
  let (dv, _) := dv0.openDiffDoc dd "/w/a.lean ⇄ HEAD" "a.lean ⇄ HEAD"
  check "diff tab: no infoview, preference kept"
    (dv.cur.kind.isDiff && (layout dv).infoview.isEmpty && !(layout dv0).infoview.isEmpty &&
      dv.prefs.infoview) ""
  -- the GUI status bar starts one cell in
  let g := { State.ofDoc (docAt "/w/a.lean" "def a := 1") 120 40 with isGui := true }
  check "GUI status bar: one cell of padding" ((statusText g).startsWith " IDEiL" &&
    (statusText { g with isGui := false }).startsWith "IDEiL") (statusText g)
  -- undo of an edit while the Search tab lists hits searches again
  let su0 :=
    { State.ofDoc (docAt "/w/a.lean" "def foo := 1") 100 30 with tree := FileTree.ofRoot "/w" "/w" }
  let (su1, _) := su0.startSearch "foo"
  let (su2, _) := Command.run .selectAll { su1 with focus := .editor }
  let (su3, _) := su2.update (.key (.char 'x') {})
  let su3 := su3.setSearch fun st => { st with running := none }
  let (su4, cu4) := Command.run .undo su3
  check "undo with the Search tab open searches again"
    (su4.search.running.isSome && cu4.any (fun | .io (.searchFiles ..) => true | _ => false))
      s!"{repr cu4}"
  -- the title bar follows the theme (light for Light+)
  let tg := { State.ofDoc (docAt "/w/a.lean" "def a := 1") 100 30 with isGui := true }
  let (tl, _) := Command.run .themeLight tg
  let (td, _) := Command.run .resetThemeDark tl
  check "theme lightness for the title bar"
    (themeIsLight tl.theme && !themeIsLight td.theme && !themeIsLight tg.theme) ""
  -- the quit finds the app's descendants (grandchildren too) and kills them
  let sh ← Ideil.Rt.IO.spawnUngated
    { cmd := "sh", args := #["-c", "sleep 30 & wait"], stdout := .null, stderr := .null }
  -- (the shell starts its child when it runs: a wait for that state, which fails as a check)
  LeanTests.Support.waitUntil (return (← Ideil.Rt.IO.descendants sh.pid.toNat).size == 1) 10000
  let ds ← Ideil.Rt.IO.descendants (← IO.Process.getPID).toNat
  let grand ← Ideil.Rt.IO.descendants sh.pid.toNat
  check "descendants: the child and its child are found"
    (ds.contains sh.pid.toNat && grand.size == 1 && grand.all ds.contains) s!"{ds} {grand}"
  Ideil.Rt.IO.killAll (grand ++ #[sh.pid.toNat])
  -- (a list that did not answer in time is `none`, which the check does not take as empty)
  LeanTests.Support.waitUntil
    (return (← Ideil.Rt.IO.descendants? sh.pid.toNat) == some #[]) 10000
  let after ← Ideil.Rt.IO.descendants? sh.pid.toNat
  discard <| sh.wait
  check "killAll: no child left" (after == some #[]) s!"{after}"
  -- the GUI key reference has the rounded outline, no `+--+` frame
  let gh := { g with mode := .help }
  let hr := (helpRect? gh).getD {}
  let hasBox := (decorations gh (layout gh)).any fun
    | .box x y w h .. => x == hr.x && y == hr.y && w == hr.w && h == hr.h | _ => false
  let hrows := rows (frame gh)
  check "GUI Key Reference: rounded box, no ASCII frame"
    (hasBox && !hrows.any (fun r => (r.splitOn "+---").length > 1)) ""
  let th := rows (frame { gh with isGui := false })
  check "TUI Key Reference keeps its frame"
    (th.any fun r => (r.splitOn "+---").length > 1) ""
  -- the test executables never touch the user's settings folder (main sets the flags)
  let rf ← Ideil.Project.Tree.recentFile
  let tf ← Ideil.Project.ThemeFile.path
  let (saved, _) ← Ideil.Project.ThemeFile.saveHome Ideil.UI.ThemeSpec.darkPlus
  check "tests: no recent file, no theme file, theme Save writes nothing"
    (rf.isNone && tf.isNone && !saved) s!"{rf} {tf} {saved}"

end EditorFileRegressions
