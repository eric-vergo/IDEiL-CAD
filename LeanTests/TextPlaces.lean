/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App.Cad
import Ideil.UI.RunBackup
import LeanTests.LinkedFolders

/-!
# The place at which the text of a tab was read

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--text-places`). A tab
keeps its text when a symbolic link in its path gets another target, or is removed. Workspace trust
asks about the place at which that text was read too (`Ideil.Core.Document.readAt`):

1. **Records** (`records`): which place a tab records when it reads its file, is edited, loses its
   file, saves, reads the file again, and comes back from a recovery copy.
2. **Questions** (`questions`): the places that trust asks about for such a text, a place whose path
   the system does not give, and the permit of a build in a project on behalf of a file elsewhere.
3. **Refused texts** (`refusedTexts`): with the engines of each kind, a text that was read in a
   folder without trust runs neither after the link is removed or leads into the project, nor after
   a tab switch and Restart Engine. The file runs when it was read again.
4. **Kept engines** (`keptTrust`): Stop Trusting of the place of a hidden tab, a hidden tab that
   trust refuses, a refused text that comes back from a recovery copy, and the engines of the other
   tabs of the project.
5. **The CAD view** (`cadView`): the view of a file with `#cad` starts no worker for such a text.

The engines are stand-ins behind the gate of the real ones (`EngineBridge.createEngine`), and record
each text that they get.
-/

namespace LeanTests.TextPlaces

open Ideil.Core Ideil.Engine Ideil.Project Ideil.UI
open LeanTests.DocumentIdentity (linkTo mentions project)
open LeanTests.KeptEngines (load pollN withText)
open LeanTests.LinkedFolders (errorOf neighbours trusting)
open LeanTests.Support (Check withTempDir)

/-- A state whose tabs are `docs`, with the tab `active` shown. -/
def stateOf (docs : Array EditorDoc) (active : Nat := 0) : State :=
  { docs, active, cols := 120, rows := 30 }

/-- `s` after the editor compared its tabs with the disk, as it does it every two seconds. With
`force`, the shown tab is read again as Revert File does it. -/
def looked (s : State) (hooks : Hooks := {}) (force : Bool := false) : IO State :=
  return (← checkDisk hooks { st := s } true force).st

/-- The place that the tab `i` of `s` records. -/
def placeOf (s : State) (i : Nat := 0) : Option System.FilePath :=
  s.docs[i]!.doc.readAt.map (·.place)

/-! ## 1. Records -/

/-- The place that a tab records. -/
def records (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  let way := tmp / "trusted" / "way"
  let file := way / "Y.lean"
  let there := some (tmp / "other" / "sub" / "Y.lean")
  let inside := some (tmp / "trusted" / "inside" / "Y.lean")
  linkTo "../other/sub" way
  let d ← readEditorDoc file
  let s := stateOf #[d]
  let edited := withText s "#eval 1\n"
  check "place: a tab records where its file really lies"
    (d.doc.path == file && placeOf s == there) s!"{placeOf s}"
  check "place: an edit does not change it" (placeOf edited == there) s!"{placeOf edited}"
  check "place: a file that is not there has none"
    ((← readEditorDoc (way / "New.lean")).doc.readAt.isNone) ""
  -- the link is removed, and made again to a folder of the project
  IO.FS.removeFile way
  let gone ← looked s
  check "place: the text of a file that is gone keeps it"
    (placeOf gone == there && gone.docs[0]!.doc.dirty) s!"{placeOf gone}"
  linkTo "inside" way
  let kept ← looked gone
  check "place: a text that is not saved keeps it when another file comes into view"
    (placeOf kept == there && placeOf (← looked edited) == there) s!"{placeOf kept}"
  let reverted ← looked kept (force := true)
  check "place: Revert File records the new one" (placeOf reverted == inside)
    s!"{placeOf reverted}"
  let reloaded ← looked s
  check "place: a reload of the file records the new one" (placeOf reloaded == inside)
    s!"{placeOf reloaded}"
  match ← kept.docs[0]!.publish (.ofFound (← Ideil.Rt.IO.observe file)) with
  | .saved d =>
    check "place: a save records where the text went"
      (d.doc.readAt.map (·.place) == inside) s!"{d.doc.readAt}"
  | _ => check "place: a save records where the text went" false "not saved"
  -- the same file at another place: its folder was moved, and the link to it follows
  linkTo "../loose" way
  let z := stateOf #[← readEditorDoc (way / "Z.lean")]
  IO.FS.rename (tmp / "loose") (tmp / "moved")
  linkTo "../moved" way
  let same ← looked z
  check "place: a file whose folder moved is read again at its new place"
    (placeOf same == some (tmp / "moved" / "Z.lean") && !same.docs[0]!.doc.dirty)
    s!"{placeOf same}"
  let unsaved := withText z "#eval 1\n"
  check "place: but not the text of an edit"
    (placeOf (← looked unsaved) == some (tmp / "loose" / "Z.lean")) ""
  -- recovery copies
  let copy : Backup :=
    { kind := .file, path := file.toString, mtime := some (5, 0), text := "#eval 2\n",
      place := Backup.placeName (there.map (↑·)) }
  check "place: a recovery copy keeps it"
    ((Backup.ofText copy.encode).toOption == some copy) copy.encode
  let odd := { copy with place := Backup.placeName (some "/a/x\n/y") }
  check "place: a place that a copy cannot hold is nowhere"
    (odd.place == some Document.nowhere.toString) s!"{odd.place}"
  let restored (b : Backup) (now : Nat) : State × Bool :=
    (stateOf #[]).restoreTab { backup := b, copy := "/copy", disk := some "#eval 3\n",
                               diskMtime := some (now, 0), diskAt := inside.map (↑·) }
  let (r, took) := restored copy 5
  check "place: a restored text has that of the copy, and no undo to the text of the file"
    (took && placeOf r == there && r.docs[0]!.undo.past.isEmpty) s!"{placeOf r}"
  let (r, took) := restored { copy with place := inside.map (·.toString) } 5
  check "place: a text restored where it was read can be undone"
    (took && placeOf r == inside && !r.docs[0]!.undo.past.isEmpty) s!"{placeOf r}"
  let old := { copy with place := none }
  check "place: a copy that names none has that of its file when the file is as it was"
    (placeOf (restored old 5).1 == inside) s!"{placeOf (restored old 5).1}"
  check "place: a copy that names none is nowhere when the file changed"
    (placeOf (restored old 6).1 == some Document.nowhere) s!"{placeOf (restored old 6).1}"
  let (r, _) := s.restoreRecovery file (some copy.text) (readAt? := inside.map (↑·))
  check "place: Restore from Recovery Copy takes that of the copy"
    (placeOf r == inside && r.docs[0]!.undo.past.isEmpty) s!"{placeOf r}"

/-! ## 2. Questions -/

/-- A folder below `dir` whose physical path is longer than the system permits, reached by the link
`dir/deep`: a file in it opens through the link. -/
def deepFolder (dir : System.FilePath) : IO System.FilePath := do
  let long (c : Char) : System.FilePath := "".pushn c 200
  let c := dir / "r" / long 'a' / long 'b' / long 'c'
  IO.FS.createDirAll (c / long 'e')
  linkTo ("r" / long 'a' / long 'b' / long 'c').toString (dir / "k")
  linkTo (long 'e').toString (c / "j")
  IO.FS.createDirAll (dir / "k" / "j" / long 'f')
  linkTo (long 'e' / long 'f').toString (c / "i")
  linkTo "k/i" (dir / "deep")
  return dir / "deep"

/-- The places that trust asks about for a text, and the permits of a build. -/
def questions (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  let store := tmp / "store"
  let way := tmp / "trusted" / "way"
  let file := way / "Y.lean"
  linkTo "inside" way
  let asked (place : System.FilePath) (path := file) :
      IO (Array (String × TrustSubjectKind) × Bool) := do
    let missing := (← Trust.subjectsOf path true place).filter (·.level == .restricted)
    return (missing.map fun t => (t.path, t.kind),
      (← Trust.forText path place) == .trusted)
  let named (what : String) (place : System.FilePath)
      (want : Array (System.FilePath × TrustSubjectKind)) (path := file) : IO Unit := do
    let (got, runs) ← asked place path
    check s!"text: {what}" (got == want.map (fun (p, k) => (p.toString, k)) &&
      runs == want.isEmpty) s!"{repr got} {runs}"
  trusting store #[tmp / "trusted"] do
    named "of the file itself: nothing more is asked" (tmp / "trusted/inside/Y.lean") #[]
    named "of another file of the project: nothing more is asked" (tmp / "trusted/Mine.lean") #[]
    named "of another project: that project is asked about" (tmp / "other/sub/Y.lean")
      #[(tmp / "other", .linkedProject)]
    named "of a folder in no project: the folder is asked about" (tmp / "loose/Z.lean")
      #[(tmp / "loose", .linkedFolder)]
    named "of the folder that holds the project: the file is asked about" (tmp / "Top.lean")
      #[(tmp / "Top.lean", .file)]
    named "of a place that nobody can tell: it does not run" Document.nowhere #[(file, .file)]
    -- one file of a folder in no project: the folder is asked about, by its full path
    let one ← Trust.subjectsOf (tmp / "trusted" / "One.lean") true
    let body := (TrustPrompt.trustDialog (one.filter (·.level == .restricted))).body
    check "question: a link to one file asks for the folder in which it lies, by its full path"
      (body.any (· == s!"  Folder behind a link: {tmp / "loose"}")) s!"{body}"
  trusting store #[tmp / "trusted", tmp / "other", tmp / "loose"] do
    named "of another project that is trusted: it runs" (tmp / "other/sub/Y.lean") #[]
    -- a link to a trusted folder takes the place of the folder that the text came from
    IO.FS.rename (tmp / "loose") (tmp / "moved")
    discard <| Trust.revokeNamed (tmp / "loose").toString
    linkTo "other" (tmp / "loose")
    named "a folder whose place a link took: the trust of the link's target does not count"
      (tmp / "loose/Z.lean") #[(tmp / "loose", .linkedFolder)]
    -- Trust records what the question named, and follows no link that came since
    discard <| Trust.revoke (tmp / "other")
    let ok ← Trust.grantNamed (tmp / "loose").toString
    check "question: Trust records the named place, and not the target of a link there"
      (ok && (← Trust.levelAt (tmp / "loose")) == .trusted &&
        (← Trust.levelOf (tmp / "other")) == .restricted) ""
  -- a place whose physical path the system does not give
  let deep ← deepFolder (tmp / "trusted")
  IO.FS.writeFile (deep / "A.lean") "#eval 6 * 7\n"
  trusting store #[tmp / "trusted"] do
    let d ← readEditorDoc (deep / "A.lean")
    let (got, runs) ← asked Document.nowhere (deep / "A.lean")
    check "text: a file whose physical path is too long opens and does not run"
      (d.doc.loadError.isNone && d.doc.readAt.map (·.place) == some Document.nowhere && !runs &&
        (← Trust.forWorkspace (deep / "A.lean")) == .restricted) s!"{d.doc.loadError} {repr got}"
  -- a permit is about the folder in which the process runs, and about the file that it runs for
  let held {α : Type} (act : IO α) : IO Bool := return (← errorOf (discard act)).isNone
  trusting store #[tmp / "trusted"] do
    check "permit: a run in a project without trust is refused, whatever the file leads to"
      (!(← held (Trust.permitFor .lake (tmp / "other") file)) &&
        (← held (Trust.permitFor .lake (tmp / "trusted") file))) ""
    check "permit: a run for a file without trust is refused in a trusted project"
      (!(← held (Trust.permitFor .lake (tmp / "trusted") (tmp / "other/X.lean")))) ""
    check "permit: so is a run for a text without trust"
      (!(← held (Trust.permitFor .lake (tmp / "trusted") file (tmp / "other/sub/Y.lean")))) ""
  trusting store #[tmp / "trusted", tmp / "other"] do
    let p ← Trust.permitFor .lake (tmp / "other") file
    let before ← p.stillHeld
    discard <| Trust.revoke (tmp / "other")
    check "permit: it ends when the project of the run loses its trust"
      (before.isNone && (← p.stillHeld).isSome) s!"{before}"
  trusting store #[tmp / "trusted"] do
    let p ← Trust.permitFor .lake (tmp / "trusted") file
    linkTo "../other/sub" way
    check "permit: it ends when the file leads to a place without trust" (← p.stillHeld).isSome ""

/-! ## 3. Refused texts -/

/-- The stand-in engines of one bridge. -/
structure Seen where
  /-- The projects whose engine started and stopped. -/
  log : IO.Ref (Array String)
  /-- Each text that an engine got. -/
  texts : IO.Ref (Array String)

/-- `act` with a bridge whose engines of `kind` are stand-ins, opened on `s`. Exactly the folders
`dirs` are trusted. -/
def within (store : System.FilePath) (kind : EngineKind) (dirs : Array System.FilePath) (s : State)
    (act : EngineBridge.Bridge → Hooks → Seen → IO Unit) : IO Unit := do
  let seen : Seen := { log := ← IO.mkRef #[], texts := ← IO.mkRef #[] }
  let calls ← IO.mkRef #[]
  let spawn (_ : EngineKind) (f : System.FilePath) : IO (Engine × ProjectInfo) := do
    let some ws ← engineWorkspace? f | throw (IO.userError "no workspace found")
    let name := ws.root.fileName.getD ""
    seen.log.modify (·.push s!"start {name}")
    let eng := LeanTests.KeptEngines.textEngine calls (← IO.mkRef "")
    let got (t : String) : IO Unit := seen.texts.modify (·.push t)
    return ({ eng with
      openDoc := fun _ t => got t, update := fun _ t => got t, refresh := fun _ t => got t
      shutdown := seen.log.modify (·.push s!"stop {name}") }, { ws? := some ws })
  trusting store dirs do
    let br ← EngineBridge.new { kind, checker := .off, debounceMs := 0, spawn? := some spawn }
      s.doc.path
    let hk := EngineBridge.hooks br
    try
      hk.onOpen s
      pollN hk br s 6 (← IO.mkRef {})
      act br hk seen
    finally hk.onQuit

/-- `s` with the tab `i` shown, after the engine bridge followed the switch. -/
def switched (br : EngineBridge.Bridge) (hk : Hooks) (s : State) (i : Nat) : IO State := do
  let s := { s with active := i }
  hk.onDocSwitched s
  pollN hk br s 8 (← IO.mkRef {})
  return s

/-- Restart Engine on `s`. -/
def restarted (br : EngineBridge.Bridge) (hk : Hooks) (s : State) : IO Unit := do
  hk.onRestart s
  pollN hk br s 8 (← IO.mkRef {})

/-- A text of a place without trust runs in no engine, whatever the link does afterwards. -/
def refusedTexts (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  IO.FS.writeFile (tmp / "other/sub/Y.lean") "#eval \"other\"\n"
  IO.FS.writeFile (tmp / "trusted/inside/Y.lean") "#eval \"inside\"\n"
  let way := tmp / "trusted" / "way"
  for kind in [EngineKind.embedded, .supervised, .external] do
    let name := kind.name
    let start : IO State := do
      linkTo "../other/sub" way
      return stateOf #[← load (tmp / "trusted" / "Mine.lean"), ← load (way / "Y.lean")]
    let ran (seen : Seen) (what : String) : IO Bool :=
      return (← seen.texts.get).any (·.contains what)
    -- each thing that gives an engine the text of the shown tab
    let tries (br : EngineBridge.Bridge) (hk : Hooks) (s : State) : IO State := do
      let s ← switched br hk { s with active := 0 } 0
      let s ← switched br hk s 1
      restarted br hk s
      let s := withText s (EngineBridge.stateText s ++ "-- typed\n")
      hk.onDocChanged s
      pollN hk br s 8 (← IO.mkRef {})
      return s
    let s ← start
    within (tmp / "store") kind #[tmp / "trusted"] s fun br hk seen => do
      let s ← switched br hk s 1
      check s!"text: {name}: a file in a place without trust does not run"
        (!(← ran seen "other") && (← br.loc.get).restricted) s!"{← seen.texts.get}"
      IO.FS.removeFile way
      let s ← tries br hk (← looked s hk)
      check s!"text: {name}: its text does not run after the link is removed"
        (!(← ran seen "other") && (← br.loc.get).restricted) s!"{← seen.texts.get}"
      linkTo "inside" way
      let s ← tries br hk (← looked s hk)
      check s!"text: {name}: nor after a link into the project takes its place"
        (!(← ran seen "other") && (← br.loc.get).restricted) s!"{← seen.texts.get}"
      let s ← looked s hk (force := true)
      pollN hk br s 8 (← IO.mkRef {})
      check s!"text: {name}: the file runs when it was read again in the project"
        ((← ran seen "inside") && !(← ran seen "other") && !(← br.loc.get).restricted)
        s!"{← seen.texts.get}"
    -- edited there, with no moment in which the file was gone
    let s ← start
    within (tmp / "store") kind #[tmp / "trusted"] s fun br hk seen => do
      let s := withText (← switched br hk s 1) "#eval \"other\" -- edited\n"
      linkTo "inside" way
      discard <| tries br hk (← looked s hk)
      check s!"text: {name}: an edited text does not run after the link leads into the project"
        (!(← ran seen "other") && (← br.loc.get).restricted) s!"{← seen.texts.get}"
    -- the link leads elsewhere only while the shown tab, or a hidden one, is read again
    linkTo "inside" way
    let s := stateOf #[← load (tmp / "trusted" / "Mine.lean"), ← load (way / "Y.lean")]
    for hidden in [false, true] do
      within (tmp / "store") kind #[tmp / "trusted"] s fun br hk seen => do
        let s ← switched br hk s 1
        let s ← if hidden then switched br hk s 0 else pure s
        linkTo "../other/sub" way
        let s ← looked s hk
        linkTo "inside" way
        br.loc.modify ({ · with lastUpkeepMs := 0 })
        pollN hk br s 30 (← IO.mkRef {})
        restarted br hk { s with active := 1 }
        check s!"text: {name}: a text read while the link led elsewhere does not run \
            (hidden tab: {hidden})"
          ((← ran seen "inside") && !(← ran seen "other")) s!"{← seen.texts.get}"

/-! ## 4. Kept engines -/

/-- What a change of trust, or of the target of a link, does to the engines of the open tabs. -/
def keptTrust (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  project (tmp / "third") #[("T", false)] #[("T.lean", "")]
  let way := tmp / "trusted" / "way"
  linkTo "inside" way
  let tabs (files : Array String) : IO State := do
    return stateOf (← files.mapM fun (f : String) => load (tmp / f))
  let dirs (ds : Array String) := ds.map fun (d : String) => tmp / d
  -- the server of a project also runs the files of the tabs that were opened after its first one
  let s ← tabs #["trusted/Mine.lean", "trusted/Link.lean", "third/T.lean"]
  within (tmp / "store") .external (dirs #["trusted", "other", "third"]) s fun br hk seen => do
    let s ← switched br hk (← switched br hk s 1) 2
    let before ← seen.log.get
    discard <| Trust.revoke (tmp / "other")
    restarted br hk s
    check "kept server: Stop Trusting of the place of a hidden tab ends it"
      (before == #["start trusted", "start third"] && (← seen.log.get).contains "stop trusted")
      s!"{before} {← seen.log.get}"
  -- the server that stops for a refused text is not used again for the other tabs
  let s ← tabs #["trusted/Mine.lean", "trusted/way/Y.lean"]
  within (tmp / "store") .external (dirs #["trusted"]) s fun br hk seen => do
    let s ← switched br hk s 1
    let (s, _) := s.restoreRecovery s.doc.path (some "#eval \"other\"\n")
      (readAt? := some (tmp / "other" / "sub" / "Y.lean"))
    hk.onDocChanged s
    -- (the engine refuses the text, and the restart one second later finds the reason)
    pollN hk br s 40 (← IO.mkRef {})
    let refused := (← br.loc.get).restricted
    discard <| switched br hk s 0
    check "kept server: the other tab gets a new one after a recovery copy brought a refused text"
      (refused && (← seen.log.get) == #["start trusted", "stop trusted", "start trusted"] &&
        !(← seen.texts.get).any (·.contains "other"))
      s!"{refused} {← seen.log.get} {← seen.texts.get}"
  -- only the place behind one link lost its trust: the engines of the other tabs stay
  let s ← tabs #["trusted/Mine.lean", "trusted/Link.lean"]
  within (tmp / "store") .supervised (dirs #["trusted", "other"]) s fun br hk seen => do
    let s ← switched br hk s 1
    discard <| Trust.revoke (tmp / "other")
    restarted br hk s
    let held := (← br.sh.pool.get).members.map (·.key)
    check "kept engine: Stop Trusting of the place behind a link keeps the engines of other tabs"
      ((← seen.log.get) == #["start trusted", "start trusted", "stop trusted"] &&
        held == #[(tmp / "trusted" / "Mine.lean").toString] && (← br.loc.get).restricted)
      s!"{← seen.log.get} {held}"
  -- a hidden tab whose text is refused is no error of the shown tab
  let s ← tabs #["trusted/Mine.lean", "trusted/way/Y.lean"]
  within (tmp / "store") .supervised (dirs #["trusted"]) s fun br hk seen => do
    let s ← switched br hk (← switched br hk s 1) 0
    linkTo "../other/sub" way
    let edited := { withText { s with active := 1 } "#eval 1\n" with active := 0 }
    let said ← IO.mkRef #[]
    -- (the text is due in the next poll, before the identity of the tab is read again)
    br.loc.modify ({ · with lastUpkeepMs := 0 })
    for _ in [0:30] do
      for u in ← hk.poll edited do
        if let some m := u.message then said.modify (·.push m)
      LeanTests.KeptEngines.waitOps br
      IO.sleep 40
    check "kept engine: a hidden tab that trust refuses is no error of the shown tab"
      (!mentions (← said.get) "engine error" &&
        (← seen.log.get) == #["start trusted", "start trusted", "stop trusted"])
      s!"{← seen.log.get} {← said.get}"
  -- a folder that another window trusted: Restart Engine opens the refused tab
  linkTo "inside" way
  let s ← tabs #["trusted/Link.lean"]
  within (tmp / "store") .supervised (dirs #["trusted"]) s fun br hk seen => do
    let refused := (← br.loc.get).restricted
    discard <| Trust.grant (tmp / "other")
    restarted br hk s
    check "kept engine: Restart Engine opens a tab whose place is trusted by now"
      (refused && !(← br.loc.get).restricted && (← seen.log.get) == #["start trusted"])
      s!"{refused} {← seen.log.get}"
  -- the build of a project for a tab that no engine runs asks about the project alone
  IO.FS.writeFile (tmp / "loose" / "LICENSE") "text\n"
  linkTo "../loose/LICENSE" (tmp / "trusted" / "LICENSE")
  let s ← tabs #["trusted/Link.lean", "trusted/LICENSE"]
  within (tmp / "store") .supervised (dirs #["trusted"]) s fun br hk _ => do
    let built (i : Nat) : IO (Array String) := do
      hk.onBuild { s with active := i }
      let some r ← br.sh.build.get | return #[]
      return (← r.snapshot).lines
    let ms ← built 0
    check "build: a refusal names the place that is not trusted"
      (mentions ms "Lake builds are off" && ms.contains
        s!"Lake project behind a link: {tmp / "other"}" && !mentions ms "Lake project: ") s!"{ms}"
    let ms ← built 1
    check "build: for a licence behind a link, it is that of the project"
      (!ms.isEmpty && !mentions ms "Lake builds are off") s!"{ms}"

/-! ## 5. The CAD view -/

/-- The CAD view of a file with `#cad`: its worker starts only when the place of the text is
trusted. The worker is a stand-in that does not start, behind the session of the real one. -/
def cadView (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  neighbours tmp
  let way := tmp / "trusted" / "way"
  for d in ["other/sub", "trusted/inside"] do
    IO.FS.writeFile (tmp / d / "Part.lean") s!"-- {d}\n#cad plate\n"
  let starts ← IO.mkRef 0
  let opener : App.CadOpener := fun src v text readAt? => do
    let s ← App.Cad.openSession src v text readAt?
    return { s with start := fun _ => do
      starts.modify (· + 1)
      throw (IO.userError "a stand-in starts no worker") }
  -- the ticks of the shell until the view waits for nothing
  let ticks (st : State) : IO (Shell × Nat × Option Cad.Pane) := do
    starts.set 0
    let mut sh : Shell := { st, cadOpen? := some opener }
    for _ in [0:200] do
      sh ← App.Cad.sync sh
      let jobs := sh.jobs
      sh := { sh with jobs := #[] }
      for t in jobs do
        if let .ok e ← IO.wait t then sh := { sh with st := (update sh.st e).1 }
      IO.sleep 2
    let pane := (sh.st.allDocs.find? (·.kind.isCad)).map (·.cad)
    App.Cad.closeAll sh
    return (sh, ← starts.get, pane)
  linkTo "../other/sub" way
  let s ← looked (stateOf #[← load (way / "Part.lean")])
  let opened := (s.openCadView false).1
  linkTo "inside" way
  trusting (tmp / "store") #[tmp / "trusted"] do
    let (_, n, pane) ← ticks opened
    check "CAD view: a `#cad` text read in a place without trust starts no worker"
      (n == 0 && pane.any (·.restricted.isSome)) s!"{n} {pane.bind (·.restricted)}"
    -- the file is read again, and the view takes the new text with its place
    let again ← looked opened
    let again := { again with nowMs := again.nowMs + 1000 }.refreshCadViews
    let again := { again with nowMs := again.nowMs + 10000 }.refreshCadViews
    let (_, n, pane) ← ticks again
    check "CAD view: the file that was read again in the project starts one"
      (n > 0 && pane.any (·.restricted.isNone)) s!"{n} {pane.bind (·.restricted)}"
  trusting (tmp / "store") #[tmp / "trusted", tmp / "other"] do
    let (_, n, _) ← ticks opened
    check "CAD view: with both places trusted, the text starts one" (n > 0) s!"{n}"

/-- Every check. -/
def run (check : Check) : IO Unit := do
  records check
  questions check
  refusedTexts check
  keptTrust check
  cadView check

end LeanTests.TextPlaces
