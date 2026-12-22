/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunNav
import Ideil.UI.RunTree
import Ideil.UI.RunGit
import Ideil.UI.FileTree
import Ideil.UI.Panel

/-!
# Diff tabs and the Comparator audit: the reducer

* `openDiffDoc` opens (or refreshes) a read-only `DocKind.diff` tab. Its buffer is the right-hand
  line of each row, so the cursor, `Ln N` and the scroll work as in a text tab. Esc closes it
  without a prompt (`Update.baseKey`). The engine never sees it, because read-only tabs have no
  engine.
* "Git: Diff with HEAD" (`gitDiffHead`): `AppJob.gitShow` → `AppMsg.gitShown` (`diffMsg`) → a diff
  tab, with HEAD on the left and the buffer on the right, titled `A.lean ⇄ HEAD`.
* "Compare: Active File with…" (`compareWith`): `compareFrom?` and quick open (files). An open tab
  is compared at once. A file from the scan goes through `AppJob.readFile` → `AppMsg.fileRead`.
* "Comparator: Audit Challenge vs Solution" (`comparatorAudit`): `comparatorKick` (after each event)
  opens both files. It makes each file active in turn, and asks for its `NavKind.audit` (the answers
  belong to one audit and one text version). It fills the Audit tab with `Comparator.compare`,
  and opens the diff (with Challenge on the left).

## References

* `docs/design/second-checker.md`: the diff tab and the audit.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The lines of the text of a file, as the editor splits them. -/
def textLines (t : String) : Array String :=
  (Document.decode t).buf.lines

/-- The (pseudo) path of a diff tab. It is unique for each right-hand file and left title. -/
def diffDocPath (base : System.FilePath) (other : String) : System.FilePath :=
  ⟨s!"{base} ⇄ {other}"⟩

/-- Opens diff `d` in a tab titled `title` (`A.lean ⇄ HEAD`), or refreshes the diff tab with the
same `path`. The tab becomes active. -/
def openDiffDoc (s : State) (d : DiffData) (path : System.FilePath) (title : String)
    (msg? : Option String := none) : State × Array Cmd :=
  let n := d.changedRows
  let message := msg?.getD <|
    if d.truncated then s!"{title}: too large to align, compared line by line ({n} rows differ)"
    else if n == 0 then s!"{title}: no differences"
    else s!"{title}: {n} row{if n == 1 then "" else "s"} differ (Esc closes)"
  let doc : EditorDoc :=
    { buf := Buffer.ofLines d.bufferLines, doc := { path, displayName := title },
                           readOnly := true, kind := .diff d, gitHunks := some #[] }
  let s := s.modifyDoc fun x => { x with undo := x.undo.breakGroup }
  let s := (s.toGroupWith (·.doc.path == path)).1  -- refreshed in the group that has it
  let s := match s.docs.findIdx? (·.doc.path == path) with
    | some i => { s with docs := s.docs.set! i doc, active := i }
    | none => { s with docs := s.docs.push doc, active := s.docs.size }
  ({ s with focus := .editor, message }, #[.docSwitched])

/-! ### Git: Diff with HEAD -/

/-- Git: Diff with HEAD. This asks the shell for the HEAD text of the active file (`diffMsg` opens
the tab). -/
def gitDiffHead (s : State) : State × Array Cmd :=
  if s.cur.kind.isDiff then s.say "This tab is a diff already" else
  match s.gitRoot? with
  | .error e => s.say (if e.startsWith "Git is off" then e else "Not in a git repository")
  | .ok root => (s.withMessage "Reading HEAD…", #[.io (.gitShow root (s.absPath s.doc.path))])

/-! ### Compare: Active File with… -/

/-- The title of the file pick of Compare: Active File with…, for the active tab `name`. -/
def compareTitle (name : String) : String := s!"Compare {name} with… (Enter picks, Esc cancels)"

/-- Compare: Active File with…. This keeps the active file, and opens quick open for the other file.
-/
def compareWith (s : State) : State × Array Cmd :=
  if s.cur.kind.isDiff then s.say "This tab is a diff already" else
  let name := s.cur.tabName
  let (s, cs) := { s with compareFrom? := some (s.absPath s.doc.path) }.openQuickOpen
  let s := match s.overlay with
    | some (.quickPick q) =>
      { s with overlay := some (.quickPick { q with titleOverride? := some (compareTitle name) }) }
    | _ => s
  (s, cs)

/-- Compares the open file `fromPath` (left) with `right` (`rightName`, from `rightPath`). -/
def compareDiff (s : State) (fromPath : System.FilePath) (right : Array String) (rightName : String)
    (rightPath : System.FilePath) : State × Array Cmd :=
  let s := { s with compareFrom? := none }
  match s.allDocs.find? (fun d => s.absPath d.doc.path == fromPath) with
  | none => s.say "Compare: the first file is no longer open"
  | some a =>
    let title := s!"{a.tabName} ⇄ {rightName}"
    s.openDiffDoc (DiffData.make a.tabName rightName a.buf.lines right)
      (diffDocPath fromPath rightPath.toString) title

/-- Enter in quick open during a compare. An open tab is compared at once, and another file is first
read (`AppJob.readFile`). The value is `none` when no compare is pending. -/
def compareAccept? (s0 : State) (q : QuickPickState) : Option (State × Array Cmd) :=
  match s0.compareFrom? with
  | none => none
  | some fromPath =>
    match (q.selected?.map (·.action) : Option PickAction) with
    | some (.openPath p) =>
      let p := s0.absPath p
      some (s0.withMessage s!"Reading {p.fileName.getD p.toString}…", #[.io (.readFile p)])
    | some (.tab i) =>
      match s0.docs[i]? with
      | some d => some (s0.compareDiff fromPath d.buf.lines d.tabName (s0.absPath d.doc.path))
      | none => some ({ s0 with compareFrom? := none }, #[])
    | _ => some ({ s0 with compareFrom? := none }, #[])

/-! ### Comparator audit -/

/-- The Challenge and Solution pair: the sibling of the active file. Otherwise, this is the first
`Challenge.lean` of the workspace scan with a `Solution.lean` next to it. -/
def comparatorPair? (s : State) : Option (System.FilePath × System.FilePath) :=
  let p := s.absPath s.doc.path
  let name := p.fileName.getD ""
  let dir := p.parent.getD "."
  if name == "Challenge.lean" || name == "Solution.lean" then
    some (dir / "Challenge.lean", dir / "Solution.lean")
  else
    let scan := s.scan.getD #[]
    scan.findSome? fun rel =>
      let r := System.FilePath.mk rel
      if r.fileName != some "Challenge.lean" then none else
      let sib := match r.parent with
        | some d => (d / "Solution.lean").toString
        | none => "Solution.lean"
      if scan.contains sib then some (s.tree.root / rel, s.tree.root / sib) else none

/-- The engine cannot list declarations (`none` means that it can). The cause is the refusal of the
external engine (`engineRefusal?`, which names the toolchain of the project), or the engine is off.
-/
def auditUnavailable? (s : State) : Option String :=
  if let some m := s.engineRefusal? "Comparator: Audit" then some m
  else if s.engineLabel.startsWith "engine: off" then
    some "Comparator: Audit needs the embedded or supervised engine (the engine is off)"
  else none

/-- Why the audit of the tab `name` does not run: it has unsaved changes, and the audit judges a
fresh elaboration of the saved file. -/
def auditUnsavedText (name : String) : String :=
  s!"Comparator: {name} has unsaved changes; the audit checks the saved file again from its \
    start: save it first"

/-- File `p` exists, as far as the state knows. The state uses an open tab loaded from disk (or
edited), and otherwise the workspace scan. The value is `none` when neither can tell. -/
def knownFile? (s : State) (p : System.FilePath) : Option Bool :=
  match s.allDocs.find? (fun d => s.absPath d.doc.path == p) with
  | some d => some (d.doc.existed || d.doc.dirty || !d.buf.lines.all (·.isEmpty))
  | none =>
    let root := s.tree.root.toString
    match s.scan with
    | some scan =>
      if root.isEmpty || !p.toString.startsWith (root ++ "/") then none
      else some (scan.contains (p.toString.drop (root.length + 1)).toString)
    | none => none

/-- The message when one file of the pair does not exist. -/
def noPairMessage (missing other : System.FilePath) : String :=
  s!"Comparator: no {missing.fileName.getD missing.toString} \
    next to {other.fileName.getD other.toString}"

/-- Comparator: Audit Challenge vs Solution. This starts an audit of the pair of the workspace
(`comparatorKick` collects the answers). -/
def comparatorAudit (s : State) : State × Array Cmd :=
  match s.comparatorPair? with
  | none =>
    if s.scan.isNone && !s.tree.root.toString.isEmpty then
      let (s, cs) := s.requestScan
      (s.withMessage
        "Comparator: scanning the workspace for Challenge.lean / Solution.lean; run it again", cs)
    else s.say "Comparator: no Challenge.lean with a Solution.lean next to it"
  | some (c, so) =>
    if s.knownFile? c == some false then s.say (noPairMessage c so) else
    if s.knownFile? so == some false then s.say (noPairMessage so c) else
    let r : ComparatorRun := { challenge := c, solution := so, returnTo := s.absPath s.doc.path,
                               number := s.navNextId, diffOnly? := s.auditUnavailable? }
    -- Both files need an answer from this audit, even if neither buffer changed.
    ({ s with comparator? := some r, auditCache := #[], panel := { s.panel with auditRows := #[] },
              message :=
                "Comparator: collecting the declarations of Challenge.lean and Solution.lean…" },
                #[])

/-- The tab, text generation and line endings that identify one input of an audit. -/
def auditVersion (d : EditorDoc) : AuditVersion :=
  (d.uid, d.editGen, d.doc.finalNewline, d.doc.crlf)

/-- True if what the audit answer `e` rests on is not what the engine of its tab `d` has now. These
are the cases:

* its import read other files than the import of the audit;
* no verdict can rest on its imports, and one could in the audit;
* a build or a change of the settings came after its check. -/
def auditOutdated (s : State) (e : AuditCacheEntry) (d : EditorDoc) : Bool :=
  (match e.importStamp?, d.importStamp? with
    | some a, some b => a != b
    | _, _ => false) ||
  e.gap?.isNone && match (s.verdictOf d).engine with
    | some (.noProject _, _) | some (.uncovered _, _) => true
    | some (run, _) => run.outdated
    | none => false

/-- The message when the rows of the Audit tab go away because of the imports of tab `name`. -/
def auditOutdatedMessage (name : String) : String :=
  s!"Comparator: the imports of {name} changed after the audit; run it again"

/-- Both answers are in (or no engine can give them): the Audit tab and the diff. Answers that
cannot give a verdict (`Comparator.incomplete?`) show `✗ Audit incomplete: <reason>` in the Audit
tab, and open no diff. -/
def comparatorFinish (s : State) (r : ComparatorRun)
    (res : Option (AuditCacheEntry × AuditCacheEntry)) : State × Array Cmd :=
  let s := { s with comparator? := none }
  let doc? (p : System.FilePath) := s.allDocs.find? fun d => s.absPath d.doc.path == p
  let lines (p : System.FilePath) := ((doc? p).map (·.buf.lines)).getD #[]
  let back (s : State) : State :=
    match s.docs.findIdx? (fun d => s.absPath d.doc.path == r.returnTo) with
    | some i => { s with active := i }
    | none => s
  let showRows (s : State) (rows : Array AuditRow) : State :=
    { s with panel := s.panel.setList .audit rows, build := { s.build with visible := true },
             auditOf := (res.map fun (a, b) => #[a, b]).getD #[] }
  match res.bind fun (a, b) => Comparator.incomplete? a b with
  | some why =>
    let v := Comparator.incompleteVerdict why
    ({ back (showRows s #[{ text := v, ok := false }]) with message := v }, #[.docSwitched])
  | none =>
  let (s, msg) := match res with
    | some (a, b) =>
      let rep := Comparator.compare a.decls b.decls r.solution
      (showRows s rep.rows, rep.verdict)
    | none => (s, r.diffOnly?.getD "")
  -- back to the tab the audit started from, then the diff (left = Challenge) on top
  let s := back s
  let d := DiffData.make "Challenge.lean" "Solution.lean" (lines r.challenge) (lines r.solution)
  s.openDiffDoc d (diffDocPath r.solution "Challenge.lean") "Challenge.lean ⇄ Solution.lean"
    (some msg)

/-- Drives a Comparator audit, after each event. It opens the files, makes each file active in turn,
and asks for its declarations. It caches the answers, and finishes when both are in. -/
def comparatorKick (s : State) : State × Array Cmd := Id.run do
  let some r := s.comparator? | do
    if s.panel.auditRows.isEmpty then return (s, #[])
    let drop : State :=
      { s with panel := { s.panel with auditRows := #[] }, auditCache := #[], auditOf := #[] }
    for e in s.auditOf do
      -- A displayed result belongs to both tab versions. A reload can leave all lines equal.
      let some d := s.allDocs.find? fun d => s.absPath d.doc.path == e.path && !d.doc.dirty &&
        auditVersion d == e.version | return (drop, #[])
      if s.auditOutdated e d then
        return ({ drop with message := auditOutdatedMessage d.tabName }, #[])
    return (s, #[])
  let idx (p : System.FilePath) := s.docs.findIdx? fun d => s.absPath d.doc.path == p
  -- a pair file that was opened for the audit but is not on disk: no pair
  for (p, o) in [(r.challenge, r.solution), (r.solution, r.challenge)] do
    if r.openedFor.contains p then
      if let some i := idx p then
        let d := s.docs.getD i default
        if !d.doc.existed && !d.doc.dirty && d.buf.lines.all (·.isEmpty) then
          let (s', cs) := s.closeTabNow i
          return ({ s' with comparator? := none, message := noPairMessage p o }, cs)
  -- open a file of the pair when it is needed (once; still missing on the next event: an error)
  let openOrFail (p : System.FilePath) : State × Array Cmd :=
    if r.openedFor.contains p then
      ({ s with comparator? := none,
                message := s!"Comparator: could not open {p.fileName.getD p.toString}" }, #[])
    else
      ({ s with comparator? := some { r with openedFor := r.openedFor.push p, openAsked := true } },
        #[.openFile p])
  if r.diffOnly?.isSome then
    for p in [r.challenge, r.solution] do
      if (idx p).isNone then return openOrFail p
    return s.comparatorFinish r none
  for p in [r.challenge, r.solution] do
    if let some i := idx p then
      let d := s.docs.getD i default
      if d.doc.dirty then
        return s.comparatorFinish { r with diffOnly? := some (auditUnsavedText d.tabName) } none
      -- (the engine has another text than the file: no answer of it is about the file)
      if let some why := leanDiffersReason d then
        let e (q : System.FilePath) : AuditCacheEntry :=
          { path := q, version := auditVersion (((idx q).bind (s.docs[·]?)).getD d), decls := #[],
            gap? := if q == p then some why else none }
        return s.comparatorFinish r (some (e r.challenge, e r.solution))
  let cached (p : System.FilePath) : Option AuditCacheEntry :=
    match idx p with
    | some i =>
      let v := auditVersion (s.docs.getD i default)
      s.auditCache.find? fun e => e.path == p && e.version == v
    | none => none
  match cached r.challenge, cached r.solution with
  | some a, some b => return s.comparatorFinish r (some (a, b))
  | ca, _ =>
    -- for speed, the active tab first when it is one of the pair, so a file that is
    -- already elaborated is asked before any tab switch (each switch starts a new worker)
    let act := s.absPath s.doc.path
    let t := if (act == r.challenge || act == r.solution) && (cached act).isNone then act
      else if ca.isNone then r.challenge else r.solution
    let some ti := idx t | return openOrFail t
    let now := s.nowMs
    -- the wait for this file began at its tab switch (or the first look at it)
    let t0 := match r.waitFrom? with
      | some (p, w) => if p == t then w else now
      | none => now
    -- (the wait for Lake's answer about the file is not a wait for its engine)
    let forLake := ti == s.active && s.engineRun == .awaitingLake
    let t0 := if forLake then now else t0
    let over := now ≥ t0 + Comparator.waitCapMs
    let waiting := if forLake then
        s!"Comparator: waiting for Lake's answer about {t.fileName.getD t.toString}…"
      else s!"Comparator: waiting for {t.fileName.getD t.toString} to elaborate…"
    let ask (s : State) (r : ComparatorRun) : State :=
      let s := s.navRequest .audit (auto := true) (audit := r.number)
      { s with comparator? := some
                 { r with req? := some (t, s.navReqId, auditVersion s.cur),
                          waitFrom? := some (t, t0) } }
    -- nothing usable within the cap: record it, `comparatorFinish` says why
    let giveUp (s : State) (ds : Array UIAuditDecl) : State :=
      let e : AuditCacheEntry :=
        { path := t, version := auditVersion s.cur, decls := ds, ready := false }
      { s with auditCache := (s.auditCache.filter (·.path != t)).push e,
               comparator? := some { r with req? := none, waitFrom? := none } }
    if ti != s.active then
      -- the bridge follows the switch before its next poll, so the request can go with it
      let (s', cs) := s.switchTab ti
      let r := { r with req? := none, waitFrom? := some (t, now) }
      if s'.cur.progressLine.isSome then
        return ({ s' with comparator? := some r, message := waiting }, cs)
      return (ask s' r, cs)
    if s.readOnly then
      return s.comparatorFinish
        { r with diffOnly? := some s!"Comparator: {s.cur.tabName} is read-only (no engine)" } none
    -- ask only once the engine is idle on this tab (no progress bar)
    if r.req?.isNone && s.cur.progressLine.isSome then
      if over then return (giveUp s #[], #[])
      return ({ s with comparator? := some { r with waitFrom? := some (t, t0) },
                       message := waiting }, #[])
    match r.req? with
    | some (p, id, version) =>
      if p != t || version != auditVersion s.cur then return (ask s r, #[])
      match s.cur.audit with
      | some (aid, ds) =>
        if aid == id then
          if ds.isEmpty then
            if let some m := s.auditUnavailable? then
              return s.comparatorFinish { r with diffOnly? := some m } none
          if !s.cur.auditReady then
            -- not fully elaborated yet: ask again (each ask waits up to the goal timeout)
            if over then return (giveUp s ds, #[])
            return ({ s with comparator? := some { r with req? := none, waitFrom? := some (t, t0) },
                             message := waiting }, #[])
          let e : AuditCacheEntry :=
            { path := t, version, decls := ds, errors := s.cur.auditErrors,
              gap? := s.cur.auditGap?, importStamp? := s.cur.importStamp? }
          let cache := (s.auditCache.filter (·.path != t)).push e
          return ({ s with auditCache := cache,
                           comparator? := some { r with req? := none, waitFrom? := none } }, #[])
      | none => pure ()
      -- another request took the slot (a hover, a completion): ask again
      if s.navReqId != id then return (ask s r, #[])
      if over then return (giveUp s #[], #[])
      if forLake then
        return ({ s with comparator? := some { r with waitFrom? := some (t, now) },
                         message := waiting }, #[])
      return (s, #[])
    | none => return (ask s r, #[])

/-- The answers of the shell for diff tabs, or `none` for other messages. -/
def diffMsg (s : State) (m : AppMsg) : Option (State × Array Cmd) :=
  match m with
  | .gitShown p text? =>
    match s.allDocs.find? (fun d => s.absPath d.doc.path == p) with
    | none => some (s, #[])
    | some d =>
      match text? with
      | none => some (s.say "No HEAD version of this file")
      | some t =>
        let name := d.tabName
        some
          (s.openDiffDoc (DiffData.make "HEAD" name (textLines t) d.buf.lines)
            (diffDocPath p "HEAD")
          s!"{name} ⇄ HEAD")
  | .fileRead p text? =>
    match s.compareFrom? with
    | none => some (s, #[])
    | some fromPath =>
      match text? with
      | none =>
        some
          ({ s with compareFrom? := none,
                    message := s!"Could not read {p.fileName.getD p.toString}" }, #[])
      | some t => some (s.compareDiff fromPath (textLines t) (p.fileName.getD p.toString) p)
  | _ => none

end State

namespace RunDiff

/-- Git: Diff with HEAD, Compare: Active File with… and the Comparator audit, or `none` for the
other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .gitDiffHead => some s.gitDiffHead
  | .compareWith => some s.compareWith
  | .comparatorAudit => some s.comparatorAudit
  | _ => none

end RunDiff

end Ideil.UI
