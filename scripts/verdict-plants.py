#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Planted faults for the checks of the marks: does a check fail when the rule it guards is taken out?

Each plant puts one wrong behaviour into a scratch copy of this checkout (never into the checkout):
a tab that keeps what was said of another path, an engine that gives no answer and keeps its
statement, settings compared by time alone, and so on (`PLANTS`). The copy is then built and the
checks of the marks are run on it:

* the stub units `LeanTests.VerdictOracle.run`, `LeanTests.VerdictCurrency.run`,
  `LeanTests.ProjectSettings.run`, `LeanTests.CheckerSource.run` and `LineEndings.run` (oracle seed
  11, 30 steps);
* for a plant in the engine, which no stand-in engine runs, the suite its plant names (`LANES`:
  the re-check's acceptance tests, `tests/kernel/run.sh`, with the real engine and con-leche; the
  engine suite's `lookup` lane, with the inputs the real engines list; the engine units of the
  fresh re-check and the queued runs of `ideil-engine-test`), run on the copy without a plant too;
* with `--pty`, the terminal tests of `tests/pty/test_verdict_ground.py` as well.

    python3 -I scripts/verdict-plants.py list
    python3 -I scripts/verdict-plants.py check      (every plant's text is in the source exactly once)
    python3 -I scripts/verdict-plants.py run <scratch> [--pty] [<plant> ...]   (no name: every plant)

`<scratch>` is a folder this tool makes (an APFS copy of the tracked files and of the build folder
`.lake`, so the first build is short) or one it made before (it holds the marker `.verdict-plants`);
any other existing folder is refused. A run prints one line per plant (`<name>: N checks failed`
and the failing terminal tests) and writes `<scratch>/plants-summary.txt` and one log per plant.
Every plant must be caught by at least one stub check (or a check of its suite), and the copy without
a plant (`none`) by none.

Exit status: 0 when that holds for every plant run; 1 when a plant was caught by no stub check, the
unplanted copy failed a check, a plant's text is no longer in the source (the plant is to be brought
up to date with the code) or a build failed; 2 on a usage error.
Python, not Lean: it edits Lean sources as text and builds the copy with Lake, which a Lean program of
that same tree cannot do to itself.
"""

import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import home_isolate  # noqa: E402

POLL = "Ideil/UI/EngineBridge/Poll.lean"
OPS = "Ideil/UI/EngineBridge/Ops.lean"
REPORT = "Ideil/UI/EngineReport.lean"
ENGINE = "Ideil/UI/State/Engine.lean"
APP = "Ideil/UI/App.lean"
CONFIG = "Ideil/UI/EngineBridge/Config.lean"
SETUP = "Ideil/Project/Setup.lean"
CHROME = "Ideil/UI/Chrome.lean"
VERIFY = "Ideil/Kernel/Verify.lean"
FILES = "Ideil/UI/App/Files.lean"
DOC = "Ideil/UI/State/Doc.lean"
TABCHECK = "Ideil/UI/State/TabCheck.lean"
BRIDGE = "Ideil/UI/EngineBridge/Types.lean"
EOL = "Ideil/UI/RunEol.lean"
STATUS = "Ideil/Engine/Embedded/Status.lean"
EMBEDDED = "Ideil/Engine/Embedded.lean"
DOCUMENT = "Ideil/Core/Document.lean"
REDUCE = "Ideil/UI/Reduce.lean"
PUBLISH = "Ideil/UI/App/Publish.lean"
SAVEDTAB = "Ideil/Core/SavedTab.lean"
KERNEL = "Ideil/UI/EngineBridge/Kernel.lean"
MARKER = ".verdict-plants"
UNITS = ("LeanTests.VerdictOracle.run,LeanTests.VerdictCurrency.run,LeanTests.ProjectSettings.run,"
         "LeanTests.CheckerSource.run,LineEndings.run")

MERGED = ("    | some b => { s with board := b }",
          "    | some b => { s with board := Board.ofRows (s.board.toRows ++ b.toRows) }")

# name -> (what the plant does, [(file, text in the source, text put in its place)])
PLANTS = {
    "none": ("nothing planted: the copy as the checkout is", []),
    "kept": ("the board is read by path alone and merged, never replaced: a tab closed and opened "
             "again keeps what was said of the tab before", [
                 (REPORT, "  | some (u, v) => if u == uid && uid != 0 then some v else none",
                  "  | some (_, v) => if uid != 0 || true then some v else none"),
                 (ENGINE,) + MERGED]),
    "renamed": ("the board is read by the tab alone, whatever its path, and merged: a renamed tab "
                "keeps what was said of its old name", [
                    (REPORT, "  match b.rows[path]? with\n  | some (u, v) => if u == uid && uid != 0 "
                     "then some v else none\n  | none => none",
                     "  let _ := path\n  b.rows.fold (init := none) fun acc _ (u, v) => "
                     "if u == uid && uid != 0 then some v else acc"),
                    (ENGINE,) + MERGED]),
    "trust": ("Stop Trusting leaves the engines of the folder running and asks no tab", [
        (OPS, "    unless ← engineAllowed doc do closeMember br m.key",
         "    unless (← engineAllowed doc) || true do closeMember br m.key"),
        (POLL, "        if needsEngine d && !(← engineAllowed d.doc.path) then",
         "        if needsEngine d && !(← engineAllowed d.doc.path) && false then")]),
    "run": ("the engine's own run number is not read for the shown document", [
        (POLL, "      if loc.runSeen.any (· != st.run) then",
         "      if false && loc.runSeen.any (· != st.run) then")]),
    "hidden-run": ("a hidden tab whose engine began another run keeps its statement", [
        (POLL, "      else if st.run != sd.run then (un newRunWhy, some newRunWhy)",
         "      else if false && st.run != sd.run then (un newRunWhy, some newRunWhy)")]),
    "alias": ("of two tabs of one file, the statement of one is read as the other's", [
        (POLL, "      if sd.uid != d.uid then\n", "      if false && sd.uid != d.uid then\n"),
        (POLL, "      rows := rows.push { path, uid := sd.uid, verdict := v.notFollowed }",
         "      rows := rows.push { path, uid := d.uid, verdict := v.notFollowed }")]),
    "busy": ("the status step writes \"busy\" over the engine's own statement while the engine is "
             "finished and not yet confirmed on this visit", [
                 (POLL, "      if claims || st.busy || !stated then", "      if true then")]),
    "settings": ("the project's settings are never compared", [
        (POLL, "        if now != t then br.sh.settingsChanged.modify (·.push (k, t))",
         "        if false && now != t then br.sh.settingsChanged.modify (·.push (k, t))")]),
    "identity": ("a document's identity is kept for the life of its tab: a link given another "
                 "target is not seen", [
                     (OPS, "  let abs ← Project.absolutize path\n  let k : System.FilePath := "
                      "⟨← docIdentity abs⟩\n  br.sh.keys.modify (·.insert abs.toString k)\n  return k",
                      "  let abs ← Project.absolutize path\n  if let some k := "
                      "(← br.sh.keys.get)[abs.toString]? then return k\n  let k : System.FilePath := "
                      "⟨← docIdentity abs⟩\n  br.sh.keys.modify (·.insert abs.toString k)\n  return k"),
                     (POLL, "      keys := keys.insert abs.toString ⟨← docIdentity abs⟩",
                      "      keys := keys.insert abs.toString (← docKey br d.doc.path)")]),
    "snap": ("a second switch before the first was carried out replaces the kept view state", [
        (OPS, "  if !l0.noEngine && !l0.switchWanted && (poolSharing l0.kind).isSome then",
         "  if !l0.noEngine && (poolSharing l0.kind).isSome then")]),
    "lines": ("a statement is read whatever lines the tab holds", [
        (POLL, "      if !sameLines sd.lines lines then ({ v with engine := some (EngineRun.unread, n) }, "
         "none)\n      else if st.run != sd.run then (un newRunWhy, some newRunWhy)",
         "      if false && !sameLines sd.lines lines then ({ v with engine := some (EngineRun.unread, n) "
         "}, none)\n      else if st.run != sd.run then (un newRunWhy, some newRunWhy)"),
        (POLL, "  let sameText := !claimsText || sameLines loc.sentLines s.buf.lines",
         "  let sameText := !claimsText || sameLines loc.sentLines s.buf.lines || true")]),
    "liveness": ("the hidden engines are not read when the board is made", [
        (POLL, "      let (v, note?, back?) ← liveVerdict m.engine sd single d.buf.lines",
         "      let (v, note?, back?) := (sd.verdict, (none : Option String), (none : Option String))")]),
    "launch": ("the launch opens one tab per spelling of a file", [
        (APP, "    return (← real a) == (← real b)", "    return false && (← real a) == (← real b)")]),
    "no-answer": ("an engine that gives no answer about its inputs changes nothing", [
        (POLL, "      | if let some g := a.guard? then Guard.qualify g noAnswerWhy\n        if front then "
         "loc := { loc with inputsEpoch? := none }\n        continue\n", "      | continue\n")]),
    "front-no-answer": ("the engine in front that gives no answer keeps what it said in its record "
                        "(only a kept engine's statement is taken back)", [
                            (POLL, "      | if let some g := a.guard? then Guard.qualify g noAnswerWhy\n",
                             "      | if let some g := a.guard? then if !a.front then Guard.qualify g "
                             "noAnswerWhy\n")]),
    "front-key": ("the silence of the engine in front is kept by place, not by engine: the engine "
                  "shown next waits for the silent one's question", [
                      (POLL, "  let fk ← frontKey br\n  let guard? ← br.sh.guard.get",
                       "  let fk := \"\"\n  let guard? ← br.sh.guard.get")]),
    "taken-back-row": ("the followed tab says it is being checked while what its engine said was "
                       "taken back", [
                           (POLL, "    else if let some why := takenBack? then .unconfirmed why\n", "")]),
    "not-followed": ("a tab that is not the followed one is published and read as `ready`: a hidden "
                     "tab shows the tick it had", [
                         (POLL, "      rows := rows.push { path, uid := sd.uid, verdict := v.notFollowed }",
                          "      rows := rows.push { path, uid := sd.uid, verdict := v }"),
                         ("Ideil/UI/State/Groups.lean", "  if s.follows d then v else v.notFollowed",
                          "  if s.follows d || true then v else v.notFollowed")]),
    "old-statuses": ("a tab that is shown keeps the declaration statuses of its last visit, they are "
                     "asked for again before its engine's inputs are confirmed, and the gutter draws "
                     "them whatever run they are of: a dash beside a declaration with nothing behind it", [
                         (POLL, "    out := { out with declStatus := some forgotStatuses }\n    runOp br "
                          "(switchOp", "    runOp br (switchOp"),
                         (POLL, "(loc.declWanted && (busy || confirmedNow))", "loc.declWanted"),
                         (CHROME, "    if !(s.verdictOf s.cur).confirmsStatuses (s.cur.declStatus.bind (·.run?)) "
                          "then none\n", "    pure ()\n")]),
    "hashed": ("the settings are told apart by time and size alone, not by their text", [
        (CONFIG, "    h := mixHash h f.text", "    h := mixHash h 5")]),
    "dependencies": ("only the four files of the workspace's own folder are a project's settings", [
        (SETUP, "  for i in [0:settingsPackageCap] do\n    let some d := dirs[i]? | break",
         "  for i in [0:1] do\n    let some d := dirs[i]? | break")]),
    "restart-lookup": ("Restart Engine restarts the worker with the answer of Lake it had", [
        (OPS, "restartAt := some now, relookup := true }", "restartAt := some now, relookup := false }")]),
    "visit": ("a mark beside a declaration is drawn from statuses of an earlier visit, or of an "
              "engine that has confirmed nothing since its tab was shown", [
                  (CHROME, "    if !(s.verdictOf s.cur).confirmsStatuses (s.cur.declStatus.bind (·.run?)) "
                   "then none\n", "    pure ()\n")]),
    "visit-kept": ("the confirmation of a visit outlives a stopped engine, an engine whose word was "
                   "taken back and Stop Trusting", [
                       (REPORT, "      | some _, _ => none }", "      | some _, _ => v.confirmed }")]),
    "accept-without-count": ("the re-check's exit 0 is an acceptance without con-leche's verdict "
                             "line", [
                                 (VERIFY, "    | none => { base with reason := \"con-leche exited 0 "
                                  "without its verdict line\" }",
                                  "    | none => { base with outcome := .accepted }"),
                                 (VERIFY, "      if n ≥ records then { base with outcome := .accepted, "
                                  "accepted := n }", "      if true then { base with outcome := "
                                  ".accepted, accepted := n }")]),
    "short-count": ("the re-check's count is not held against the records written", [
        (VERIFY, "      if n ≥ records then { base with outcome := .accepted, accepted := n }",
         "      if n ≥ 0 then { base with outcome := .accepted, accepted := n }")]),
    "no-answer-rejects": ("con-leche's exit 3 (no answer) is read as a rejection", [
        (VERIFY, "  | some 3 => { base with outcome := .noAnswer, reason := parseReason 3 out err }",
         "  | some 3 => { base with outcome := .rejected, reason := parseReason 3 out err }")]),
    "no-answer-accepts": ("con-leche's exit 3 (no answer) is read as an acceptance", [
        (VERIFY, "  | some 3 => { base with outcome := .noAnswer, reason := parseReason 3 out err }",
         "  | some 3 => { base with outcome := .accepted, reason := parseReason 3 out err }")]),
    "setup-stamp": ("Lake's cached answers and the project record are kept under the settings' "
                    "times and sizes alone, not their text", [
                        (SETUP, "def stampOf (root : System.FilePath) : IO (Array SettingsFile) :=\n"
                         "  return (← settingsScan root).files",
                         "def stampOf (root : System.FilePath) : IO (Array SettingsFile) :=\n"
                         "  return (← settingsScan root).files.map ({ · with text := 0 })")]),
    "reload-same-text": ("a hidden tab reloaded with the text its engine holds keeps the re-check's "
                         "verdict of the generation before", [
                             (POLL, "    let text := textOf d.buf d.doc.finalNewline\n    let some sn "
                              ":= m.state.snap | continue",
                              "    let text := textOf d.buf d.doc.finalNewline\n    if text == "
                              "m.state.text then\n      br.sh.pool.modify (·.modifyState k fun st => "
                              "{ st with gen := some d.editGen })\n      continue\n    let some sn "
                              ":= m.state.snap | continue")]),
    "unreadable-kept": ("a reload that cannot read the file leaves the tab as it was: the tick stays", [
        (FILES, "          { st with docs := st.docs.set! i "
                "((RunDisk.failedDoc d now why).withText d.buf) })\n",
         "          st)\n")]),
    "unjudged-gutter": ("a declaration holding an item con-leche does not judge (an `unsafe` constant) "
                        "gets the tick beside it when the rest of the file was accepted", [
                            (DOC, "    else if !x.unjudged.isEmpty then .notJudged\n", "")]),
    "unjudged-tab": ("a file with items con-leche does not judge shows the double tick on its tab "
                     "when what it judged was accepted", [
                         (TABCHECK, "  .partlyJudged decls items\n",
                          "  let _ := items\n  .passed s!\"con-leche ({decls})\"\n")]),
    "unjudged-syntax-only": ("the examples of a file are found from what was written only, not from "
                             "what Lean elaborated: an `example` under `#guard_msgs in` or from a "
                             "macro leaves the double tick on its tab", [
                                 (STATUS, "  let found' := found.examples.flatMap "
                                  "(declsOfStx text · at?)",
                                  "  let found' : Array RawDecl := #[]")]),
    "unseen-any-root": ("a command's tree whose root is another command's counts as the command's "
                        "own record: a command Lean kept no record of is seen", [
                            (STATUS, "      if ci.stx.getKind == cmd.getKind && "
                                     "firstTokenPos? ci.stx == at? && at?.isSome then",
                             "      if true then")]),
    "unjudged-dropped": ("the bridge drops what the export left out: an acceptance with items not "
                         "judged reads as an acceptance of the whole file", [
                             (BRIDGE, "    if v.unjudged.isEmpty then .accepted",
                              "    if v.unjudged.isEmpty || true then .accepted")]),
    "toolchain-names": ("the engine takes a module whose name begins with a toolchain library's name "
                        "(Lean, Std, LeanSearchClient) for the toolchain's: a project's own module "
                        "of such a name is not an input of the check", [
                            (EMBEDDED, "    let m := header.moduleNames[i]\n",
                             "    let m := header.moduleNames[i]\n"
                             "    if [`Init, `Std, `Lean, `Lake, `LeanSearchClient].contains m.getRoot then "
                             "continue\n")]),
    "toolchain-names-looked-for": ("a header whose imports did not load lists what it looked for "
                                   "without a module whose name begins with a toolchain library's "
                                   "name: the build of a project's own module of such a name goes "
                                   "unseen", [
                                       (EMBEDDED, "  for m in named do\n",
                                        "  for m in named.filter (fun m =>\n"
                                        "      ![`Init, `Std, `Lean, `Lake, `LeanSearchClient].contains "
                                        "m.getRoot) do\n")]),
    "inputs-gap-dropped": ("the engine answers about a list of inputs it knows is not complete as "
                           "a full one: a header it did not read gets the double tick", [
                               (EMBEDDED, "  if let some why := base.gap? then return .incomplete "
                                "why\n", "")]),
    "olean-only": ("the engine watches only the .olean of an import: a private part rebuilt outside "
                   "the editor, with the .olean kept, leaves the double tick", [
                       (EMBEDDED, "    #[olean, OLeanLevel.server.adjustFileName olean, "
                        "OLeanLevel.private.adjustFileName olean,\n      olean.withExtension "
                        "\"ir.sig\", olean.withExtension \"ir\"]", "    #[olean]")]),
    "cache-record-dropped": ("the engine lists the files of a module from Lake's artifact cache "
                             "without Lake's record of its build: a new build that names other "
                             "files in the cache leaves the double tick", [
                                 (EMBEDDED, "      for part in a.toArrays.flatten ++ record?.toArray do\n",
                                  "      for part in a.toArrays.flatten do\n")]),
    "lists-nothing-ready": ("the bridge reads one of IDEiL's own engines that lists nothing for a "
                            "check it states finished as confirmed: the double tick stands on "
                            "inputs nothing watches", [
                                (POLL, "          let gap? := if loc.kind == .external then none "
                                 "else some noListWhy",
                                 "          let gap? : Option String := none")]),
    "settings-gap": ("the settings scan does not say what it left unread: a lakefile over the cap "
                     "of one file is compared by its time and size alone, with the double tick", [
                         (SETUP, "  return { files := out, gap? }", "  return { files := out }")]),
    "uncovered-ready": ("the bridge reads an engine's answer that it could not list every input as "
                        "a full one: the double tick stands on inputs nothing watches", [
                            (POLL, "      | .incomplete why => loc := { loc with inputsEpoch? := some "
                             "a.epoch, inputsGap? := some why }",
                             "      | .incomplete _ => loc := { loc with inputsEpoch? := some a.epoch, "
                             "inputsGap? := none }")]),
    "lone-cr-clean": ("a read of a file with a carriage return that no line feed follows forgets that "
                      "Lean reads it as another text: the double tick stands on a file whose text "
                      "is not the one that was checked", [
                          (DOC, "  let differs := !t.file.saved.baseline.inputAgrees t.file.current\n",
                           "  let differs := !t.file.saved.baseline.inputAgrees t.file.current && false\n")]),
    "lone-cr-checked": ("the rule of the checked file forgets that Lean reads the file as another text "
                        "than the one shown", [
                            (DOC, "!d.doc.dirty && !d.doc.leanDiffers && d.doc.loadError.isNone",
                             "!d.doc.dirty && d.doc.loadError.isNone")]),
    "cr-kept-saved-clean": ("a save that keeps a lone carriage return makes the file count as the text "
                            "that was checked", [
                                (PUBLISH, "leanDiffers := !saved.baseline.inputAgrees t.file.current }",
                                 "leanDiffers := false }")]),
    "renamed-acknowledged": ("a rename carries the acknowledged image to the new path: a mark can stand "
                             "on a file that nobody read there", [
                                 (SAVEDTAB, "{ t with key, pending := none, failed := true }",
                                  "{ t with key, pending := none }")]),
    "eol-change-clean": ("a conversion to the saved preference declares the tab clean even "
                         "when it changed some physical boundaries", [
                             (EOL, "  State.changeEnds d ⟨0, x.separators.size, tags, x.finalNewline, crlf⟩",
                              "  let t := State.changeEnds d ⟨0, x.separators.size, tags, x.finalNewline, crlf⟩\n"
                              "  { t with doc := { t.doc with dirty := t.doc.dirty && crlf != d.doc.savedCrlf } }")]),
    "final-newline-clean": ("the rule of the unsaved mark forgets the final newline: a recovery copy "
                            "without the final newline of its file, restored and undone, leaves a clean "
                            "tab whose text has no final newline over a file that has one, and the "
                            "double tick stands on a text that is not the saved file's", [
                                (DOCUMENT, "  linesDiffer || d.finalNewline != d.savedFinalNewline || ",
                                 "  linesDiffer || ")]),
    "final-newline-same-version": ("a change of the final newline alone keeps the version tag of the "
                                   "text: what the engine said of the text with the old final newline "
                                   "is read as said of the new one", [
                                       (REDUCE, "  | some c => changeEnds d c\n",
                                        "  | some c => { changeEnds d c with editGen := d.editGen }\n")]),
    "recheck-while-dirty": ("the re-check of the saved file starts for a tab with unsaved changes: the "
                            "engine is asked about a text that is not the file's", [
                                (KERNEL, "  if !owed || !saved || !ready then .wait\n",
                                 "  if !owed || !ready then .wait\n")]),
    "verify-current-run": ("the engine's re-check judges its current run whatever it is: an incremental "
                           "run kept the result a command had in the run before, and the verdict is "
                           "not of a fresh elaboration of the saved text", [
                               (EMBEDDED, "    if (← freshGen.get) == some d.gen && d.dmeta.text.source == text && r.done &&\n",
                                "    if r.done &&\n")]),
    "side-run-keeps-commands": ("the fresh elaboration beside the current run starts from the current "
                                "run's snapshot as it is, not cut back to its header: it takes the "
                                "commands' earlier results", [
                                    (EMBEDDED, "  let old := Language.Lean.truncateToHeader d.snap\n",
                                     "  let old := d.snap\n")]),
    "superseded-counts": ("a re-check that a later one superseded gives its verdict anyway: an "
                          "elaboration cancelled part way, or of a text no longer to check, decides", [
                              (EMBEDDED, "      if (← sideTicket.get) != ticket then return some superseded\n      if let some ds",
                               "      if false then return some superseded\n      if let some ds"),
                              (EMBEDDED, "      let v ← judgeDoc st d checker timeoutMs\n      if (← sideTicket.get) != ticket then return some superseded\n",
                               "      let v ← judgeDoc st d checker timeoutMs\n")]),
    "processor-read-late": ("a queued run reads the engine's processor when it starts, behind an "
                            "import, not when it is queued: an open or a restart queued after it "
                            "takes its snapshots into the new processor", [
                                (EMBEDDED, "      let snap ← proc.run dm.mkInputContext cut call\n",
                                 "      let snap ← (← st.processor.get).run dm.mkInputContext cut call\n")]),
    "reload-incremental": ("a file loaded again from the disk while its tab was hidden goes to its "
                           "engine as an incremental update (while hidden, or when the tab is shown "
                           "again): its marks come from a run that took results from the text before", [
                               (OPS,
                                "          if clean then m.engine.refresh version text else m.engine.update version text\n",
                                "          m.engine.update version text\n"),
                               (POLL, "      if fresh then e.refresh v text else e.update v text\n",
                                "      e.update v text\n")]),
    "incremental-gutter": ("the bridge applies the fresh verdict to the incremental declarations", [
        (POLL, "    if let some ds := checked.bind (·.2.statuses?) then",
         "    if let some ds := checked.bind (·.2.statuses?) |>.filter (fun _ => false) then")]),
    "audit-current-run": ("the audit reads the incremental declarations", [
        (EMBEDDED, "        return (← auditOf st d).map (·, errors)",
         "        let _ := errors\n        auditDecls st")]),
}


# plant -> the suite that catches it besides the stub units, a command run in the copy whose
# `FAIL` lines count as failed checks (a plant in the engine: no stand-in engine runs that code)
LOOKUP_LANE = ["bash", "-c", "source scripts/env.sh && lake build ideil-engine ideil-engine-lib "
               "ideil-engine-rt >/dev/null && ENGINE_LANE=lookup bash tests/engine/run.sh"]
FRESH_UNIT = ["bash", "-c", "source scripts/env.sh && lake build ideil-engine-test >/dev/null && "
              "IDEIL_TEST_UNITS=freshCheckTests,supersededCheckTests,queuedSwitchTests,"
              "queuedRestartTests .lake/build/bin/ideil-engine-test"]
# the terminal test of a file reloaded through a hard link, with the real engine and Lake
RELOAD_PTY = ["bash", "-c", "source scripts/env.sh && lake build ideil ideil-engine >/dev/null && "
              "python3 -m unittest discover -s tests/pty -p test_verdict_ground.py -k "
              "test_file_reloaded_through_a_hard_link 2>&1"]
LANES = {
    "incremental-gutter": [*RELOAD_PTY[:2], RELOAD_PTY[2].replace(
        "test_file_reloaded_through_a_hard_link", "test_checked_declaration_belongs_to_the_saved_run")],
    "reload-incremental": RELOAD_PTY,
    "verify-current-run": FRESH_UNIT,
    "side-run-keeps-commands": FRESH_UNIT,
    "superseded-counts": FRESH_UNIT,
    "processor-read-late": FRESH_UNIT,
    "audit-current-run": FRESH_UNIT,
    "unjudged-syntax-only": ["bash", "tests/kernel/run.sh"],
    "unseen-any-root": ["bash", "tests/kernel/run.sh"],
    "toolchain-names": LOOKUP_LANE,
    "toolchain-names-looked-for": LOOKUP_LANE,
    "inputs-gap-dropped": LOOKUP_LANE,
    "olean-only": LOOKUP_LANE,
    "cache-record-dropped": LOOKUP_LANE,
}


def fail(msg, code=1):
    """Print `msg` and exit with `code`."""
    print("verdict-plants: " + msg, file=sys.stderr)
    sys.exit(code)


def tracked():
    """The files git tracks in this checkout."""
    out = subprocess.run(["git", "-C", ROOT, "ls-files", "-z"], capture_output=True, check=True).stdout
    return [f for f in out.decode().split("\0") if f]


def make_copy(scratch):
    """The scratch copy: made when `scratch` does not exist, reused when it holds the marker, refused
    otherwise. The tracked files are copied, `.lake` cloned (`cp -c -R`), and the
    folder a worktree links (`tests/harness/node_modules`) linked to this checkout's."""
    if os.path.exists(scratch):
        if not os.path.isfile(os.path.join(scratch, MARKER)):
            fail("%s exists and was not made by this tool" % scratch, 2)
        return
    os.makedirs(scratch)
    open(os.path.join(scratch, MARKER), "w").close()
    for rel in tracked():
        src, dst = os.path.join(ROOT, rel), os.path.join(scratch, rel)
        if not os.path.isfile(src) or os.path.islink(src):
            continue
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy2(src, dst)
    subprocess.run(["cp", "-c", "-R", os.path.join(ROOT, ".lake"), os.path.join(scratch, ".lake")],
                   check=True)
    for rel in ("tests/harness/node_modules",):
        src = os.path.join(ROOT, rel)
        if os.path.exists(src):
            os.makedirs(os.path.dirname(os.path.join(scratch, rel)), exist_ok=True)
            os.symlink(os.path.realpath(src), os.path.join(scratch, rel))


def plant(scratch, name):
    """Bring the copy up to this checkout (every tracked file whose bytes differ is copied again, so
    the plant before is undone and a test added since the copy was made is there), then apply
    plant `name`; a text that is not in the source exactly once ends the run (the plant no longer
    fits the code)."""
    for rel in tracked():
        src, dst = os.path.join(ROOT, rel), os.path.join(scratch, rel)
        if not os.path.isfile(src) or os.path.islink(src):
            continue
        data = open(src, "rb").read()
        if not os.path.isfile(dst) or open(dst, "rb").read() != data:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            open(dst, "wb").write(data)
    for rel, old, new in PLANTS[name][1]:
        path = os.path.join(scratch, rel)
        text = open(path, encoding="utf-8").read()
        if text.count(old) != 1:
            fail("plant %s: its text is %d times in %s: %r" % (name, text.count(old), rel, old[:70]))
        open(path, "w", encoding="utf-8").write(text.replace(old, new))


def check():
    """Whether every plant still fits the source: each of its texts is in its file exactly once.
    Prints the ones that do not; the number of them."""
    bad = 0
    for name, (_, subs) in PLANTS.items():
        for rel, old, _ in subs:
            n = open(os.path.join(ROOT, rel), encoding="utf-8").read().count(old)
            if n != 1:
                bad += 1
                print("verdict-plants: plant %s: its text is %d times in %s: %r"
                      % (name, n, rel, old[:70]))
    return bad


def run_plant(scratch, name, lake, pty, env):
    """Plant `name`, build the copy and run the checks; (failed checks: the stub units' and those of
    the plant's suite in `LANES`, every such suite for `none`; failed terminal tests; whether the
    build passed). The log is `<scratch>/plant-<name>.log`."""
    plant(scratch, name)
    log = os.path.join(scratch, "plant-%s.log" % name)
    targets = ["ideil-gui-test"] + (["ideil", "ideil-engine", "ideil-engine-hooks"] if pty else [])
    with open(log, "w") as out:
        builds = [[lake, "build"] + targets] + ([[lake, "build"]] if pty else [])
        for cmd in builds:
            b = subprocess.run(cmd, cwd=scratch, stdout=out, stderr=subprocess.STDOUT,
                               env=dict(env, LEAN_NUM_THREADS="8"))
            if b.returncode != 0:
                return 0, [], False
        e = dict(env, IDEIL_ORACLE_SEEDS="11", IDEIL_ORACLE_STEPS="30", IDEIL_TEST_UNITS=UNITS)
        r = subprocess.run([os.path.join(scratch, ".lake", "build", "bin", "ideil-gui-test")],
                           cwd=scratch, capture_output=True, text=True, env=e, timeout=3000)
        out.write(r.stdout + r.stderr)
        stub = len(re.findall(r"^FAIL", r.stdout + "\n" + r.stderr, re.M))
        # every suite once for `none` (several plants name the same one)
        lanes = [] if name != "none" else [list(c) for c in dict.fromkeys(map(tuple, LANES.values()))]
        if name in LANES:
            lanes = [LANES[name]]
        for cmd in lanes:
            ln = subprocess.run(cmd, cwd=scratch, capture_output=True, text=True, env=env,
                                timeout=3000)
            out.write(ln.stdout + ln.stderr)
            stub += len(re.findall(r"^FAIL", ln.stdout, re.M)) or (1 if ln.returncode else 0)
        tests = []
        if pty:
            t = subprocess.run([sys.executable, "-m", "unittest", "discover", "-s", "tests/pty", "-p",
                                "test_verdict_ground.py"], cwd=scratch, capture_output=True, text=True,
                               env=env, timeout=3000)
            out.write(t.stdout + t.stderr)
            tests = re.findall(r"^(?:FAIL|ERROR): (\S+)", t.stderr, re.M)
    return stub, tests, True


def main(argv):
    """`list`, `check`, or `run <scratch> [--pty] [<plant> ...]` (the module docstring)."""
    if argv == ["list"]:
        for name, (what, _) in PLANTS.items():
            print("%-16s %s" % (name, what))
        return 0
    if argv == ["check"]:
        bad = check()
        print("verdict-plants: %d plants, %d that no longer fit the source" % (len(PLANTS), bad))
        return 1 if bad else 0
    if len(argv) < 2 or argv[0] != "run":
        fail(__doc__.strip().split("\n\n")[2], 2)
    scratch = os.path.abspath(argv[1])
    pty = "--pty" in argv[2:]
    names = [a for a in argv[2:] if a != "--pty"] or list(PLANTS)
    for n in names:
        if n not in PLANTS:
            fail("no plant named %s (list shows them)" % n, 2)
    tc = home_isolate.toolchain_dir()
    if tc is None:
        fail("the toolchain of lean-toolchain is not installed")
    lake = os.path.join(tc, "bin", "lake")
    make_copy(scratch)
    # the builds and the tests run under a scratch home, the toolchain's own lake called by its path
    home_isolate.isolate()
    env = dict(os.environ)
    bad = False
    with open(os.path.join(scratch, "plants-summary.txt"), "a") as summary:
        for name in names:
            stub, tests, built = run_plant(scratch, name, lake, pty, env)
            caught = stub > 0
            ok = built and (caught == (name != "none")) and not (name == "none" and tests)
            bad = bad or not ok
            line = "%s: %s%d checks failed%s%s" % (
                name, "" if built else "BUILD FAILED; ", stub,
                ("; terminal tests failed: " + (" ".join(tests) or "none")) if pty else "",
                "" if ok else "   <-- NOT AS EXPECTED")
            print(line, flush=True)
            summary.write(line + "\n")
    plant(scratch, "none")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
