/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.EngineBridge
import LeanTests.Support.Check

/-!
# What the status line says while an engine starts

The engine guard finds a line that runs `#eval` or `#cad`, also after `… in` and glued to the
words around it. A supervised engine
that is slow to start says what is happening: Lake's lookup of the file is
still running, or took longer than its limit (with the way to try again), or the worker has not
answered yet. A macOS permission prompt is named only with evidence for it: a worker that has
used no CPU since it started.
-/

namespace LeanTests.EngineStartMessages

open LeanTests.Support (Check)
open Ideil.UI Ideil.Engine

/-- The checks (see the module docstring). -/
def run (check : Check) : IO Unit := do
  check "engine guard: #eval and #cad are found at the start of a line and after `… in`, not in \
      a comment or in another word"
    (EngineBridge.lineHasCad "set_option cad.timeout 60000 in #cad part" &&
      EngineBridge.lineHasCad "  #cad block (vec 0 0 0) (vec 1 1 1)" &&
      EngineBridge.lineHasEval "open Nat in #eval 1" && EngineBridge.lineHasEval "#eval! 1" &&
      !EngineBridge.lineHasCad "-- set_option cad.timeout 1 in #cad part" &&
      !EngineBridge.lineHasCad "#check cad" && !EngineBridge.lineHasEval "#check evaluate" &&
      !EngineBridge.lineHasEval "def x := 1") ""
  check "engine guard: #eval and #cad are found glued to their neighbours, and after a string, a \
      block comment or a token that holds --"
    (EngineBridge.lineHasCad "#cad@part" && EngineBridge.lineHasCad "#cad«my part»" &&
      EngineBridge.lineHasCad "set_option maxRecDepth 600 in#cad part" &&
      EngineBridge.lineHasEval "open Nat in#eval 1 + 1" &&
      EngineBridge.lineHasCad "/- note -/#cad part" &&
      EngineBridge.lineHasCad "#check \"a--b\" #cad part" &&
      EngineBridge.lineHasEval "#check \"--\" #eval 7" &&
      EngineBridge.lineHasCad "/- a -- b -/ #cad part" &&
      EngineBridge.lineHasEval "#check «x--y» #eval 7" &&
      EngineBridge.lineHasCad "#check «x--y» #cad part" &&
      EngineBridge.lineHasEval "--\" #eval 7" && EngineBridge.lineHasCad "--\" #cad part" &&
      EngineBridge.lineHasEval "#check 1 <-- 2 #eval 7" &&
      EngineBridge.lineHasEval "#check x-- #eval 8" &&
      EngineBridge.lineHasCad "#check 1 <-- 2 #cad part" &&
      !EngineBridge.lineHasCad "#check part -- #cad part" &&
      !EngineBridge.lineHasEval "#guard_msgs in #check 1") ""
  let w := Ideil.Project.lookupTimeoutMessage 30000
  check "engine start: a lookup over its limit says so, with the limit, and no permission prompt"
    (w == "Lake's lookup of this file (lake setup-file) took longer than its 30 s limit" &&
      Ideil.Project.isLookupTimeout w && !Ideil.Project.isLookupTimeout "imports not built") w
  let m := EngineBridge.projectWarningMessage w "Ctrl-R"
  check "engine start: the timeout's message offers the retry"
    (m == s!"project: {w}; Restart Engine (Ctrl-R) looks it up again" &&
      EngineBridge.projectWarningMessage "imports not built" "Ctrl-R" ==
        "project: imports not built") m
  let l := EngineBridge.lookupWaitMessage 10000
  check "engine start: a lookup still running past 10 s says that, not a permission prompt"
    (l == "Engine: still starting: Lake's lookup of this file (lake setup-file) has taken more \
       than 10 s" && !((l.splitOn "permission").length > 1) &&
     !((EngineBridge.lookupWaitNote.splitOn "permission").length > 1)) l
  check "engine start: a worker that used no CPU is idle (evidence of a waiting prompt); one \
      that worked is not"
    (Supervised.idleSince 40 400 && Supervised.idleSince 300 20000 &&
      !Supervised.idleSince 3000 10000 && !Supervised.idleSince 600 4000) ""
  check "engine start: only the idle worker's note names the permission prompt"
    (((Supervised.stalledNote.splitOn "permission").length > 1) &&
      !((Supervised.slowStartNote.splitOn "permission").length > 1) &&
      !((Supervised.noAnswerNote.splitOn "permission").length > 1)) ""

end LeanTests.EngineStartMessages
