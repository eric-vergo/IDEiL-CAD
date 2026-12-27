/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FreshImports

/-!
# Computations that go on after a check

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--left-running`).
Nothing stops a computation of leancad. It goes on in the process of the engine after the wait of
its `#cad` command, and when the command is gone. So does a loop of an `#eval`. The checks hold what
IDEiL does then (`docs/design/cad-command.md`, "Cost"):

1. **The engines** (`engines`) check the rest of the file, and tell if the present text still has
   the command (`Engine.EngineStatus.computing`).
2. **Typing** (`typed`): text is typed while the solids are computed. A computation goes on for the
   command of the present text, and its number comes when this command is elaborated again. It is
   not computed two times.
3. **Nobody types** (`itself`): the number comes by itself when the computation has ended, and until
   then the message says that the solid is still being measured. After an edit only the number of
   the new text comes.
   So does the label of a number when Lean's check of its recipe takes longer than the command waits
   (`confirmed`).
4. **The end of a command** (`gone`, `untrusted`): an edit, a restart, another import, another file
   and the end of trust, while a command waits for a computation that another one started. No number
   of the text, the import or the document before is shown.
5. **The engine program** (`program`) gives its answer and ends.

To whom a computation belongs, for each order of events, is tested in
`tests/fixtures/cad/MeasureCache.lean`. The watchdog of the supervised engine, and what the editor
says, have tests of their own (`stuckDecide` in `LeanTests/Engine.lean`,
`tests/pty/test_crash.py`). The checks with an embedded engine run in processes of their own
(`LeanTests.Support.runParts`).
-/

namespace LeanTests.LeftRunning

open Ideil.Engine Ideil.Project
open LeanTests.DocumentIdentity (mentions settled trusting withEngine)
open LeanTests.FreshImports (eachFolder heightOf said sceneOf volumes withSession)
open LeanTests.Support (Check runParts waitCheck waitUntil withTempDir)

/-- What the warning of a `#cad` command says that did not wait for its solid to the end. -/
def notFinished : String := "leancad has not finished this solid after 100 ms"

/-- A file whose first solid takes seconds, and its command does not wait for it: the height is the
greatest common divisor of two numbers with millions of digits. `solid` false leaves the command
out. The volume of the second solid is 1. -/
def late (solid : Bool := true) (below : String := "") : String :=
  "import CadView\nopen LeanKernel Solid\n" ++
    "def late (n : Nat) : Nat := Nat.gcd (n * 3 ^ 50000000) (n * 5 ^ 34000000)\n" ++
    (if solid then "set_option cad.timeout 100 in\n" ++
      "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (late 4 : Rat)))\n" else "") ++
    s!"#cad block (vec 0 0 0) (vec 1 1 1)\n{below}"

/-- Both engines, while the first solid of `late` is computed: after the file is opened, with text
typed below, after a restart, and when the command is deleted. -/
def engines (check : Check) : IO Unit := eachFolder fun kind make tmp => do
  let file := tmp / "Late.lean"
  IO.FS.writeFile file late
  withEngine make file fun eng _ => do
    let computing : IO Computing := return (← eng.status).computing
    let shows (what : String) (solid : Bool) (want : Computing) : IO Unit := do
      let ms ← settled eng
      -- (Lean lets the last command go shortly after the file is checked)
      waitUntil (return (← computing) == want) 5000
      let now ← computing
      check s!"{kind}: {what}"
        (now == want && volumes ms == ["1"] && mentions ms notFinished == solid)
        s!"{repr now} {ms}"
    eng.openDoc file late
    shows "the file is checked while leancad computes a solid of its text" true { present := 1 }
    eng.update 1 (late (below := "-- typed\n"))
    shows "text is typed below: the solid is still one of the present text" true { present := 1 }
    eng.restart
    -- (a restart ends the process of the supervised engine's worker, and not the editor's own)
    let past := if kind == "embedded" then 1 else 0
    shows "a restart: the solid is computed again" true { present := 1, past }
    eng.update 2 (late (solid := false))
    shows "the command is deleted: no text has the solid any more" false { past := past + 1 }
    waitCheck check s!"{kind}: the status tells when the computations have ended"
      (return !(← computing).any) 240000

/-! ## Typing while a solid is computed -/

/-- A file with `body`. In it, `slow n` is the number `n`, and takes fifteen seconds of the clock
and no processor time. -/
def lasting (body : String) : String :=
  "import CadView\nopen LeanKernel Solid\n" ++
    s!"def slow (n : Nat) : Nat := dbgSleep 15000 fun _ => n\n{body}"

/-- The command of a solid that takes fifteen seconds. Its volume is `6 * n`. The command waits
`wait` milliseconds for it: 100, or 8000, which is enough to show a number that is there and not
enough to compute it, or 60000. -/
def solid (n : String) (wait : Nat) : String :=
  s!"set_option cad.timeout {wait} in\n" ++
    s!"#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (slow {n} : Rat)))\n"

/-- The command of a block with the volume 1. -/
def cube : String := "#cad block (vec 0 0 0) (vec 1 1 1)\n"

/-- A command that takes `ms` milliseconds. -/
def rest (ms : Nat) : String := s!"#eval IO.sleep {ms}\n"

/-- An engine with the file `Late.lean`, whose text the checks change. -/
structure Desk where
  /-- The kind of the engine. -/
  kind : String
  /-- The engine. -/
  eng : Engine
  /-- The file. -/
  file : System.FilePath
  /-- The session of the CAD view, when it is open beside this engine. -/
  view? : Option CadWorker.Session
  /-- Gives the engine, and the CAD view, the next text. -/
  hand : String → IO Unit

/-- The number of the messages that say that a command did not wait for its solid to the end. -/
def unfinished (ms : Array String) : Nat :=
  ms.countP (·.startsWith "leancad has not finished this solid")

namespace Desk

variable (d : Desk) (check : Check)

/-- The computations that run. -/
def computing : IO Computing := return (← d.eng.status).computing

/-- Checks the file once the engine is idle: the volumes that it shows as exact, the number `late`
of the commands that did not wait for their solid to the end, and the number of the computations
that run, `present` for the text and `past` for commands that no text has any more. -/
def shows (what : String) (exact : List String) (late present : Nat) (past : Nat := 0) :
    IO Unit := do
  let ms ← settled d.eng
  -- (Lean lets a command go shortly after the file is checked)
  waitUntil (return (← d.computing) == { present, past }) 3000
  let now ← d.computing
  check s!"{d.kind}: {what}"
    (volumes ms == exact && unfinished ms == late && now == { present, past }) s!"{repr now} {ms}"

/-- The solid is computed for the import of now. Then `import'` gives the engine another import and
the text that it gets: `text top`, which has `top` above the solid. The solid is computed again for
the new import: when the older computation has ended, the text has no number yet, and a computation
runs for it. A command that joined the older computation would have the number then. -/
def anew (what : String) (import' : String → IO Unit) (text : String → String) : IO Unit := do
  -- (a solid takes fifteen seconds; that of the new import begins after the import and `rest`)
  let older ← IO.asTask (prio := .dedicated) (waitUntil (return false) 16000)
  import' (text (rest 4000))
  discard <| settled d.eng
  discard <| IO.wait older
  d.hand (text "")
  d.shows check what [] 1 1

/-- Waits until the command at the line `line` (from 0) waits for a computation. It is the only one
for the text. -/
def waits (what : String) (line : Nat) : IO Unit := do
  waitUntil (return (← d.eng.status).progressLine == some line) 30000
  waitUntil (return (← d.computing).present == 1) 3000
  let st ← d.eng.status
  check s!"{d.kind}: {what}"
    (st.busy && st.progressLine == some line && st.computing.present == 1)
    s!"{st.busy} {st.progressLine} {repr st.computing}"

/-- Waits until no computation runs. -/
def ended : IO Unit :=
  waitCheck check s!"{d.kind}: the computations end" (return !(← d.computing).any) 60000

end Desk

/-- `act` in both engines with `Late.lean`, whose first text is `text`. The CAD view is open beside
the engine `beside`. -/
def eachDesk (beside text : String) (act : Desk → IO Unit) : IO Unit :=
  eachFolder fun kind make tmp => do
    let file := tmp / "Late.lean"
    IO.FS.writeFile file text
    let at' (view? : Option CadWorker.Session) : IO Unit := withEngine make file fun eng _ => do
      let version ← IO.mkRef 0
      let hand (text : String) : IO Unit := do
        let v ← version.modifyGet fun v => (v + 1, v + 1)
        eng.update v text
        if let some s := view? then s.update v text none
      eng.openDoc file text
      act { kind, eng, file, view?, hand }
    if kind == beside then withSession tmp file text fun s => at' (some s) else at' none

/-- Text is typed below the solids, between them and above them while they are computed. -/
def typed (check : Check) : IO Unit := do
  let one (wait : Nat) (below blank : String := "") (twice : Bool := true) : String :=
    lasting <| solid "4" wait ++ below ++ cube ++ solid "5" wait ++ blank ++ "\n" ++ cube ++
      solid "6" wait ++ "def between : Nat := 1\n" ++ (if twice then solid "6" wait else "")
  let two (size : Nat) (wait : Nat) (pause : Nat := 1) (last : String := "") : String :=
    lasting <| s!"def size : Nat := {size}\n" ++ solid "size" wait ++
      rest pause ++ solid "10" wait ++ last
  eachDesk "supervised" (one 100) fun d => do
    let run := (← d.eng.status).run
    -- (the CAD view computes its scene in its own worker)
    let scene ← IO.asTask (prio := .dedicated) (d.view?.mapM fun s => discard <| sceneOf s)
    d.shows check "four commands ask for three solids" ["1", "1"] 4 3
    let below := "def typed : Nat := 1\n"
    for t in ["d\n", "def\n", below] do d.hand (one 100 t)
    d.shows check "typed directly below a solid" ["1", "1"] 4 3
    for blank in ["-- a", "-- b"] do
      d.hand (one 100 below blank)
      d.shows check s!"the empty line below a solid is `{blank}` now" ["1", "1"] 4 3
    d.hand (one 100 below "-- b" false)
    d.shows check "a solid is there twice, and the lower one goes" ["1", "1"] 3 3
    d.ended check
    d.hand (one 8000 below "-- b" false)
    d.shows check "each number is there when its command is elaborated again"
      ["24", "1", "30", "1", "36"] 0 0
    if let some s := d.view? then
      discard <| IO.wait scene
      let last ← sceneOf s
      check "view: it shows the first solid of the last text" ((heightOf last).toOption == some 4)
        (said last)
    d.hand (two 7 100)
    d.shows check "a second text" [] 2 2
    discard <| d.eng.evalScratch (solid "9" 100)
    d.shows check "a solid of the scratchpad belongs to no text" [] 2 2 1
    -- the solid 10 has no command of the text as long as the command above it runs
    d.hand (two 8 100 (pause := 4000) (last := solid "9" 100))
    waitUntil (return (← d.computing) == { present := 1, past := 3 }) 3000
    let paused ← d.computing
    d.shows check "an edit above, and the command of the scratchpad in the text" [] 3 3 1
    check s!"{d.kind}: a slow command above a solid was elaborated again before it"
      (paused == { present := 1, past := 3 }) s!"{repr paused}"
    d.ended check
    d.hand (two 8 8000 (last := solid "9" 8000))
    d.shows check "the numbers are those of the present text" ["48", "60", "54"] 0 0
    d.hand (two 7 8000)
    d.shows check "the edit is undone: the number of the first text is there" ["42", "60"] 0 0
    check s!"{d.kind}: the engine was not started again" ((← d.eng.status).run == run) ""

/-- What the message says as long as the number comes by itself. -/
def comes : String := "it is still being measured, and its number appears here by itself"

/-- Reads the messages all the time until they have `n` volumes, and no command stopped waiting. It
does nothing else with the engine. Until then the messages are always there (`cube` stands in each
text), and each volume is one of `allowed`. -/
def Desk.watch (d : Desk) (check : Check) (what : String) (n : Nat) (allowed : List String) :
    IO Unit := do
  let bad ← IO.mkRef (none : Option (Array String))
  let read : IO (Array String) := return (← d.eng.diagnostics).map (·.message.trimAscii.toString)
  waitCheck check s!"{d.kind}: {what}: the numbers come by themselves"
    (do
      let ms ← read
      let vs := volumes ms
      if vs.isEmpty || vs.any (!allowed.contains ·) then
        bad.modify (·.or (some ms))
      return vs.length == n && unfinished ms == 0) 90000
  let ms ← read
  check s!"{d.kind}: {what}: and they are those of the text" (volumes ms == allowed) s!"{ms}"
  let bad ← bad.get
  check s!"{d.kind}: {what}: until then no message goes and no other number comes" bad.isNone
    s!"{bad}"

/-- A file with solids that take longer than their commands wait. Nobody touches it, and the numbers
come. Then the text and the import change while solids are computed. -/
def itself (check : Check) : IO Unit := do
  let one (n : String) (top : String := "") : String :=
    lasting (top ++ cube ++ solid n 8000 ++ "def below : Nat := 1\n" ++ cube)
  eachDesk "" (one "4") fun d => do
    let run := (← d.eng.status).run
    d.shows check "the solid is not finished" ["1", "1"] 1 1
    check s!"{d.kind}: the message says that the number comes"
      (mentions ((← d.eng.diagnostics).map (·.message)) comes) ""
    d.watch check "nobody types" 3 ["1", "24", "1"]
    d.shows check "and the file is checked" ["1", "24", "1"] 0 0
    let st ← d.eng.status
    check s!"{d.kind}: the same worker states it for the same text"
      (st.finished == some 0 && st.run == run) s!"{st.finished} {st.run}"
    -- the solid 5 ends while the solid 6 is computed
    d.hand (one "5")
    d.shows check "another solid" ["1", "1"] 1 1
    d.hand (one "6")
    discard <| settled d.eng
    d.watch check "the text changed meanwhile" 3 ["1", "36", "1"]
    d.hand (one "7")
    d.shows check "a third solid" ["1", "1"] 1 1
    d.hand ("import Lean\n" ++ one "7")
    discard <| settled d.eng
    d.watch check "the import changed meanwhile" 3 ["1", "42", "1"]
    -- a check of the saved text while the solid is computed
    d.hand ("import Lean\n" ++ one "8")
    d.shows check "a fourth solid" ["1", "1"] 1 1
    let v? ← d.eng.verify ("import Lean\n" ++ one "8") .conLeche 120000
    check s!"{d.kind}: the check of the saved text is not lost" v?.isSome ""
    d.watch check "the text was saved meanwhile" 3 ["1", "48", "1"]
    d.ended check

/-- The exact volume of two rings is there at once, and its bounds take seconds. They come by
themselves, under the value, and the value stays. -/
def bounds (check : Check) : IO Unit := do
  let rings := "import CadView\nopen LeanKernel Solid\nset_option cad.timeout 8000 in\n\
    #cad ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪\n  ring (vec 10 0 0) (vec 0 0 1) 2 (1 / 2)\n"
  eachDesk "" rings fun d => do
    let joined (ms : Array String) : String := "\n".intercalate ms.toList
    let read : IO String := return joined ((← d.eng.diagnostics).map (·.message))
    let first := joined (← settled d.eng)
    check s!"{d.kind}: the exact volume does not wait for its bounds"
      (first.contains "volume 2·π^2, exact, not proved (≈ 19.739209)" &&
        first.contains "bounds on it are being computed") first
    let bad ← IO.mkRef (none : Option String)
    waitCheck check s!"{d.kind}: the bounds come by themselves" (do
      let now ← read
      unless now.contains "volume 2·π^2, exact, not proved (≈ 19.739209)" do
        bad.modify (·.or (some now))
      return now.contains "(guaranteed: ") 90000
    check s!"{d.kind}: and the value stays until then" (← bad.get).isNone s!"{← bad.get}"

/-- The kinds of a loft: the code actions at a call of `Loft.through` in the text, each applied as
the editor does, and the volume of the loft that it makes. The volumes are those that leancad's own
command gives. -/
def loftKinds (check : Check) : IO Unit := do
  let head := "import CadView\nopen LeanKernel\n\
    def l := [Loft.Outline.square 40 0, .square 20 40]\n"
  let plain := head ++ "#cad Loft.through l\n"
  eachDesk "" plain fun d => do
    let shows (what volume : String) (word : String := ", guaranteed\n") : IO Unit :=
      waitCheck check s!"{d.kind}: {what}" (do
        return ((← d.eng.diagnostics).map (·.message)).any fun m =>
          m.startsWith volume && m.contains word) 90000
    -- the menu's request: the line of the call up to its end
    let menu (text : String) : IO (Array Ideil.Engine.CodeAction) :=
      d.eng.codeActionsAt ⟨⟨3, 0⟩, ⟨3, ((text.splitOn "\n")[3]!).length⟩⟩
    let choose (text title : String) : IO String := do
      let cas ← menu text
      let some a := cas.find? (·.title == title)
        | check s!"{d.kind}: {title}: in the menu" false s!"{cas.map (·.title)}"; return text
      check s!"{d.kind}: {title}: one edit in the line of the call"
        (a.edits.size == 1 && a.edits.all (·.range.start.line == 3)) s!"{repr a.edits}"
      let mut lines := (text.splitOn "\n").toArray
      for e in a.edits do
        lines := lines.modify 3 fun l =>
          (l.take e.range.start.col).toString ++ e.newText ++ (l.drop e.range.stop.col).toString
      return "\n".intercalate lines.toList
    let _ ← settled d.eng
    shows "a loft has bounds on its volume" "volume 37333.33"
    let straight ← choose plain "Loft skin: straight"
    check s!"{d.kind}: the argument by its name"
      (straight == head ++ "#cad Loft.through l (skin := .straight)\n") straight
    d.hand straight
    let _ ← settled d.eng
    shows "the straight loft" "volume 37333.33"
    let cas ← menu straight
    check s!"{d.kind}: a straight skin takes no direction at an end"
      (cas.any fun a => a.title == "Loft lower end: square to the outline" &&
        a.unavailable?.isSome && a.edits.isEmpty) s!"{cas.map (·.title)}"
    let smooth ← choose straight "Loft skin: smooth"
    check s!"{d.kind}: the default takes the argument away" (smooth == plain) smooth
    d.hand (head ++ "#cad Loft.through l (below := .leaning 20)\n")
    let _ ← settled d.eng
    shows "a loft that no theorem is about has a weaker word" "volume "
      "computed bounds, not proved"
    d.hand (head ++ "#cad Loft.through l (skin := .straight) (below := .square)\n")
    let ms ← settled d.eng
    check s!"{d.kind}: a refused loft has leancad's reason"
      (ms.any (·.startsWith "leancad refused this loft: a loft with a straight skin whose"))
      s!"{ms}"

/-- A file with a block of the volume `6 * height`. Lean's kernel needs seconds to find that the
number `height + spin 17 1 % 1` is `height`, and the compiled code finds it at once. -/
def hard (height : Nat) (last : String := "") : String :=
  "import CadView\nopen LeanKernel Solid\ndef spin : Nat → Nat → Nat\n  \
    | 0, a => (a * 7 + 3) % 1000003\n  | n + 1, a => spin n (spin n a)\n" ++
    s!"def hard (h : Nat) : Nat := h + spin 17 1 % 1\n{last}" ++
    s!"#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (hard {height} : Rat)))\n"

/-- Lean's check of a recipe takes longer than the command waits. The number stands before it, with
words that promise nothing, and the label comes by itself. An edit meanwhile leaves no label of the
text before. -/
def confirmed (check : Check) : IO Unit := do
  eachDesk "" (hard 4) fun d => do
    let read : IO String :=
      return "\n".intercalate ((← d.eng.diagnostics).map (·.message)).toList
    let first := "\n".intercalate (← settled d.eng).toList
    check s!"{d.kind}: the number does not wait for Lean's check of the recipe"
      (first.contains "volume about 24.000000, approximate" && !first.contains "guaranteed" &&
        (first.contains "being confirmed" || first.contains "being computed")) first
    let bad ← IO.mkRef (none : Option String)
    waitCheck check s!"{d.kind}: the label comes by itself" (do
      let now ← read
      if now.contains "guaranteed" && !now.contains "volume 24, exact, not proved" ||
          !now.contains "24" then bad.modify (·.or (some now))
      return now.contains "volume 24, exact, not proved" && now.contains "(guaranteed: 2") 120000
    check s!"{d.kind}: and the number stays until then" (← bad.get).isNone s!"{← bad.get}"
    d.hand (hard 5)
    discard <| settled d.eng
    d.hand (hard 6 (last := "def other : Nat := 1\n"))
    let ms := "\n".intercalate (← settled d.eng).toList
    check s!"{d.kind}: after an edit no label of the text before stands"
      (ms.contains "volume about 36.000000, approximate" && !ms.contains "guaranteed") ms
    waitCheck check s!"{d.kind}: the label of the new text comes"
      (return (← read).contains "volume 36, exact, not proved" &&
        (← read).contains "guaranteed") 120000
    d.ended check

/-- A command waits for a solid that is computed for a command before it. Then the text above it
changes, the engine starts again, the file gets another import, or the engine another file. -/
def gone (check : Check) : IO Unit := do
  let text (n : String) (wait : Nat) (top : String) : String := lasting (top ++ solid n wait)
  let more (n : String) (wait : Nat) (top : String) : String := "import Lean\n" ++ text n wait top
  eachDesk "embedded" (text "4" 100 "") fun d => do
    d.shows check "a file with one solid" [] 1 1
    d.hand (text "4" 60000 "-- one\n")
    d.waits check "an edit above: the command waits for the computation that runs" 5
    d.anew check "another import: the solid is computed again for it" d.hand (more "4" 100)
    d.hand (more "4" 60000 "-- one\n")
    d.waits check "the next command waits for that" 6
    d.hand (more "4" 60000 "-- one\n-- two\n")
    d.waits check "another edit above: the next command waits for it too" 7
    d.shows check "and its number comes" ["24"] 0 0
    d.hand (more "5" 100 "")
    d.shows check "another solid" [] 1 1
    d.anew check "a restart: the solid is computed again for the new import"
      (fun text => do d.eng.restart; d.hand text) (more "5" 100)
    d.hand (more "5" 60000 "-- one\n")
    d.waits check "the next command waits for that computation" 6
    let other := d.file.withFileName "Other.lean"
    IO.FS.writeFile other "#eval 5\n"
    d.eng.openDoc other "#eval 5\n"
    let ms ← settled d.eng
    let now ← d.computing
    check s!"{d.kind}: another file: the solid belongs to no text" (now.present == 0) s!"{repr now}"
    d.ended check
    let last ← settled d.eng
    check s!"{d.kind}: and no number comes into this file" (ms == #["5"] && last == ms)
      s!"{ms} {last}"

/-- The folder loses its trust while a command waits for a solid that is computed for a command
before it. The trust comes back before the end of the computation. -/
def untrusted (check : Check) : IO Unit := do
  for kind in ["embedded", "supervised"] do
    withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      let root := tmp / "p"
      IO.FS.createDirAll root
      let file := root / "Late.lean"
      IO.FS.writeFile file ""
      trusting (tmp / "store") root do
        let ask := Ideil.Rt.Permit.ask .engine file
        let permit ← ask
        let (eng, _) ← if kind == "embedded" then createEmbedded permit file
          else createSupervised permit file (interp := false) (gate := ask)
        try
          let d : Desk := { kind, eng, file, view? := none, hand := eng.update 1 }
          eng.openDoc file (lasting (solid "4" 100))
          d.shows check "trusted, with one solid" [] 1 1
          d.hand (lasting ("-- one\n" ++ solid "4" 60000))
          d.waits check "trusted, and the command waits" 5
          let revoked ← Trust.revoke root
          -- (the supervisor looks at the trust all the time, and ends its worker)
          waitUntil (return (← d.computing).present == 0) 10000
          let now ← d.computing
          check s!"{kind}: without trust, the solid belongs to no text"
            (revoked && now.present == 0) s!"{repr now}"
          discard <| Trust.grant root
          d.ended check
          let ms := (← eng.diagnostics).map (·.message)
          check s!"{kind}: and its number is not shown, also when the trust came back"
            (volumes ms == []) s!"{ms}"
        finally eng.shutdown

/-! ## The engine program -/

/-- The engine program (the embedded engine) for the text `text`: its exit code and its output, or
nothing when it does not end within 90 s. -/
def answer? (text : String) (timeoutMs : Nat) : IO (Option (UInt32 × String)) :=
  withTempDir fun tmp => do
    let file := (← IO.FS.realPath tmp) / "Endless.lean"
    IO.FS.writeFile file text
    let some dir := (← IO.appPath).parent | throw (IO.userError "this program has no folder")
    let r? ← Ideil.Rt.IO.runUngated (timeoutMs? := some 90000) {
      cmd := (dir / "ideil-engine").toString
      args := #["--engine", "embedded", "--timeout", toString timeoutMs, "--diags", file.toString] }
    return r?.map fun r => (r.exitCode, r.stdout ++ r.stderr)

/-- The engine program with code that never ends: a solid, and an `#eval`. -/
def program (check : Check) : IO Unit := do
  let r? ← answer? (timeoutMs := 60000) <| "import CadView\nopen LeanKernel Solid\n" ++
    "def count : Nat → Nat → Nat\n  | 0, a => a\n  | n + 1, a => count n (a + n % 3)\n" ++
    "set_option cad.timeout 100 in\n" ++
    "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (count 1000000000000 1 : Rat)))\n" ++
    "#cad block (vec 0 0 0) (vec 1 1 1)\n"
  check "program: it gives the messages of the file and ends while leancad computes a solid"
    (r?.any fun (code, out) => code == 0 && mentions #[out] notFinished && volumes #[out] == ["1"])
    s!"{r?}"
  let r? ← answer? (timeoutMs := 3000) <|
    "partial def loop (n : Nat) : Nat := loop (n + 1)\n#eval loop 0\n"
  check "program: it ends at its time limit while an #eval loops"
    (r?.any fun (code, out) => code == 2 && mentions #[out] "engine timeout after 3000 ms") s!"{r?}"

/-- Every check. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check
    [("engines", engines), ("typed", typed), ("itself", itself), ("bounds", bounds),
      ("loftKinds", loftKinds), ("confirmed", confirmed), ("gone", gone),
      ("untrusted", untrusted)]
  program check

end LeanTests.LeftRunning
