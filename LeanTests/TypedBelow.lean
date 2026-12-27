/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FreshImports

/-!
# Typing in a file while it is checked

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--typed-below`).
Lean keeps the commands above an edit, also one that is still under way. The checks hold that a
result of `#cad` then comes with its label, and that no result of an older text or an older import
is shown (`docs/design/cad-measurement.md`, "The text and the import of a result"):

1. **The rule** (`rule`): `Embedded.changedFrom?` against Lean's own processor, for random edits.
2. **The lease** (`texts`, `leases`): how long a command of a text has the right to publish. The
   checks of the engines cannot see this from outside, because an engine shows no command that Lean
   dropped.
3. **The engines** (`measured`, `reimported`, `waiting`, `sponge`): text is typed while a block is
   measured, while a command before two blocks takes its time, and while the imports load. The
   checks run in the embedded engine and in the supervised one.
4. **The CAD view** (`view`): its own worker, for the same edits.

The checks with an embedded engine run in processes of their own (`LeanTests.Support.runParts`).
-/

namespace LeanTests.TypedBelow

open Ideil.Engine Ideil.Project
open Ideil.Engine.Embedded (CadHost.Texts CadHost.lease? CadHost.Lease changedFrom?)
open LeanTests.DocumentIdentity (kinds settled trusting withEngine)
open LeanTests.FreshImports (eachFolder gate heightOf said sceneOf volumes withSession)
open LeanTests.Support (Check permit runParts waitUntil withTempDir)

/-! ## 1. The rule -/

/-- A small file: its header, and the lines below it. -/
structure Draft where
  /-- The header, with its line ends. -/
  header : String
  /-- The lines below the header (`lines`). -/
  body : Array String

/-- A command that prints another number at each elaboration. So a number that stays is the message
of a command that Lean kept. -/
def draw : String := "#eval IO.rand 1 1000000000000"

/-- What the lines of a `Draft` can be: commands, blanks and comments, and the rest of the command
above. -/
def lines : Array String :=
  #[draw, draw, draw ++ " -- more", "-- one", "-- two", "", "  ", "/- a\nb -/", "|> id"]

/-- What the header of a `Draft` can be. Some have the same length, and some the same imports. -/
def headers : Array String :=
  #["", "\n", "-- one\n", "-- two\n", "import Init\n", "import Init -- one\n",
    "import Init -- two\n", "-- one\nimport Init\n", "-- two\nimport Init\n",
    "import Init.Data.List\n"]

/-- The text of the file. -/
def Draft.text (d : Draft) : String := d.header ++ "\n".intercalate d.body.toList

/-- The commands of the file: the line of each one (from 0), and the bytes at which it starts and
ends. The blanks and comments after a command belong to it. -/
def Draft.commands (d : Draft) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut start := d.header.utf8ByteSize
  let mut line := (d.header.splitOn "\n").length - 1
  for l in d.body do
    if l.startsWith draw then
      out := (out.modify (out.size - 1) fun (n, a, _) => (n, a, start)).push
        (line, start, d.text.utf8ByteSize)
    start := start + l.utf8ByteSize + 1
    line := line + (l.splitOn "\n").length
  return out

/-- `d` without the rests of a command that stand above the first command. Lean cannot read them. -/
def Draft.readable (d : Draft) : Draft :=
  let first := (d.body.findIdx? (·.startsWith draw)).getD d.body.size
  let above := (d.body.extract 0 first).filter (· != "|> id")
  { d with body := above ++ d.body.extract first d.body.size }

/-- A random edit of `d`. -/
def Draft.edit (d : Draft) : StateM StdGen Draft := do
  let pick (n : Nat) : StateM StdGen Nat := modifyGet (randNat · 0 (n - 1))
  let line := lines[← pick lines.size]!
  let i ← pick (d.body.size + 1)
  match ← pick 8 with
  | 0 => return { d with header := headers[← pick headers.size]! }
  | 1 => return d
  | 2 => return { d with body := d.body.push line }
  | 3 => return { d with body := d.body.eraseIdxIfInBounds i }
  | 4 | 5 => return { d with body := d.body.insertIdxIfInBounds i line }
  | _ => return { d with body := d.body.setIfInBounds i line }

/-- Random edits from `seed`, each while nothing is under way. Lean imports again exactly when
`changedFrom?` gives nothing. It keeps a command exactly when the text before and the text after the
edit both have it at the same bytes, and it ends at the byte that `changedFrom?` gives, or before
it. -/
def rule (seed : Nat) (check : Check) : IO Unit := withTempDir fun tmp => do
  let file := (← IO.FS.realPath tmp) / "Draft.lean"
  let eng ← Embedded.create (← permit .engine) 60000
  try
    let numbers : IO (Array (Nat × String)) := do
      discard <| settled eng
      return (← eng.diagnostics).map fun d => (d.range.start.line, d.message)
    let mut gen := mkStdGen seed
    let mut old : Draft := { header := "", body := #[draw, "-- one", draw, "", draw] }
    eng.openDoc file old.text
    let mut before ← numbers
    let mut bad : Array String := #[]
    let mut kept := 0
    let mut dropped := 0
    let mut imports := 0
    for i in [0:120] do
      let (new, next) := old.edit.run gen
      let new := new.readable
      gen := next
      let count ← Embedded.importCount.get
      eng.update (i + 1) new.text
      let after ← numbers
      let first? ← changedFrom? file.toString old.text new.text
      let again := (← Embedded.importCount.get) != count
      if again then imports := imports + 1
      let mut why := if first?.isNone == again then #[] else #["the import"]
      for c@(line, _, stop) in new.commands do
        let number? := after.find? (·.1 == line)
        let same := number?.isSome && before.find? (·.1 == line) == number?
        if same then kept := kept + 1 else dropped := dropped + 1
        if number?.isNone then why := why.push s!"no number at line {line + 1}"
        unless same == (old.commands.contains c && first?.any (stop ≤ ·)) do
          why := why.push s!"line {line + 1}, kept: {same}"
      unless why.isEmpty do
        bad := bad.push s!"{why} {repr old.text} {repr new.text} {first?}"
      old := new
      before := after
    check s!"rule, {seed}: what Lean keeps after an edit, and when it imports again" bad.isEmpty
      s!"{bad}"
    check s!"rule, {seed}: the edits kept commands, dropped commands and changed the header"
      (kept > 50 && dropped > 50 && imports > 5) s!"{kept} {dropped} {imports}"
  finally eng.shutdown

/-! ## 2. The lease -/

/-- What `Texts` keeps of the later texts is what the list of all their changes says, and it does
not grow with their number. -/
def texts (check : Check) : IO Unit := do
  let mut gen := mkStdGen 77
  let mut bad : Array String := #[]
  for _ in [0:300] do
    let mut t : CadHost.Texts := { source := "" }
    let mut all : Array Nat := #[]
    for _ in [0:12] do
      let (first, next) := randNat gen 0 9
      gen := next
      t := t.next "" first
      all := all.push first
      for number in [0:all.size + 1] do
        for stop in [0:11] do
          unless t.keeps number stop == (all.extract number all.size).all (stop ≤ ·) do
            bad := bad.push s!"{all} {number} {stop}"
      let bytes := t.changes.map (·.2)
      unless t.number == all.size && (bytes.zip (bytes.drop 1)).all fun (a, b) => a > b do
        bad := bad.push s!"{all}: {t.number} {t.changes}"
  check "texts: they keep a command until one of them differs before its end" bad.isEmpty s!"{bad}"

/-- Each way in which a lease ends, and each edit after which it holds. -/
def leases (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let path := "F.lean"
  -- the lease of a command that ends at byte `stop?`, in a run of `source` over the import `number`
  let lease (source : String) (number : Nat) (stop? : Option Nat) (path := path) :
      IO (Option CadHost.Lease) :=
    CadHost.lease? {
      fileName := path, fileMap := .ofString source
      options := Embedded.CadHost.documentOption.set {} number
      ref := (stop?.map fun n => .atom (.synthetic 0 ⟨n⟩) "").getD .missing }
  let holds (l? : Option CadHost.Lease) : IO Bool := do
    let some l := l? | return false
    l.holds
  -- (the commands `one` and `two` end at the bytes 16 and 20)
  let text := "import Init\none\ntwo\n"
  let below := text ++ "three\n"
  let within := "import Init\none\ntow\n"
  let first (old new : String) : IO (Option Nat) := changedFrom? path old new
  let engine (act : Embedded.CadHost.Session → IO Unit) : IO Unit := do
    let s ← Embedded.CadHost.create (← permit .engine)
    try act s finally s.close
  engine fun s => do
    let n ← s.beginRun path text none
    let one ← lease text n (some 16)
    let two ← lease text n (some 20)
    let whole ← lease text n none
    check "lease: the commands of the present text have one"
      ((← holds one) && (← holds two) && (← holds whole)) ""
    check "lease: a command of another file or of another import has none"
      ((← lease text n (some 16) (path := "G.lean")).isNone &&
        (← lease text (n + 1) (some 16)).isNone && (← lease text 0 (some 16)).isNone) ""
    let m ← s.beginRun path below (← first text below)
    check "lease: it holds when text is typed below the command, and the document stays the same"
      (m == n && (← holds one) && (← holds two)) s!"{n} {m}"
    check "lease: a command without a place loses it with any change" (!(← holds whole)) ""
    let late ← lease text n (some 20)
    check "lease: a command that the run before starts after that has one too" (← holds late) ""
    check "lease: the text above and the end of the command count, not the text below"
      ((← lease within n (some 16)).isSome && (← lease within n (some 20)).isNone &&
        (← lease ("\n" ++ text) n (some 17)).isNone) ""
    discard <| s.beginRun path below (← first below below)
    check "lease: it holds when the engine gets the same text again"
      ((← holds one) && (← holds two)) ""
    discard <| s.beginRun path within (← first below within)
    check "lease: an edit of a command ends its lease, and not the one above"
      ((← holds one) && !(← holds two) && !(← holds late)) ""
    discard <| s.beginRun path below (← first within below)
    check "lease: it stays ended when the edit is undone" ((← holds one) && !(← holds two)) ""
    -- (a run that takes nothing of the run before it but its import)
    discard <| s.beginRun path below (some 0)
    check "lease: a run of every command afresh ends each one" (!(← holds one)) ""
    let one ← lease below n (some 16)
    let next ← s.beginRun path below none
    check "lease: a new import ends each one, and has a document of its own"
      (next != n && !(← holds one) && (← lease below n (some 16)).isNone) s!"{n} {next}"
    let mine ← lease below next (some 16)
    engine fun other => do
      let its ← other.beginRun path below none
      let theirs ← lease below its (some 16)
      check "lease: two engines with one file have a document each"
        (its != next && (← holds mine) && (← holds theirs)) s!"{next} {its}"
      other.close
      check "lease: the end of an engine ends its own leases only"
        ((← holds mine) && !(← holds theirs)) ""
    -- the files that the import read are compared once it ended
    let read := tmp / "A.olean"
    IO.FS.writeFile read "one"
    s.expect #[← Embedded.InputFile.at "A" read]
    let n ← s.beginRun path text none
    IO.FS.writeFile read "another"
    s.importEnded
    let one ← lease text n (some 16)
    check "lease: it does not hold over an import whose file changed meanwhile"
      (one.isSome && !(← holds one)) ""
  -- the end of trust
  let folder := tmp / "trusted"
  IO.FS.createDirAll folder
  trusting (tmp / "store") folder do
    let s ← Embedded.CadHost.create (← Ideil.Rt.Permit.ask .engine (folder / path))
    try
      let one ← lease text (← s.beginRun path text none) (some 16)
      let before ← holds one
      discard <| Trust.revoke folder
      let after ← holds one
      discard <| Trust.grant folder
      check "lease: the end of trust ends it, also when trust comes back"
        (before && !after && !(← holds one)) s!"{before} {after}"
    finally s.close

/-! ## 3. The engines -/

/-- A file with two blocks. The height `n` of the first one takes seconds to compute: it is the
greatest common divisor of two numbers with millions of digits. Its volume is `3 * side * n`, and
that of the other block is 1. The first block is at line 5 (from 0) when `top` is empty. -/
def slow (n : Nat) (below : String := "") (between : String := "") (side : Nat := 2)
    (top : String := "") : String :=
  s!"{top}import CadView\nopen LeanKernel Solid\nset_option cad.timeout 60000\n" ++
    s!"def side : Rat := {side}\n" ++
    "def late (n : Nat) : Nat := Nat.gcd (n * 3 ^ 6000000) (n * 5 ^ 4000000)\n" ++
    s!"#cad block (vec 0 0 0) (vec (Surd.ofRat side) 3 (Surd.ofRat (late {n} : Rat)))\n" ++
    s!"{between}#cad block (vec 0 0 0) (vec 1 1 1)\n{below}"

/-- Waits until the first block of `slow` is measured, and its volume in the text before is gone.
The result is false when its own volume was shown before that could be seen. -/
def underWay (eng : Engine) : IO Bool := do
  let there : IO Bool := return (← eng.status).progressLine == some 5 &&
    !(← eng.diagnostics).any (·.range.start.line == 5)
  waitUntil there 90000
  there

/-- The volumes that `eng` shows as exact until it is idle, each time that they change. -/
def seen (eng : Engine) : IO (Array (List String)) := do
  let all ← IO.mkRef (#[] : Array (List String))
  let look : IO Unit := do
    let vs := volumes ((← eng.diagnostics).map (·.message))
    all.modify fun a => if a.back? == some vs then a else a.push vs
  waitUntil (do look; return !(← eng.status).busy) 120000
  discard <| settled eng
  look
  all.get

/-- The file `Slow.lean` with the text `slow n` in an engine, once its first block is measured. -/
structure Slow where
  /-- The kind of the engine. -/
  kind : String
  /-- The engine. -/
  eng : Engine
  /-- Gives the engine the next text. -/
  hand : String → IO Unit
  /-- The same for a check afresh (`Engine.refresh`). -/
  handAfresh : String → IO Unit
  /-- Checks that the messages are those of the file when it is left alone, whose first volume is
  the number. `there` says that the first block was under way before (`underWay`). -/
  shows : (what : String) → (there : Bool) → (volume : Nat) → IO Unit

/-- `act` in both engines with `Slow.lean`, whose text is `slow n`. -/
def eachSlow (check : Check) (n : Nat) (act : Slow → IO Unit) : IO Unit :=
  eachFolder fun kind make tmp => do
    let file := tmp / "Slow.lean"
    IO.FS.writeFile file (slow n)
    withEngine make file fun eng _ => do
      let version ← IO.mkRef 0
      let next : IO Nat := version.modifyGet fun v => (v + 1, v + 1)
      let hand (text : String) : IO Unit := do eng.update (← next) text
      let handAfresh (text : String) : IO Unit := do eng.refresh (← next) text
      let shows (what : String) (there : Bool) (volume : Nat) : IO Unit := do
        let ms ← settled eng
        check s!"{kind}: {what}: the volumes come, and they are exact"
          (there && ms.size == 2 && volumes ms == [toString volume, "1"]) s!"{there} {ms}"
      eng.openDoc file (slow n)
      act { kind, eng, hand, handAfresh, shows }

/-- Text is typed while the first block of `slow` is measured. Nothing asks for a second check of
the file before its messages are read. -/
def measured (check : Check) : IO Unit :=
  eachSlow check 4 fun { kind, eng, hand, handAfresh, shows } => do
    let there ← underWay eng
    hand (slow 4 "-- typed\n")
    shows "a line typed at the end while a block is measured" there 24
    hand (slow 5)
    let there ← underWay eng
    hand (slow 5)
    shows "the same text once more" there 30
    hand (slow 6)
    let there ← underWay eng
    hand (slow 6 (between := "def more : Nat := 1\n"))
    shows "a definition typed below the block" there 36
    hand (slow 7)
    let first ← underWay eng
    eng.restart
    let there ← underWay eng
    handAfresh (slow 7)
    shows "a restart, and the same text for a check afresh" (first && there) 42
    hand (slow 8)
    let there ← underWay eng
    hand (slow 8 (side := 3))
    let all ← seen eng
    check s!"{kind}: an edit above the block: its old volume is never shown"
      (there && all.all (!·.contains "48") && all.back? == some ["72", "1"]) s!"{there} {all}"
    hand (slow 9)
    let there ← underWay eng
    hand (slow 9 (side := 3))
    hand (slow 9)
    shows "an edit above the block, and its undo" there 54

/-- The header is edited while the first block is measured, and the edit is undone. -/
def reimported (check : Check) : IO Unit := eachSlow check 10 fun { eng, hand, shows, .. } => do
  let there ← underWay eng
  hand (slow 10 (top := "\n"))
  hand (slow 10)
  shows "an edit of the header, and its undo" there 60

/-- A command before two blocks takes its time, and text is typed at the end of the file meanwhile.
Then the same while the imports load, with both kinds of line ends. -/
def waiting (check : Check) : IO Unit := eachFolder fun kind make tmp => do
  let file := tmp / "Waiting.lean"
  let text := "import CadView\nopen LeanKernel Solid\n#eval show IO Unit from do\n" ++ gate tmp ++
    "#cad block (vec 0 0 0) (vec 2 3 4)\n#cad block (vec 0 0 0) (vec 2 3 5)\n"
  IO.FS.writeFile file text
  withEngine make file fun eng _ => do
    let shows (what : String) : IO Unit := do
      let ms ← settled eng
      check s!"{kind}: {what}: both blocks are exact" (ms.size == 2 && volumes ms == ["24", "30"])
        s!"{ms}"
    eng.openDoc file text
    waitUntil (tmp / "at").pathExists 90000
    eng.update 1 (text ++ "-- typed\n")
    eng.update 2 (text ++ "-- typed\n-- and more\n")
    IO.FS.writeFile (tmp / "open") ""
    shows "typed at the end during a slow command, two times"
    for (what, ends) in [("", "\n"), (" (CRLF)", "\r\n")] do
      let text := text.replace "\n" ends
      eng.openDoc file text
      eng.update 1 (text ++ "-- typed" ++ ends)
      shows s!"typed at the end while the imports load{what}"

/-- The sample `Sponge.lean`, typed in while its second solid is measured. Only the supervised
engine runs leancad as native code, so only this one measures these solids in seconds. The commands
wait longer than those of the sample, for a machine that has other work. -/
def sponge (check : Check) : IO Unit := withTempDir fun tmp => do
  let file := (← IO.FS.realPath tmp) / "Sponge.lean"
  let sample ← IO.FS.readFile ("samples" / "Sponge.lean")
  let text := sample.replace "\nopen LeanKernel Solid\n"
    "\nopen LeanKernel Solid\nset_option cad.timeout 120000\n"
  IO.FS.writeFile file text
  let some line := (text.splitOn "\n").idxOf? "#cad spongeInBall 1"
    | throw (IO.userError "no such line in the sample")
  let make (f : System.FilePath) : IO (Engine × ProjectInfo) := do
    createSupervised (← permit .engine) f (interp := false)
  withEngine make file fun eng _ => do
    eng.openDoc file text
    waitUntil (return (← eng.status).progressLine == some line) 90000
    let there := (← eng.status).progressLine == some line
    eng.update 1 (text ++ "\n\n-- typed\n")
    let ms ← settled eng
    check "supervised: the sample of the sponge, typed in while it is measured, has three volumes"
      (there && ms.size == 3 && (volumes ms).take 2 == ["20", "-7 + 95/12·π"] &&
        ms.any (·.contains "volume -7 + 95/12·π, exact, not proved (≈ 17.870942)") &&
        (volumes ms).length == 3) s!"{there} {ms}"

/-! ## 4. The CAD view -/

/-- The worker of the CAD view for the same edits. It measures nothing, so its solids and scenes are
those of the newest text, by the version that each answer names. -/
def view (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let file := tmp / "Slow.lean"
  let height (r : Except String CadWorker.Answer) : Option Float := (heightOf r).toOption
  withSession tmp file (slow 4) fun s => do
    -- `text` comes while the scene of the text before it is computed: that answer, if there is one,
    -- is not current, and the next one is
    let typed (what : String) (v : Nat) (text : String) (z : Float) : IO Unit := do
      let asked ← IO.asTask (prio := .dedicated) (sceneOf s)
      waitUntil (return (← s.inFlight.get).isSome) 90000
      let there := (← s.inFlight.get).isSome
      s.update v text none
      let old ← IO.ofExcept (← IO.wait asked)
      let stale ← match old with
        | .ok a => not <$> s.isCurrent a
        | .error _ => pure true
      let new ← sceneOf s
      let current ← match new with
        | .ok a => s.isCurrent a
        | .error _ => pure false
      check s!"view: {what}: the next scene is that of the text"
        (there && stale && current && height new == some z) s!"{there} {said old} {said new}"
    typed "a line typed below while a scene is computed" 1 (slow 4 "-- typed\n") 4
    typed "an edit of the block" 2 (slow 5) 5
  let file := tmp / "Waiting.lean"
  let text := "import CadView\nopen LeanKernel Solid\n#eval show IO Unit from do\n" ++ gate tmp ++
    "#cad block (vec 0 0 0) (vec 2 3 4)\n#cad block (vec 0 0 0) (vec 2 3 5)\n"
  withSession tmp file text fun s => do
    let asked ← IO.asTask (prio := .dedicated) s.solids
    waitUntil (tmp / "at").pathExists 90000
    s.update 1 (text ++ "-- typed\n") none
    s.update 2 (text ++ "-- typed\n-- and more\n") none
    IO.FS.writeFile (tmp / "open") ""
    let r ← IO.ofExcept (← IO.wait asked)
    let (version, solids) := r.toOption.getD (0, #[])
    let scenes ← solids.mapM fun c => s.fetch (.scene c.decl CadWorker.sceneDivisions)
    check "view: typed at the end during a slow command, two times: both solids of the newest text"
      (version == 2 && scenes.map height == #[some 4, some 5])
      s!"{version} {scenes.map said} {r.toOption.isSome}"

/-- Every check. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check [
    ("rule 1", rule 36), ("rule 2", rule 37), ("measured", measured), ("reimported", reimported),
    ("waiting", waiting)]
  texts check
  leases check
  sponge check
  view check

end LeanTests.TypedBelow
