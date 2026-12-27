/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.SketchAnswer
import LeanTests.SketchStates
import LeanTests.Support.Header
import LeanTests.Support.Timing
import SketchView

/-!
# Sketches in a file: `#sketch`, and the CAD worker's answers

Run from `LeanTests/StubUnits.lean` (alone:
`IDEIL_TEST_UNITS=LeanTests.SketchFile.messages,LeanTests.SketchFile.run`). The first part,
`messages`, elaborates the text of files (`LeanTests.Support.inHeader`): it elaborates the text of a
file as a user writes it, with characters outside ASCII and with both line endings, compares the
messages of `#sketch` and their places, and asks the worker's handler (`Ideil.Engine.SketchAnswer`)
about the sketches of that file. The second part drags every point of the sample sketches in
compiled code and bounds the time of a move.
-/

namespace LeanTests.SketchFile

open Lean Elab
open Ideil Ideil.Engine Ideil.Engine.Protocol
open LeanTests.Support (Check)

/-- A file of a user's, after its imports. -/
def userFile : String := "open LeanKernel Sketch.Build

def bar : Sketch := sketch do
  let a ← point \"A\"
  let b ← point \"Bé\" -- ångström
  let ab ← segment \"AB\" a b
  fix a 0 0
  horizontal ab
  distance a b /- ∀ -/ (root 2 + 5)
  east b a

def free : Sketch := sketch do
  let a ← point \"A\"
  let b ← point \"B\"
  fix a 0 0
  distance a b 5
  place b 3 (7/2)

def clash : Sketch := sketch do
  let a ← point \"A\"
  let b ← point \"B\"
  let ab ← segment \"AB\" a b
  fix a 0 0
  fix b 4 0
  horizontal ab
  distance a b 5

def looped : Sketch := sketch do
  let a ← point \"A\"
  for x in [1, 2] do
    let p ← point \"P\"
    distance a p x
  let q ← point \"Q\"
  fix q 1 2

#sketch bar
#sketch free
#sketch clash
#sketch looped
#sketch sketch do
  let o ← point \"O\"
  fix o 1 2
#sketch { bar with places := [] }
#sketch (sorry : Sketch)

def plate : Sketch := sketch do
  let a ← point \"A\"
  let b ← point \"B\"
  let c ← point \"C\"
  let o ← point \"O\"
  let s ← segment \"BA\" b a
  let t ← segment \"BC\" b c
  let _ ← segment \"CA\" c a
  let k ← circle \"K\" o
  let l ← circle \"L\" o
  construction l
  fix o 0 0
  fix a (-9) (-9)
  fix b 9 (-9)
  fix c 0 9
  radius k 2
  radius l 4

#sketch plate
"

/-- A free sketch with two lengths of one segment, whose end could be on either side. -/
def twoLengths : String := "open LeanKernel Sketch.Build

#sketch sketch do
  let a ← point \"A\"
  let b ← point \"B\"
  let c ← point \"C\"
  let ab ← segment \"AB\" a b
  let bc ← segment \"BC\" b c
  fix a 0 0
  horizontal ab
  equalLength ab bc
  distance a b 5
  distance a b 9
"

/-- What the elaboration of `userFile` leaves: its text as the editor holds it, its environment and
its messages. -/
structure Elaborated where
  /-- The text. -/
  text : String
  /-- The environment. -/
  env : Environment
  /-- The messages: line from one, column from zero, whether it is an error, and the text. -/
  messages : Array (Nat × Nat × MessageSeverity × String)

/-- Elaborate `text` in the environment `env`, as the options `opts` say. -/
def elaborate (env : Environment) (text : String) (opts : Options := {}) : IO Elaborated := do
  let input := Parser.mkInputContext text.crlfToLf "user.lean"
  let st ← IO.processCommands input {} (Command.mkState env {} opts)
  let messages ← st.commandState.messages.toArray.mapM fun m => do
    return (m.pos.line, m.pos.column, m.severity, (← m.data.toString).trimAscii.toString)
  return { text, env := st.commandState.env, messages }

/-- An engine that has finished version 7 with this environment. -/
def engineOf (x : Elaborated) : Engine := {
  openDoc := fun _ _ => pure ()
  update := fun _ _ => pure ()
  status := return { busy := false, progressLine := none, lastError := none, label := "",
                     finished := some 7 }
  diagnostics := pure #[]
  goalsAt := fun _ => pure none
  waitIdle := fun _ => pure true
  restart := pure ()
  shutdown := pure ()
  elabResult := return some { headerEnv := x.env, commands := #[] } }

/-- The answer of the worker's handler about `x`. -/
def ask (kept : SketchAnswer.Kept) (x : Elaborated) (req : Req) : IO Resp := do
  let some r := SketchAnswer.answer kept (engineOf x) (return (7, x.text)) req
    | throw (IO.userError "no answer")
  r

/-- The text of `x` in a range. -/
def textAt (x : Elaborated) (r? : Option Range) : String := Id.run do
  let some r := r? | return "-"
  let lines := (x.text.crlfToLf.splitOn "\n").toArray
  if r.start.line != r.stop.line then return "many lines"
  return .ofList ((lines[r.start.line]!.toList.take r.stop.col).drop r.start.col)

/-- The failures of the checks of a file. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) (seen : String) : IO Unit := do
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {seen}")
  let x ← elaborate env userFile
  -- the messages at their places
  let said := fun (line : Nat) (severity : MessageSeverity) (part : String) =>
    check s!"line {line} says {part.quote}" (x.messages.any fun (l, _, s, t) =>
      l == line && s == severity && (t.splitOn part).length > 1) s!"{x.messages.toList}"
  said 36 .information "Sketch solved: 3 entities, 3 constraints, nothing left free. The values are"
  said 37 .information "Sketch free: 1 degree of freedom left (B)"
  said 37 .information "Its places give one exact solution of many"
  said 38 .error "Sketch in conflict"
  said 25 .warning "repeats what the others fix"
  said 26 .error "in conflict with the other constraints"
  said 39 .information "Sketch free"
  said 40 .information "Sketch solved: 1 entity, 1 constraint"
  said 43 .information "Sketch solved"
  said 44 .error "rests on sorryAx"
  check "no message says proved" (x.messages.all fun (_, _, _, t) =>
    (t.splitOn "proved").length == 1) ""
  let y ← elaborate env twoLengths
  check "a contradiction that the steps do not reach is found by the search, and said to be so"
    (y.messages.any fun (_, _, _, t) => (t.splitOn "distance A to B = 9").length == 2 &&
      (t.splitOn "a search in floating point").length == 2) s!"{y.messages.toList}"
  -- the option of the CAD worker: records only
  let quiet ← elaborate env userFile (Options.empty.setBool `sketch.evaluate false)
  check "a CAD worker's elaboration says nothing of a sketch"
    (quiet.messages.all fun (_, _, s, t) => s != .error && (t.splitOn "Sketch ").length == 1)
    s!"{quiet.messages.toList}"
  check "and records every sketch" ((SketchView.records quiet.env).size == 8) ""
  -- the answers, with both line endings
  let decls := (SketchView.View.sketches quiet.env).map (·.1)
  for (ending, text) in [("LF", quiet.text), ("CRLF", quiet.text.replace "\n" "\r\n")] do
    let y := { quiet with text }
    let kept ← SketchAnswer.Kept.new
    let some listed := CadAnswer.answer (← IO.mkRef none) (engineOf y) (return (7, y.text))
      (.cadSolids 7) | throw (IO.userError "no answer")
    match ← listed with
    | .cadSolids _ rs =>
      let terms := rs.map (textAt y ·.range?)
      check s!"{ending} the list" (rs.map (·.decl) == decls && rs.all (·.sketch) &&
        terms == #["bar", "free", "clash", "looped", "many lines", "{ bar with places := [] }",
          "(sorry : Sketch)", "plate"]) (reprStr rs)
    | _ => check s!"{ending} the list" false "another answer"
    let sketch := fun (i : Nat) (k : CadSketchData → IO Unit) => do
      match ← ask kept y (.cadSketch 7 decls[i]!) with
      | .cadSketch d => k d
      | .error e => check s!"{ending} sketch {i}" false e
      | _ => check s!"{ending} sketch {i}" false "another answer"
    sketch 0 fun d => do
      check s!"{ending} solved" (d.exact && d.freedom == 0 && d.refusal.isEmpty &&
        d.entities.all (·.state == .fixed) && d.values.size == 4) (reprStr d)
      check s!"{ending} statements" (d.entities.map (textAt y ·.range?) ==
        #["let a ← point \"A\"", "let b ← point \"Bé\"", "let ab ← segment \"AB\" a b"] &&
        d.constraints.map (textAt y ·.range?) ==
          #["fix a 0 0", "horizontal ab", "distance a b /- ∀ -/ (root 2 + 5)"]) (reprStr d)
      check s!"{ending} dimension" (d.constraints.map (textAt y ·.dimension?) ==
        #["-", "-", "(root 2 + 5)"]) (reprStr (d.constraints.map (textAt y ·.dimension?)))
      check s!"{ending} new statements" (d.insert? == some (6, 10, 2)) (reprStr d.insert?)
    sketch 1 fun d => check s!"{ending} free" (d.exact && d.freedom == 1 &&
      d.entities.map (·.state) == #[.fixed, .free] && d.entities.map (·.var) == #["a", "b"] &&
      d.places.map (fun p => (p.point, textAt y p.range?, textAt y p.x?, textAt y p.y?)) ==
        #[(1, "place b 3 (7/2)", "3", "(7/2)")]) (reprStr d)
    sketch 2 fun d => check s!"{ending} conflict" (!d.exact && !d.refusal.isEmpty &&
      d.constraints.map (·.state) == #[.fixed, .fixed, .fixed, .conflict] &&
      d.constraints.map (·.repeats) == #[false, false, true, false]) (reprStr d)
    sketch 3 fun d => check s!"{ending} statements beside a loop"
      (d.entities.map (textAt y ·.range?) == #["let a ← point \"A\"", "-", "-",
        "let q ← point \"Q\""] && d.constraints.map (textAt y ·.range?) ==
        #["-", "-", "fix q 1 2"]) (reprStr d)
    sketch 5 fun d => check s!"{ending} a sketch that is no block is not changed"
      (d.insert?.isNone && d.entities.all (·.range?.isNone)) (reprStr d)
    sketch 0 fun d => check s!"{ending} an open chain has no outline"
      (d.outlines.isEmpty && d.entities.all (!·.construction)) (reprStr d)
    -- the triangle runs as its first segment does, and against the two others
    sketch 7 fun d => do
      check s!"{ending} outlines" (d.outlines == #[#[(4, true), (6, false), (5, false)],
        #[(7, true)]]) (reprStr d.outlines)
      check s!"{ending} construction" (d.entities.map (textAt y ·.marked?) ==
        Array.replicate 8 "-" ++ #["construction l"] &&
        d.entities.map (·.construction) == Array.replicate 8 false ++ #[true]) (reprStr d)
    match ← ask kept y (.cadSketch 7 (decls[6]?.getD .anonymous)) with
    | .error e => check s!"{ending} sorry" ((e.splitOn "sorryAx").length > 1) e
    | _ => check s!"{ending} sorry" false "answered"
    -- a drag: the point follows on its circle, and an overtaken move is not worked out
    let bits := fun (z : Float) => z.toBits
    let drag := fun (n p : Nat) (a b : Float) =>
      ask kept y (.cadDrag 7 decls[1]! 0 n p (bits a) (bits b))
    for (n, a, b) in [(1, 3, 3), (2, 4, 1), (5, -2, 4)] do
      match ← drag n 1 a b with
      | .cadDrag m values note =>
        let v := values.map Float.ofBits
        let far := (v[2]! * v[2]! + v[3]! * v[3]!).sqrt
        check s!"{ending} move {n}" (m == n && note.isEmpty && (far - 5).abs < 1e-6 &&
          (v[2]! * b - v[3]! * a).abs < 1e-3) s!"{v}"
      | .error e => check s!"{ending} move {n}" false e
      | _ => check s!"{ending} move {n}" false "another answer"
    -- three moves wait while another is worked out: only the last is worked out
    let waiting ← kept.drag.atomically do
      let before ← kept.asked.get
      let mut tasks := #[]
      for n in [6, 7, 8] do
        tasks := tasks.push (← IO.asTask (prio := .dedicated) (drag n 1 1 1))
        while (← kept.asked.get) < before + tasks.size do IO.sleep 1
      return tasks
    let answers ← waiting.mapM fun t => return (← IO.ofExcept t.get)
    let numbers := answers.map fun | .cadDrag n .. => n | _ => 0
    check s!"{ending} overtaken moves" (numbers == #[0, 0, 8] &&
      answers.toList.take 2 == [.error SketchAnswer.overtaken, .error SketchAnswer.overtaken]) ""
    match ← drag 1 0 9 9 with
    | .cadDrag _ values _ =>
      check s!"{ending} a fixed point stays"
        ((Float.ofBits values[0]!).abs < 1e-6 && (Float.ofBits values[1]!).abs < 1e-6) ""
    | _ => check s!"{ending} a fixed point stays" false "no answer"
    match ← ask kept y (.cadDrag 7 `nothing 0 1 0 0 0) with
    | .error _ => pure ()
    | _ => check s!"{ending} a drag of no sketch" false "answered"
  out.get

/-- The messages of `#sketch` and the answers of the worker for a file. -/
def messages (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "sketch file, messages" failures

/-! ## A drag in compiled code -/

/-- Drag each point of each sample, as it is and with a constraint taken out, in small steps. -/
def run (check : Check) : IO Unit := do
  for (name, s) in SketchStates.samples do
    let mut times : Array Support.Span := #[]
    let mut bad := ""
    for k in [0:s.constraints.length + 1] do
      let s := { s with constraints := s.constraints.eraseIdx k }
      let .ok start := Sketch.Numeric.drawing s | bad := s!"{bad} no drawing without {k}"; continue
      unless start.usable do continue
      let l := Sketch.Numeric.layout s
      for p in (List.range s.entities.length).filter s.isPoint do
        let mut x := start.values
        let (a, b) := l.point x p
        for n in [1:4] do
          let to := (a + 0.05 * n.toFloat, b + 0.03 * n.toFloat)
          let (r, time) ← Support.timeOfPure fun _ =>
            Sketch.Numeric.preview s x (some (p, to)) (stop := Sketch.Numeric.quick)
          let ok := match r with
            | .ok v => v.visible.values.all Float.isFinite && v.visible.values.size == x.size
            | .error _ => false
          unless ok do bad := s!"{bad} point {p} without {k}"
          times := times.push time
          if let .ok v := r then x := v.visible.values
    check s!"sketch drag: {name} gives finite numbers at every move" (bad.isEmpty && !times.isEmpty)
      bad
    let worst := Support.Span.largest times
    Support.loadBoundTime check s!"sketch drag: a move of {name} takes under a quarter of a second"
      worst (.ofMs 250) (strict := true)
    if (← IO.getEnv "IDEIL_SKETCH_TIMES").isSome then
      let mean := Support.Span.sum times / max times.size 1
      Support.say note!"{name}: {times.size} moves, mean {mean.usText} µs, worst {worst.usText} µs"

end LeanTests.SketchFile
