/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchView.Record
import SketchView.Text

/-!
# The `#sketch` command

`#sketch s`, for a term `s` of type `Sketch`, evaluates the sketch while the file is elaborated and
says whether it is solved, how many degrees of freedom are left, and which constraints conflict or
repeat the others. A constraint's message stands at its statement when the sketch is a `sketch do`
block: one written in the command itself, or the body of a definition of the same file. Otherwise it
stands at the term. The command decides nothing about a solid made from the sketch: that is for
`#cad`.

A term that rests on `sorry` or on an axiom other than Lean's three standard ones is not evaluated.
Each command leaves a record (`SketchView.Record`), and with `sketch.evaluate` false it does no more
than that: IDEiL's CAD worker evaluates a sketch when a view asks for it.

## Main definitions

* `SketchView.sketchCommand`: the command.
* `SketchView.evalSketch`: the sketch that a definition holds.
-/

/-- Whether `#sketch` evaluates its sketch. -/
register_option sketch.evaluate : Bool := {
  defValue := true
  descr := "whether #sketch evaluates its sketch and says what is fixed, free or in conflict; when \
    false, #sketch only records the sketch, for a tool that evaluates it on request (IDEiL's CAD \
    worker sets it)"
}

/-- How long `#sketch` waits for the solver, in milliseconds. -/
register_option sketch.timeout : Nat := {
  defValue := 15000
  descr := "how long #sketch waits for the solver, in milliseconds, before it says that the sketch \
    is not finished (the solver cannot be stopped, and goes on)"
}

namespace SketchView

open Lean Elab Command Term Meta

/-- The value of the definition `decl` of `env`, a sketch. -/
unsafe def evalSketchUnsafe (env : Environment) (opts : Options) (decl : Name) :
    Except String Sketch := do
  unless (env.find? decl).map (·.type) == some (.const ``Sketch []) do
    throw s!"{decl} is not declared as a sketch"
  env.evalConst Sketch opts decl

/-- The sketch that the definition `decl` of `env` holds, or the error of the evaluation. The type of
the definition is checked first. -/
@[implemented_by evalSketchUnsafe]
opaque evalSketch (env : Environment) (opts : Options) (decl : Name) : Except String Sketch

/-- A name `base_i` that `env` holds neither as it is nor as a twin of the compiler's. -/
partial def freshName (env : Environment) (base : Name) (i : Nat := 1) : Name :=
  let n := base.appendIndexAfter i
  if env.contains n || env.contains (Compiler.mkUnsafeRecName n) then freshName env base (i + 1)
  else n

/-- The value of the task when it ends within `ms` milliseconds. The wait stops early, with an
exception, when the elaboration is cancelled. -/
def awaitFor {α : Type} (t : Task α) (ms : Nat) : CoreM (Option α) := do
  let start ← IO.monoMsNow
  repeat
    Core.checkInterrupted
    if ← IO.hasFinished t then return some t.get
    if (← IO.monoMsNow) - start ≥ ms then return none
    IO.sleep 2
  return none

/-- `#sketch s` says of the sketch `s` whether it is solved, how many degrees of freedom are left, and
which constraints conflict or repeat the others. -/
syntax (name := sketchCommand) "#sketch " term : command

/-- The syntax to put a message at the range `r`. -/
private def atSpan (r : Span) : Syntax := .ofRange ⟨⟨r.start⟩, ⟨r.stop⟩⟩

/-- Say what is known of the sketch: at the statements of its constraints where they are found, and at
the term `t`. -/
private def report (t : Syntax) (j : Judged) (at? : Option Matched) : CoreM Unit := do
  let mut rest := #[]
  for k in [0:j.sketch.constraints.length] do
    let some (note, isError) := constraintNote? j k | continue
    match at?.bind fun m => m.constraints.getD k none with
    | some st =>
      if isError then logErrorAt (atSpan st.range) note else logWarningAt (atSpan st.range) note
    | none => rest := rest.push note
  let (text, isError) := summary j
  let text := "\n".intercalate (text :: rest.toList)
  if isError then logErrorAt t text else logInfoAt t text

/-- The elaborator of `#sketch`. -/
@[command_elab sketchCommand]
def elabSketch : CommandElab := fun stx => liftTermElabM do
  let t := stx[1]
  let e ← withEnableInfoTree true do
    let e ← elabTermEnsuringType t (some (.const ``Sketch []))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if e.hasSyntheticSorry then return
  if e.hasMVar || e.hasFVar then
    throwErrorAt t "#sketch needs a closed term: this one depends on variables or holes"
  let some range := spanOf? t | throwErrorAt t "#sketch needs a term with a place in the source"
  let decl := freshName (← getEnv) ((← getEnv).mainModule ++ `_sketch)
  addAndCompile <| .defnDecl {
    name := decl, levelParams := [], type := .const ``Sketch [], value := e, hints := .opaque,
    safety := .safe }
  let other := (← collectAxioms decl).filter fun a =>
    !(#[``propext, ``Classical.choice, ``Quot.sound].contains a)
  let refused? := if other.isEmpty then none else some
    s!"#sketch does not evaluate this sketch: it rests on \
      {", ".intercalate (other.map toString).toList}, and compiled code relies on such a proof \
      without checking it."
  let block? ← match readBlock (← getFileMap) t, e with
    | some b, _ => pure (some b)
    | none, .const c _ => blockOf c
    | none, _ => pure none
  modifyEnv (recordExt.addEntry · { decl, range, block?, refused? })
  unless sketch.evaluate.get (← getOptions) do return
  if let some why := refused? then throwErrorAt t why
  let (env, opts) := (← getEnv, ← getOptions)
  let ms := sketch.timeout.get opts
  let task := Task.spawn (prio := .dedicated) fun _ => (evalSketch env opts decl).map judge
  match ← awaitFor task ms with
  | none => logWarningAt t m!"The sketch is not finished after {ms} ms, so nothing is said of it. To \
      wait longer: set_option sketch.timeout <milliseconds> in #sketch …"
  | some (.error why) => logErrorAt t m!"#sketch could not evaluate this sketch: {why}"
  | some (.ok j) => report t j (block?.bind (·.match? j.sketch))

end SketchView
