/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Ideil.Rt.Interp.Value
import Ideil.Rt.Interp.Env
import Ideil.Rt.Interp.Eval
import LeanTests.Support.Args

/-!
# Interpreter differential test

`ideil-interp-test`: `Ideil.Rt.Interp` against `Lean.Environment.evalConst`.
Elaborates `tests/interp/corpus.lean` with the frontend, then for every `pNN : String`
evaluates it with Lean's evaluator and with ours, and prints a table and `interp: N/50 match`.
Exit code 1 when fewer than 45 match. `--all` runs that; `--ir NAME` dumps the IR of one
declaration.
-/

open Lean Ideil.Rt

private def elabFile (path : System.FilePath) : IO (Environment × MessageLog) := do
  let src ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← Elab.processHeader header {} messages inputCtx
  let s ← Elab.IO.processCommands inputCtx parserState (Elab.Command.mkState env messages {})
  return (s.commandState.env, s.commandState.messages)

private unsafe def leanEval (env : Environment) (n : Name) : IO (Except String String) := do
  match env.evalConst String {} n with
  | .ok s => return .ok s
  | .error e => return .error e

private def pad (s : String) (n : Nat) : String := s ++ "".pushn ' ' (n - s.length)

private def ms (ns : Nat) : String :=
  let us := ns / 1000
  s!"{us / 1000}.{toString (us % 1000 / 100)}{toString (us % 100 / 10)}"

/-- What the interpreter test can run. -/
def program : LeanTests.Support.Program where
  name := "ideil-interp-test"
  opts := [
    ⟨"--decl NAME…", "the code of these declarations of the corpus"⟩,
    ⟨"--ir NAME", "the code of the declarations whose names start with NAME"⟩,
    ⟨"--depth D", "everything, and the deepest recursion with the depth budget D"⟩
  ]

/-- Runs the comparison and prints the table; exit code 1 when fewer than 45 declarations match. -/
unsafe def main (args : List String) : IO UInt32 := do
  if let some code ← LeanTests.Support.argsAnswered? program args then return code
  if args.isEmpty then return ← program.refuse "nothing is selected"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let corpus := "tests/interp/corpus.lean"
  let (env, msgs) ← elabFile corpus
  let errs := msgs.toList.filter (·.severity == .error)
  unless errs.isEmpty do
    for m in errs do IO.eprintln (← m.toString)
    IO.eprintln "corpus did not elaborate"
    return 2
  if let "--decl" :: ns := args then
    for n in ns do
      IO.println (match IR.findEnvDecl env n.toName with | some d =>
                                                           toString (format
                                                             d) | none => s!"{n}: none")
    return 0
  if let ["--ir", n] := args then
    for d in IR.getDecls env do
      if (toString d.name).startsWith n then IO.println (format d)
    return 0
  let names := (List.range 50).map fun i =>
    let k := i + 1
    s!"p{if k < 10 then "0" else ""}{k}".toName
  let mut ok := 0
  let mut tLean := 0
  let mut tOurs := 0
  IO.println s!"{pad "name" 6}{pad "result" 13}{pad "lean ms" 9}{pad "ours ms" 9}detail"
  for n in names do
    let t0 ← IO.monoNanosNow
    let lr ← leanEval env n
    let t1 ← IO.monoNanosNow
    let our := Interp.evalString env n
    let t2 ← IO.monoNanosNow
    tLean := tLean + (t1 - t0)
    tOurs := tOurs + (t2 - t1)
    let (res, detail) := match lr, our with
      | .ok a, .ok b =>
          if a == b then ("match", a.take 40) else ("MISMATCH", s!"lean {a.quote} ours {b.quote}")
      | .ok _, .error (.unsupported w) => ("unsupported", w)
      | .ok _, .error e => ("error", toString e)
      | .error e, _ => ("lean-error", e)
    if res == "match" then ok := ok + 1
    IO.println
        s!"{pad n.toString 6}{pad res 13}{pad (ms (t1 - t0)) 9}{pad (ms (t2 - t1)) 9}{detail}"
  IO.println s!"total: lean {ms tLean} ms, ours {ms tOurs} ms"
  -- guards: fuel, depth, unsupported extern, and depth headroom
  let guards : List (Name × Interp.Config × String) := [
    (`g01, { fuel := 1_000_000 }, "out of fuel"),
    (`g02, {}, "out of fuel"),
    (`g03, {}, "unsupported: extern Task.spawn"),
    (`g04, {}, "3000")]
  let mut gok := true
  for (n, cfg, want) in guards do
    let got := match Interp.evalString env n cfg with
      | .ok s => s
      | .error e => toString e
    let pass := got == want
    gok := gok && pass
    IO.println s!"guard {n}: {if pass then "ok" else "FAIL"} ({got})"
  -- the default depth budget is safe on a task thread's stack (where the IDE hook runs)
  for prio in [Task.Priority.default, .dedicated] do
    let t ← IO.asTask (prio := prio) (pure (Interp.evalString env `g05 { fuel := 100_000_000 }))
    let got := match t.get with
      | .ok (.ok s) => s
      | .ok (.error e) => toString e
      | .error e => toString e
    let pass := got == "3900"
    gok := gok && pass
    IO.println s!"guard g05 on a task thread: {if pass then "ok" else "FAIL"} ({got})"
  if let ["--depth", d] := args then
    let t ← IO.asTask (prio := .dedicated)
        (pure (Interp.evalString env `g02 { maxDepth := d.toNat!, fuel := 1_000_000_000 }))
    let r := match t.get with | .ok r => r | .error e => .error (.stuck (toString e))
    IO.println s!"depth {d}: {match r with | .ok s => s | .error e => toString e}"
  IO.println s!"interp: {ok}/50 match"
  return if ok ≥ 45 && gok then 0 else 1
