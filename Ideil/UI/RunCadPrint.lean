/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadPrint
import Ideil.UI.RunForm

/-!
# Export STEP and Export for Printing

`File: Export STEP…` and `File: Export for Printing…` open the form of `Ideil.UI.CadPrint` for the
solid or the part that the CAD view shows. When the files are made, the form closes and a dialog
tells what was found of each, before anything is written. A refusal stays in the form as a sentence.
-/

namespace Ideil.UI

open Ideil.Core

/-- An automatic retry keeps the confirmed selection and destination. The replacement
worker must have drawn the same complete scene with the same observed imports. -/
def Cad.Export.retry? (x : Cad.Export) (worker run : Nat) (hash : String)
    (names : Array String) (sameImports : Bool) : Option Cad.Export :=
  if x.retried || !sameImports || hash.isEmpty || hash != x.sceneHash || names != x.names then none
  else some { x with worker, run, retried := true }

namespace State

/-- What became of the files of the export that the change `serial` of the view of `src` asked for
(`AppMsg.cadPrinted`), as the request `n` to the session `sid`. An answer to another request than
the one that the view waits for changes nothing of the export that it waits for. Files of a text
that is not the present one are not offered. -/
def cadPrintedMsg (s : State) (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd) :
    State × Array Cmd := Id.run do
  let waiting := (s.printPane? src).bind (·.printing)
  -- A queued export may still be waiting for the preceding task to release its slot.
  if waiting.any fun x => x.request?.isSome &&
      (x.of.serial != serial || x.of.sid != sid || x.request? != some n) then
    return (s, #[.redraw])
  let s := s.modifyCad src fun p =>
    if sid != p.sid || p.asking != some n then p else { p with asking := none }
  let some x := waiting | return (s, #[.redraw])
  if x.request?.isNone then return (s, #[.redraw])
  let stale? := s.exportStale? src x.of
  let writes := x.ask matches .printSave ..
  if let some why := stale? then
    if !writes then return (s.exportStopped src x.of why, #[.redraw])
  let step := x.of.job.format == .step
  let s := s.modifyCad src ({ · with printing := none })
  let inForm := s.form?.any fun f => f.src == src && f.writing?.any (·.1 == serial)
  let stay (why : String) : State := s.modifyForm ({ · with writing? := none, note := why })
  let show_ (s : State) (d : Dialog) (line : String) : State × Array Cmd :=
    let s := s.withMessage line
    (if s.overlay.isSome then s else s.openDialog d, #[.redraw])
  match r with
  | .redrawn worker run hash names same =>
    if !writes then
      if let some y := x.of.retry? worker run hash names same then
        let st := s.modifyCad src fun p =>
          let scene := p.scene.map fun sc =>
            if sc.version == y.version && sc.decl == y.job.decl &&
                sc.scene.sceneHash == hash then { sc with worker, run } else sc
          { p with scene, printing := some { of := y, ask := .print y.version y.job } }
        return (st, #[.redraw])
    let why := "The CAD worker started again and could not confirm the same picture and imports. \
      Check the new picture and press OK again."
    let st := (s.exportStopped src x.of why).modifyCad src (·.again)
    return (st, #[.redraw])
  | .made files =>
    if s.overlay.isSome then
      let why := "The files were made, but another window was open. Press OK again."
      return if inForm then (stay why, #[.redraw]) else s.say why
    let s := if inForm then s.closeForm else s
    return show_ s (CadPrint.madeDialog step src x.of files)
      s!"{CadPrint.formTitle step}: nothing is written yet"
  | .saved paths =>
    let more := if stale?.isSome then CadPrint.beforeText else ""
    return (s.withMessage (CadPrint.savedText paths ++ more), #[.redraw])
  | .refused why saved =>
    if inForm then return (stay why, #[.redraw])
    -- (that the text changed is the reason, whatever the session says of it)
    let why := match stale? with
      | some w => if saved.isEmpty then CadPrint.droppedText w else why
      | none => why
    return show_ s (CadPrint.refusedDialog why saved) s!"Not exported: {why}"

end State

namespace RunCadPrint

/-- `File: Export STEP…` when `step` holds, else `File: Export for Printing…` (see the module
docstring). `RunFeatureOps.handle` runs it, so that a form with values that are not written is asked
about first. -/
def openExport (step : Bool) (s : State) : State × Array Cmd :=
  if let some why := Ribbon.needs? s (if step then .cadExportStep else .cadExportPrint) then
    s.say why else
  let src? := (s.cur.kind.cadSrc?).orElse fun _ => s.otherCur?.bind (·.kind.cadSrc?)
  match src?, Ribbon.picture? s with
  | some src, some p =>
    match p.pick, p.scene with
    | some decl, some sc =>
      if sc.decl != decl || p.outOfDate then
        s.say "Not exported: the picture is not yet of the text as it is now. Try again when it is"
      else
        let names := sc.scene.bodies.map (·.name)
        let folder := (src.parent.map (·.toString)).getD ""
        s.openForm (CadPrint.spec step names (names.filter (p.hidden.contains ·)) folder
          (src.fileStem.getD "part")) src (target? := some decl.toString)
    | _, _ => s.say "Not exported: the solid is not drawn yet. Try again when it is"
  | _, _ => s.say s!"{CadPrint.formTitle step} needs a CAD view with a solid"

end RunCadPrint

end Ideil.UI
