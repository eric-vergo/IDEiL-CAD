/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPrint
import Ideil.UI.RunForm

/-!
# Export for Printing

`File: Export for Printing…` opens the form of `Ideil.UI.CadPrint` for the solid or the part that
the CAD view shows. When the files are made, the form closes and a dialog tells what was found of
each, before anything is written. A refusal stays in the form as a sentence.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-- What became of the files for a printer that the change `serial` of the view of `src` asked for
(`AppMsg.cadPrinted`). An answer that nobody waits for any more changes nothing. -/
def cadPrintedMsg (s : State) (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd) :
    State × Array Cmd :=
  let pane? := (s.allDocs.find? (·.kind == .cad src)).map (·.cad)
  let waited := pane?.any (·.printing.any (·.1 == serial))
  let s := s.modifyCad src fun p =>
    let p := if waited then { p with printing := none } else p
    if sid != p.sid || p.asking != some n then p else { p with asking := none }
  if !waited then (s, #[.redraw]) else
  let inForm := s.form?.any fun f => f.src == src && f.writing?.any (·.1 == serial)
  let stay (why : String) : State := s.modifyForm ({ · with writing? := none, note := why })
  let show_ (s : State) (d : Dialog) (line : String) : State × Array Cmd :=
    let s := s.withMessage line
    (if s.overlay.isSome then s else s.openDialog d, #[.redraw])
  match r with
  | .made files =>
    if s.overlay.isSome then
      let why := "The files were made, but another window was open. Press OK again."
      if inForm then (stay why, #[.redraw]) else s.say why
    else
      let s := if inForm then s.closeForm else s
      show_ s (CadPrint.madeDialog src serial files) "Export for Printing: nothing is written yet"
  | .saved paths => ((s.withMessage (CadPrint.savedText paths)), #[.redraw])
  | .refused why saved =>
    if inForm then (stay why, #[.redraw]) else
    show_ s (CadPrint.refusedDialog why saved) s!"Not exported: {why}"

end State

namespace RunCadPrint

/-- `File: Export for Printing…` (see the module docstring). -/
def exportPrint (s : State) : State × Array Cmd :=
  if let some why := Ribbon.needs? s .cadExportPrint then s.say why else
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
        s.openForm (CadPrint.spec names (names.filter (p.hidden.contains ·)) folder
          (src.fileStem.getD "part")) src (target? := some decl.toString)
    | _, _ => s.say "Not exported: the solid is not drawn yet. Try again when it is"
  | _, _ => s.say "Export for Printing needs a CAD view with a solid"

/-- The command of the export. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .cadExportPrint => some (exportPrint s)
  | _ => none

end RunCadPrint

end Ideil.UI
