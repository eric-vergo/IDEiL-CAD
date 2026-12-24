/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Ribbon
import Ideil.UI.RunCore
import Ideil.UI.RunDisk

/-!
# Export STEP

`File: Export STEP…` writes the solid that the CAD view shows as a STEP file:

* of a part of several bodies the file holds those that the view shows, each as a solid with its
  name. The message and the dialog say how many of them that is;
* it asks for the path (`stepPrompt`), next to the document unless the user says another;
* the view asks its CAD worker for the file (`Cad.Ask.step`), and the shell writes it with the
  checked write of a user file. A file that is there is replaced only after a question;
* a dialog says what became of it (`resultLines`). leancad reads each file that it makes back and
  compares it with the solid. The dialog says "checked" only when that comparison left nothing open.
  Else it says "not checked" and what was left open. A refusal says why, and no file is written.
-/

namespace Ideil.UI

open Ideil.Core

namespace RunCadExport

/-- The title of the question for the path. -/
def stepPrompt : String := "Export STEP to (a path; Enter writes, Esc cancels)"

/-- The path that the answer `answer` names, or why it names none: relative paths are under the
workspace root, `.step` is added when there is no extension, and another extension than `.step` or
`.stp` is refused, so the answer cannot name a source file. -/
def stepPath (s : State) (answer : String) : Except String System.FilePath :=
  let a := answer.trimAscii.toString
  if a.isEmpty then .error "Export cancelled: empty path" else
  let ext := ((a : System.FilePath).extension.getD "").toLower
  if ext.isEmpty then .ok (RunDisk.saveAsPath s (a ++ ".step"))
  else if ext == "step" || ext == "stp" then .ok (RunDisk.saveAsPath s a)
  else .error "Not exported: the name of a STEP file ends in .step or .stp"

/-- The size `n` in bytes, in words. -/
def sizeText (n : Nat) : String :=
  if n < 1000 then s!"{n} bytes" else if n < 1000000 then s!"{n / 1000} kB"
  else s!"{n / 1000000}.{n / 100000 % 10} MB"

/-- The headline of the result `r`, for the message line and the title of the dialog. -/
def headline (path : System.FilePath) (r : Cad.StepEnd) : String :=
  let name := path.fileName.getD path.toString
  match r with
  | .written _ _ left _ =>
    if left.isEmpty then s!"{name}: written and checked" else s!"{name}: written, not checked"
  | .taken _ => s!"{name} already exists"
  | .refused _ => s!"{name}: not written"

/-- How many of the bodies the file of `e` holds, in words; empty for a single solid. -/
def countText (e : Cad.Export) : String :=
  if e.bodies == 0 then "" else if e.only.isEmpty then s!"all {e.bodies} bodies"
  else s!"{e.only.size} of {e.bodies} bodies"

/-- What the dialog says of the result `r` of the export `e?`. "Checked" is said only of a file
whose comparison with the solid left nothing open. -/
def resultLines (path : System.FilePath) (r : Cad.StepEnd) (e? : Option Cad.Export := none) :
    Array String :=
  let count := (e?.map countText).getD ""
  let which := if count.isEmpty then #[] else
    #[s!"The file holds {count}" ++ (if e?.any (!·.only.isEmpty) then ", the ones that the view \
      showed" else "") ++ ". The names of the bodies are not a part of the check."]
  match r with
  | .written bytes places left fitted =>
    #[s!"{path} ({sizeText bytes})"] ++ which ++ #[""] ++
    (if left.isEmpty then
      #[s!"Checked: leancad read the file back and compared it with the numbers \
        that it holds for {if count.isEmpty then "this solid" else "these solids"}. They agree \
        within 1.E{-places} mm."]
    else
      #["Not checked." ++ (if fitted then s!" The edges fit within 1.E{-places} mm, but the \
          surfaces were not compared with the solid. Left open:" else
          " leancad read the file back and found nothing that contradicts the solid, but it could \
          not decide:")] ++ left.map ("- " ++ ·))
  | .taken _ => #[]
  | .refused why => #["No STEP file was written.", RunCad.shownWords why]

/-- The question of an export onto `p`, where the file `found` is. -/
def replaceDialog (src p : System.FilePath) (found : Found) : Dialog :=
  { title := "Export STEP",
    body := #[s!"“{p.fileName.getD p.toString}” already exists. Do you want to replace it?",
      "Replacing it will overwrite its current contents."],
    buttons := #[("Replace", .exportStep src p found), ("Cancel", .cancel)], sel := 1 }

end RunCadExport

namespace State

/-- Has the CAD view of `src` write the STEP file of the solid it shows to `p`, when `found` is what
is there. -/
def startStep (s : State) (src p : System.FilePath) (found : Recorded) : State × Array Cmd :=
  let pane? := (s.allDocs.find? (·.kind == .cad src)).map (·.cad)
  match pane? with
  | none => s.say "Not exported: the CAD view is closed"
  | some pane =>
    match pane.pick with
    | none => s.say "Not exported: the picture shows no solid"
    | some decl =>
      if pane.outOfDate then
        s.say "Not exported: the picture is not yet of the text as it is now. Try again when it is"
      else
        let scene? := pane.scene.filter (·.decl == decl)
        let all := ((scene?.map (·.scene.bodies)).getD #[]).map (·.name)
        let shown := all.filter (!pane.hidden.contains ·)
        if scene?.isNone && !pane.hidden.isEmpty then
          s.say "Not exported: the bodies are not drawn yet. Try again when they are"
        else if shown.isEmpty && !all.isEmpty then
          s.say "Not exported: all bodies are hidden"
        else
          let e : Cad.Export :=
            { version := pane.version, decl, path := p, found, bodies := all.size
              only := if shown.size == all.size then #[] else shown }
          let what := match RunCadExport.countText e with | "" => "" | t => t ++ " to "
          ((s.modifyCad src ({ · with exporting := some e })).withMessage
            s!"Exporting {what}{p.fileName.getD p.toString}…", #[.redraw])

/-- What became of the STEP file for `path` (`AppMsg.cadStepped`): a question about a file that is
there, or the result in a dialog. While another dialog or list is open, the message line has it. -/
def cadSteppedMsg (s : State) (src : System.FilePath) (sid n : Nat) (path : System.FilePath)
    (r : Cad.StepEnd) : State × Array Cmd :=
  let e? := ((s.allDocs.find? (·.kind == .cad src)).bind (·.cad.exporting)).filter (·.path == path)
  let s := s.modifyCad src fun p =>
    let p := if p.exporting.any (·.path == path) then { p with exporting := none } else p
    if sid != p.sid || p.asking != some n then p else { p with asking := none }
  let s := s.withMessage (RunCadExport.headline path r)
  if s.overlay.isSome then (s, #[.redraw]) else
  let d : Dialog := match r with
    | .taken found => RunCadExport.replaceDialog src path found
    | _ => { title := "Export STEP: " ++ RunCadExport.headline path r,
             body := RunCadExport.resultLines path r e?, buttons := #[("OK", .cancel)] }
  (s.openDialog d, #[.redraw])

end State

namespace RunCadExport

/-- `File: Export STEP…` (see the module docstring). -/
def exportStep (s : State) : State × Array Cmd :=
  if let some why := Ribbon.needs? s .cadExportStep then s.say why else
  let src? := (s.cur.kind.cadSrc?).orElse fun _ => s.otherCur?.bind (·.kind.cadSrc?)
  match src? with
  | none => s.say "Export STEP needs a CAD view with a solid"
  | some src =>
    match s.pickAccepted? with
    | none =>
      let near := s.absPath (src.withExtension "step")
      ((s.openQuickPick (.input stepPrompt fun _ => some .cadExportStep)
        (query := near.toString)).withInputRow "[Export]", #[])
    | some ans =>
      let s := { s with pickAccepted? := none }
      match stepPath s ans with
      | .error why => s.say why
      | .ok p => s.startStep src p .absent

/-- The command of the export. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .cadExportStep => some (exportStep s)
  | _ => none

end RunCadExport

end Ideil.UI
