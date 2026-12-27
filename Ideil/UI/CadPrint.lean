/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Form.Basic
import Ideil.UI.Ribbon
import Ideil.UI.RunCore
import Ideil.UI.RunDisk

/-!
# What the exports of a part ask and say

`File: Export STEP…` and `File: Export for Printing…` (`Ideil.UI.RunCadPrint`) open a form
(`CadPrint.spec`): which bodies, one file or one for each body, and where the files go; for printing
also STL or 3MF, and how fine the triangles are. OK has the view's CAD worker make the files
(`State.startPrint`), while the form stays open and Cancel stops them. leancad reads each STEP file
back and compares it with the solid. The words say "checked" only when that comparison left nothing
open (`CadPrint.stepWords`). Nothing is written before the user has seen what was found
(`CadPrint.madeDialog`), and a file that is there is replaced only when that question names it.

An export belongs to one text, one session of the CAD worker and one request (`Cad.Export`), from OK
to the written files. An edit ends it with a sentence, and an answer that comes later is not used.

## Main definitions

* `Ideil.UI.CadPrint.spec`: the form.
* `Ideil.UI.CadPrint.jobOf`: what its values ask for.
* `Ideil.UI.CadPrint.pathsOf`: where the files go.
* `Ideil.UI.CadPrint.madeDialog`: the question before they are written.
* `Ideil.UI.State.startPrint`, `Ideil.UI.State.savePrint`: the requests to the CAD worker.
* `Ideil.UI.State.exportsFollow`: an export ends when the text or the session is another one.
* `Ideil.UI.CadPrint.review?`: the form when the part has other bodies than those it was filled in
  for.

## References

* `docs/design/cad-print.md`: the files for 3D printing.
* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core

namespace CadPrint

/-- The operation of the form for a 3D printer (`Form.Spec.op`). -/
def formOp : String := "export-print"

/-- The operation of the form for STEP files. -/
def stepOp : String := "export-step"

/-- The title of the form and of its dialogs, for STEP files when `step` holds. -/
def formTitle (step : Bool) : String := if step then "Export STEP" else "Export for Printing"

/-- What the form says while the files are made. -/
def workText : String :=
  "Making the triangles and checking them. Cancel stops it. Nothing is written yet."

/-- What the form says while the STEP files are made. -/
def stepWorkText : String :=
  "Making the files and checking them. Cancel stops it. Nothing is written yet."

/-- What is said when the files that were made are there no more. -/
def goneText : String := "The files are no longer there. Export them again."

/-! ### The form -/

/-- The accuracies to choose from: the id, the words and the number in millimetres. -/
def accuracies : Array (String × String × Rat) :=
  #[("coarse", "Coarse: 0.2 mm", 1 / 5), ("normal", "Normal: 0.05 mm", 1 / 20),
    ("fine", "Fine: 0.01 mm", 1 / 100)]

/-- The id of the check box of the body `name`. -/
def bodyId (name : String) : String := "body:" ++ name

/-- What is wrong with the accuracy that the user wrote. -/
def ownProblem? (vs : Form.Values) : Option String :=
  match Form.number? (vs.text "own") with
  | none => some "Write a plain number, such as 0.02."
  | some x =>
    if x < 1 / 2000 then some "The smallest is 0.0005 mm."
    else if x > 5 then some "The largest is 5 mm." else none

/-- What is wrong with the name of the files. -/
def nameProblem? (vs : Form.Values) : Option String :=
  let t := (vs.text "name").trimAscii.toString
  if t.any fun c => c == '/' || c == ':' || c == '\\' || c.toNat < 32 then
    some "A name has no / and no : in it. The folder has its own field."
  else if t.startsWith "." then some "A name that starts with a full stop hides the file."
  else if t.length > 100 then some "This name is too long." else none

/-- The bodies whose check boxes are on. -/
def ticked (names : Array String) (vs : Form.Values) : Array String :=
  names.filter fun n => vs.flag (bodyId n)

/-- The form for a part with the bodies `names` (empty for a single solid), of which the view hides
`hidden`: for STEP files when `step` holds, else for a 3D printer. `folder` and `name` are where the
files go unless the user says another place. -/
def spec (step : Bool) (names hidden : Array String) (folder name : String) : Form.Spec :=
  let several := names.size > 1
  let which : Array Form.Field := if !several then #[] else
    let some_ := #[("all", s!"All {names.size}")] ++
      (if hidden.isEmpty || hidden.size == names.size then #[] else
        #[("shown", s!"The {names.size - hidden.size} in the picture")]) ++
      #[("chosen", "Some of them")]
    #[{ id := "bodies", label := "Bodies", kind := .choice some_
        init := .choice (if some_.size == 3 then "shown" else "all")
        check := fun vs => if vs.choice "bodies" == "chosen" && (ticked names vs).isEmpty then
          some "Tick one body or more." else none }] ++
    names.map (fun n =>
      { id := bodyId n, label := Cad.shownName (Ideil.Term.Screen.safeText n), kind := .check
        init := .flag (!hidden.contains n), shown := fun vs => vs.choice "bodies" == "chosen" }) ++
    #[{ id := "files", label := "Files"
        kind := .choice #[("each", "One for each body"), ("joined", "One for all")]
        init := .choice "each" }]
  let printer : Array Form.Field := if step then #[] else
    #[{ id := "format", label := "Format", kind := .choice #[("3mf", "3MF"), ("stl", "STL")]
        init := .choice "3mf"
        note := "3MF keeps the names and colours of the bodies, and the unit. STL has triangles \
          only, here in millimetres." },
      { id := "accuracy", label := "Accuracy"
        kind := .choice ((accuracies.map fun (i, t, _) => (i, t)).push ("own", "Another number"))
        init := .choice "normal"
        note := "How far the triangles may be from the solid." },
      { id := "own", label := "Millimetres", kind := .number (1 / 100), init := .text "0.02"
        check := ownProblem?, shown := fun vs => vs.choice "accuracy" == "own" }]
  let place : Array Form.Field :=
    #[{ id := "folder", label := "Folder", kind := .line, init := .text folder },
      { id := "name", label := "Name", kind := .line, init := .text name, check := nameProblem?
        note := if several then "One file for each body has the name of the body after it."
          else "" }]
  { op := if step then stepOp else formOp, title := formTitle step
    icon := if step then "part-export" else "part-print", fields := which ++ printer ++ place }

/-- The bodies that the form with the values `vs` has a check box for, in its order: none for a part
of one body. -/
def boxed (vs : Form.Values) : Array String :=
  vs.filterMap fun (id, _) => if id.startsWith "body:" then some (id.drop 5).toString else none

/-- True when `a` and `b` have the same names, in any order. -/
def sameNames (a b : Array String) : Bool :=
  a.qsort (· < ·) == b.qsort (· < ·)

/-- The bodies among `names` that a form has check boxes for. -/
def choosable (names : Array String) : Array String := if names.size > 1 then names else #[]

/-- What the form says when it has check boxes for `old` and the part has the bodies `names`. -/
def reviewText (old names : Array String) : String :=
  let l (ns : Array String) : String := ", ".intercalate <| ns.toList.map fun n =>
    s!"“{Cad.shownName (Ideil.Term.Screen.safeText n)}”"
  let gone := old.filter (!names.contains ·)
  let new := names.filter (!old.contains ·)
  "The part has other bodies than when you chose." ++
    (if gone.isEmpty then "" else s!" No longer there: {l gone}.") ++
    (if new.isEmpty then "" else s!" New: {l new}.") ++
    " Nothing is exported yet. Look at the form, then press OK again."

/-- What the form says when “those in the picture” are other bodies than when it opened. -/
def shownText : String :=
  "The picture shows other bodies than when you chose. Nothing is exported yet. Look at the form, \
    then press OK again."

/-- The export form `f` for the part as it is now, with the bodies `names` of which the view hides
`hidden`, when its choice of bodies was made about others. It keeps what the user typed and chose. A
body that is new is not ticked. `none` when the choice still holds. -/
def review? (f : Form) (names hidden : Array String) : Option Form := Id.run do
  let vs := f.values
  let old := boxed vs
  let now := choosable names
  let chosen := vs.choice "bodies"
  let sameList := sameNames old now
  let wasShown := old.filter fun n => f.base.flag (bodyId n)
  if sameList && (chosen != "shown" || sameNames wasShown (now.filter (!hidden.contains ·))) then
    return none
  let new := spec (f.spec.op == stepOp) names hidden (f.base.text "folder") (f.base.text "name")
  let kept := vs.filter fun (id, v) => match new.fields.find? (·.id == id) with
    | none => false
    -- (“those in the picture” is no choice any more when none or all are hidden)
    | some d => match d.kind, v with
      | .choice os, .choice c => os.any (·.1 == c)
      | _, _ => true
  let unticked := if chosen != "chosen" then #[] else
    (now.filter (!old.contains ·)).map fun n => (bodyId n, Form.Value.flag false)
  let g := Form.start new f.src (kept ++ unticked) f.srcGen f.target? f.taken
  return some { g with
    base := (Form.start new f.src).values, gen := f.gen + 1
    note := if sameList then shownText else reviewText old names }

/-- The folder that `t` names: `~` is the home folder, and relative ones are under the workspace
root. -/
def folderOf (s : State) (t : String) : System.FilePath :=
  let t := t.trimAscii.toString
  let p : System.FilePath := t
  if p.isAbsolute then p
  else if t == "~" then s.homeDir
  else if t.startsWith "~/" then s.homeDir / (t.drop 2).toString
  else if s.tree.root.toString.isEmpty then s.absPath p else s.tree.root / p

/-- `x` as a binary64 number. -/
private def ratFloat (x : Rat) : Float := Float.ofInt x.num / Float.ofNat x.den

/-- The names selected by the form in scene order. The whole part uses the empty filter. -/
def onlyOf (names hidden : Array String) (vs : Form.Values) : Except String (Array String) :=
  let chosen := vs.choice "bodies"
  let check (l : Array String) (why : String) : Except String (Array String) :=
    if l.isEmpty then .error why else .ok (if l.size == names.size then #[] else l)
  if chosen == "chosen" then check (ticked names vs) "Tick one body or more."
  else if chosen == "shown" then
    check (names.filter (!hidden.contains ·)) "All bodies are hidden in the picture."
  else .ok #[]

/-- The requested distance bound for printing, or zero for STEP. -/
private def deviationOf (step : Bool) (vs : Form.Values) : Except String Rat :=
  if step then pure 0 else match vs.choice "accuracy" with
    | "own" => match ownProblem? vs, Form.number? (vs.text "own") with
      | none, some x => pure x
      | some why, _ => throw why
      | _, _ => throw "Write a plain number for the accuracy."
    | id => match accuracies.find? (·.1 == id) with
      | some (_, _, x) => pure x
      | none => throw "Choose an accuracy."

/-- What the values `vs` of the form, for STEP files when `step` holds, ask for the definition
`decl` with the bodies `names`, of which the view hides `hidden`. -/
def jobOf (s : State) (step : Bool) (decl : Lean.Name) (names hidden : Array String)
    (vs : Form.Values) : Except String Cad.PrintJob := do
  let only ← onlyOf names hidden vs
  let deviation ← deviationOf step vs
  if let some why := nameProblem? vs then throw why
  let format : Cad.FileFormat :=
    if step then .step else if vs.choice "format" == "3mf" then .threeMf else .stl
  let name := (vs.text "name").trimAscii.toString
  let endings := #[s!".{format.extension}"] ++ if step then #[".stp"] else #[]
  let name := match endings.find? (name.toLower.endsWith ·) with
    | some e => (name.dropEnd e.length).toString
    | none => name
  if name.isEmpty then throw "Write a name for the file."
  return { decl, name, folder := folderOf s (vs.text "folder"), format, only
           selected := if only.isEmpty then names else only
           bodies := names.size, deviation := (ratFloat deviation).toBits
           joined := vs.choice "files" == "joined" }

/-! ### The files -/

/-- `t` as a part of the name of a file: letters, digits, `_`, `-` and full stops stay, any other
character becomes `_`. -/
def fileWord (t : String) : String :=
  String.ofList ((t.toList.take 80).map fun c =>
    if c.isAlphanum || c == '_' || c == '-' || c == '.' then c else '_')

/-- Where the files of `job` go, one for each of `bodies`: the name of the body that a file holds,
or empty for a file with the whole. No two are the same, also where case does not count. -/
def pathsOf (job : Cad.PrintJob) (bodies : Array String) : Array System.FilePath := Id.run do
  let mut taken : Array String := #[]
  let mut out := #[]
  for b in bodies do
    let stem := if b.isEmpty || job.joined then job.name else s!"{job.name}-{fileWord b}"
    let mut n := stem
    let mut k := 2
    while taken.contains n.toLower do
      n := s!"{stem}-{k}"
      k := k + 1
    taken := taken.push n.toLower
    out := out.push (job.folder / s!"{n}.{job.format.extension}")
  return out

/-! ### What the user is told -/

/-- The size `n` in bytes, in words. -/
def sizeText (n : Nat) : String :=
  if n < 1000 then s!"{n} bytes" else if n < 1000000 then s!"{n / 1000} kB"
  else s!"{n / 1000000}.{n / 100000 % 10} MB"

/-- `n` files, in words. -/
def filesText (n : Nat) : String := if n == 1 then "one file" else s!"{n} files"

/-- How many of the bodies of its part a file of `job` holds, in a sentence; `none` for a single
solid, and for a file of one body, whose name says it. -/
def countText? (job : Cad.PrintJob) : Option String :=
  if job.bodies ≤ 1 || !job.joined then none
  else if job.only.isEmpty then s!"The file holds all {job.bodies} bodies."
  else s!"The file holds {job.only.size} of {job.bodies} bodies."

/-- What is said of a STEP file of `job`: first in a word, then in lines. leancad's check of it went
to `10 ^ -places` of a millimetre and left `left` open; `fitted`: it showed at least that the edges
fit. "Checked" is said only of a file whose comparison with its solids left nothing open. -/
def stepWords (job : Cad.PrintJob) (places : Int) (left : Array String) (fitted : Bool) :
    Array String × Array String :=
  let solids := if (countText? job).isSome then "these solids" else "this solid"
  let names := if job.bodies == 0 then #[] else
    #["The names of the bodies are not a part of the check."]
  (#[if left.isEmpty then "checked" else "not checked"],
    (countText? job).toArray ++
    (if left.isEmpty then
      #[s!"Checked: leancad read the file back and compared it with the numbers that it holds for \
        {solids}. They agree within 1.E{-places} mm."]
    else
      #["Not checked." ++ (if fitted then s!" The edges fit within 1.E{-places} mm, but the \
          surfaces were not compared with the solid. Left open:" else
          " leancad read the file back and found nothing that contradicts the solid, but it could \
          not decide:")] ++ left.map ("- " ++ ·)) ++ names)

/-- The question before the files `files` of the view of `src`, made for the export `x`, are
written, for STEP files when `step` holds. First stands what a user looks for: where they go, what
each holds in a line, and which files they replace. The other words follow, those that are true of
each file once. -/
def madeDialog (step : Bool) (src : System.FilePath) (x : Cad.Export)
    (files : Array Cad.PrintFile) : Dialog :=
  let old := files.filter (·.found != .absent)
  let folder := ((files[0]?.bind (·.path.parent)).map (·.toString)).getD "."
  let name (f : Cad.PrintFile) : String := f.path.fileName.getD f.path.toString
  let first := files.flatMap fun f =>
    let head := s!"{name f} ({sizeText f.bytes}" ++
      (if f.found == .absent then ")" else ", replaces the file that is there)")
    match f.brief with
    | #[] => #[head]
    | #[b] => #[s!"{head}: {b}"]
    | l => #[head ++ ":"] ++ l.map ("- " ++ ·)
  let ask := if old.isEmpty then #[] else
    #["", if old.size == 1 then
        s!"“{(old[0]!.path.fileName).getD ""}” already exists. Replacing it will overwrite its \
          current contents."
      else s!"{old.size} of these files already exist. Replacing them will overwrite their current \
        contents."]
  -- (the items of a list stay with the line that leads them)
  let lists := files.any (·.words.any (·.startsWith "- "))
  let same := if files.size < 2 || lists then #[] else
    ((files[0]?.map (·.words)).getD #[]).filter fun w => files.all (·.words.contains w)
  let common := if same.isEmpty then #[] else #["", "Each file:"] ++ same
  let own := files.flatMap fun f =>
    let l := f.words.filter (!same.contains ·)
    if l.isEmpty then #[] else
      #["", if files.size < 2 then "Details:" else s!"{name f}:"] ++ l
  { title := formTitle step
    body := #[s!"Ready to write {filesText files.size} to {folder}. Nothing is written yet.", ""] ++
      first ++ ask ++ common ++ own
    buttons := #[(if old.isEmpty then "Write" else "Replace",
      .printSave src x (files.map (·.found))), ("Cancel", .cancel)]
    sel := if old.isEmpty then 0 else 1 }

/-- What the message line says when the files `paths` are written. -/
def savedText (paths : Array System.FilePath) : String :=
  match paths with
  | #[p] => s!"{p.fileName.getD p.toString}: written"
  | _ =>
    let folder := ((paths[0]?.bind (·.parent)).map (·.toString)).getD "."
    s!"{filesText paths.size} written to {folder}"

/-- What is said when an export ended for the reason `why` while its files were being made. -/
def stoppedText (why : String) : String :=
  s!"The export was stopped: {why}. Nothing was written. Press OK to export the part as it is now."

/-- What is said when an export ended for the reason `why` before its files were written. -/
def droppedText (why : String) : String :=
  s!"Nothing was written: {why} after the files were made. Export them again."

/-- What is added to `savedText` when the text changed while the files were written. -/
def beforeText : String := ". This is the part as it was before the last change of the text"

/-- The dialog for files of which only `saved` were written, for the reason `why`. -/
def refusedDialog (why : String) (saved : Array System.FilePath) : Dialog :=
  { title := "Export: not finished"
    body := #[why] ++ (if saved.isEmpty then #["No file was written."] else
      #["", "These files were written:"] ++ saved.map (·.toString))
    buttons := #[("OK", .cancel)] }

end CadPrint

namespace State

/-- The CAD view of `src`. -/
def printPane? (s : State) (src : System.FilePath) : Option Cad.Pane :=
  (s.allDocs.find? (·.kind == .cad src)).map (·.cad)

/-- Why the export `x` of the view of `src` has ended, as a clause: the text is another one, or what
it imports, or the session of the CAD worker, or the view is closed. `none` while its files are
those of the part as it is. -/
def exportStale? (s : State) (src : System.FilePath) (x : Cad.Export) : Option String :=
  match s.printPane? src with
  | none => some "the CAD view was closed"
  | some p =>
    let tabs := s.allDocs.filter fun d => d.kind == .text && d.doc.path == src
    if p.restricted.isSome then some "the folder is not trusted"
    else if p.srcGen != x.gen || p.dueAt.isSome || p.text != x.text ||
        !(tabs.all fun d => some (d.uid, d.editGen) == x.gen) then
      some "the text was changed"
    else if p.version != x.version then some "the file, or what it imports, was changed"
    else if p.sid != x.sid then some "the CAD worker was started again"
    else none

/-- The export `x` of the view of `src` ended for the reason `why` before anything was written: the
form that waits for it says so and keeps its values, else the message line does. -/
def exportStopped (s : State) (src : System.FilePath) (x : Cad.Export) (why : String) : State :=
  let s := s.modifyCad src fun p =>
    if p.printing.any (fun e => decide (e.of = x)) then { p with printing := none } else p
  let note := CadPrint.stoppedText why
  if s.form?.any fun f => f.src == src && f.writing?.any (·.1 == x.serial) then
    { s with form? := s.form?.map ({ · with writing? := none, note }) }
  else s.withMessage note

/-- Ends each export that is not of the part as it is any more (`exportStale?`), with a sentence.
Files that are being written are not begun any more, and their answer tells what was written. The
question before the files are written gives way to a dialog that says why. -/
def exportsFollow (s : State) : State := Id.run do
  let mut s := s
  for d in s.allDocs do
    let some src := d.kind.cadSrc? | continue
    let some x := d.cad.printing | continue
    let some why := s.exportStale? src x.of | continue
    if x.ask matches .printSave .. && x.request?.isSome then
      s := s.modifyCad src ({ · with printing := some { x with stop := true } })
    else s := s.exportStopped src x.of why
  if let some d := s.dialog? then
    if let some (src, x) := d.buttons.findSome? fun
        | (_, .printSave src x _) => some (src, x)
        | _ => none then
      if let some why := s.exportStale? src x then
        let why := CadPrint.droppedText why
        let d := CadPrint.refusedDialog why #[]
        s := ({ s with overlay := none }.withMessage why).openDialog d
  return s

/-- The scene of the solid `decl` that the view `p` shows, when it is of the text as it is. -/
def sceneNow? (p : Cad.Pane) (decl : Lean.Name) : Option Cad.SceneData :=
  if p.outOfDate then none else
  p.scene.filter fun o => o.decl == decl && o.version == p.version

/-- The export form `f` with the bodies that the part has now, for the user to look at, when OK was
pressed on a choice about others (`CadPrint.review?`). -/
def exportReview? (s : State) (f : Form) : Option Form := do
  guard (f.spec.op == CadPrint.formOp || f.spec.op == CadPrint.stepOp)
  let p ← s.printPane? f.src
  let decl ← p.pick
  guard (f.target? == some decl.toString)
  let shape ← sceneNow? p decl
  CadPrint.review? f (shape.scene.bodies.map (·.name)) p.hidden

/-- The export confirmed with OK. Its bodies and worker come from the current scene. -/
def preparePrint (s : State) (a : Form.Answer) : Except String Cad.Export := do
  let some vs := a.values? | throw "Nothing was exported."
  let some p := s.printPane? a.src | throw "The CAD view is closed."
  if p.printing.isSome then throw "An export is already in progress. Wait for it to finish."
  let some decl := p.pick | throw "The picture shows no solid."
  if a.target? != some decl.toString then
    throw "The picture shows another part now. Open the export again."
  if p.outOfDate then
    throw "The picture is not yet of the text as it is now. Try again when it is."
  let some shape := sceneNow? p decl
    | throw "The solid is not drawn, so its bodies are not known. Try again when it is."
  let names := shape.scene.bodies.map (·.name)
  let boxed := CadPrint.boxed vs
  if !CadPrint.sameNames boxed (CadPrint.choosable names) then
    throw (CadPrint.reviewText boxed names)
  let job ← CadPrint.jobOf s (a.op == CadPrint.stepOp) decl names
    p.hidden vs
  let x : Cad.Export := { serial := p.writings + 1, gen := p.srcGen, version := p.version,
                          sid := p.sid, worker := shape.worker, run := shape.run, text := p.text,
                          job, sceneHash := shape.scene.sceneHash
                          divisions := shape.divisions, names }
  if let some why := s.exportStale? a.src x then throw (CadPrint.stoppedText why)
  return x

/-- Requests the files of the export confirmed with OK and returns its serial number. -/
def startPrint (s : State) (a : Form.Answer) : Except String (State × Nat) := do
  let x ← s.preparePrint a
  return (s.modifyCad a.src fun p =>
    { p with writings := x.serial, lastExport := x.serial,
             printing := some { of := x, ask := .print x.version x.job } },
    x.serial)

/-- Has the CAD view of `src` write the files that it made for the export `x`, each when what is at
its path is the one of `found`. They are not written when `x` has ended (`exportStale?`), or when
the view makes others by now. -/
def savePrint (s : State) (src : System.FilePath) (x : Cad.Export) (found : Array Recorded) :
    State × Array Cmd :=
  let refuse (why : String) : State × Array Cmd :=
    ((s.withMessage why).openDialog (CadPrint.refusedDialog why #[]), #[.redraw])
  if let some why := s.exportStale? src x then refuse (CadPrint.droppedText why) else
  if (s.printPane? src).any (fun p => p.printing.isSome || p.lastExport != x.serial) then
    refuse CadPrint.goneText else
  ((s.modifyCad src ({ · with
      printing := some { of := x, ask := .printSave x.version x.serial found } })
    ).withMessage s!"Writing {CadPrint.filesText found.size}…", #[.redraw])

end State

end Ideil.UI
