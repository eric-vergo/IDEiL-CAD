/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Form.Basic
import Ideil.UI.Ribbon
import Ideil.UI.RunCore
import Ideil.UI.RunDisk

/-!
# What Export for Printing asks and says

`File: Export for Printing…` (`Ideil.UI.RunCadPrint`) opens a form (`CadPrint.spec`): which bodies,
one file or one for each body, STL or 3MF, how fine the triangles are, and where the files go. OK
has the view's CAD worker make the files (`State.startPrint`), while the form stays open and Cancel
stops them. Nothing is written before the user has seen what was found (`CadPrint.madeDialog`), and
a file that is there is replaced only when that question names it.

## Main definitions

* `Ideil.UI.CadPrint.spec`: the form.
* `Ideil.UI.CadPrint.jobOf`: what its values ask for.
* `Ideil.UI.CadPrint.pathsOf`: where the files go.
* `Ideil.UI.CadPrint.madeDialog`: the question before they are written.
* `Ideil.UI.State.startPrint`, `Ideil.UI.State.savePrint`: the requests to the CAD worker.

## References

* `docs/design/cad-print.md`: the files for 3D printing.
-/

namespace Ideil.UI

open Ideil.Core

namespace CadPrint

/-- The operation of the form (`Form.Spec.op`). -/
def formOp : String := "export-print"

/-- The title of the form and of its dialogs. -/
def formTitle : String := "Export for Printing"

/-- What the form says while the files are made. -/
def workText : String :=
  "Making the triangles and checking them. Cancel stops it. Nothing is written yet."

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
`hidden`. `folder` and `name` are where the files go unless the user says another place. -/
def spec (names hidden : Array String) (folder name : String) : Form.Spec :=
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
  let rest : Array Form.Field :=
    #[{ id := "format", label := "Format", kind := .choice #[("3mf", "3MF"), ("stl", "STL")]
        init := .choice "3mf"
        note := "3MF keeps the names and colours of the bodies, and the unit. STL has triangles \
          only, here in millimetres." },
      { id := "accuracy", label := "Accuracy"
        kind := .choice ((accuracies.map fun (i, t, _) => (i, t)).push ("own", "Another number"))
        init := .choice "normal"
        note := "How far the triangles may be from the solid." },
      { id := "own", label := "Millimetres", kind := .number (1 / 100), init := .text "0.02"
        check := ownProblem?, shown := fun vs => vs.choice "accuracy" == "own" },
      { id := "folder", label := "Folder", kind := .line, init := .text folder },
      { id := "name", label := "Name", kind := .line, init := .text name, check := nameProblem?
        note := if several then "One file for each body has the name of the body after it."
          else "" }]
  { op := formOp, title := formTitle, icon := "part-print", fields := which ++ rest }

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

/-- What the values `vs` of the form ask for the definition `decl` with the bodies `names`, of which
the view hides `hidden`. -/
def jobOf (s : State) (decl : Lean.Name) (names hidden : Array String) (vs : Form.Values) :
    Except String Cad.PrintJob := do
  let only ← match vs.choice "bodies" with
    | "shown" =>
      let l := names.filter (!hidden.contains ·)
      if l.isEmpty then throw "All bodies are hidden in the picture."
      pure (if l.size == names.size then #[] else l)
    | "chosen" =>
      let l := ticked names vs
      if l.isEmpty then throw "Tick one body or more."
      pure (if l.size == names.size then #[] else l)
    | _ => pure #[]
  let deviation ← match vs.choice "accuracy" with
    | "own" => match ownProblem? vs, Form.number? (vs.text "own") with
      | none, some x => pure x
      | some why, _ => throw why
      | _, _ => throw "Write a plain number for the accuracy."
    | id => match accuracies.find? (·.1 == id) with
      | some (_, _, x) => pure x
      | none => throw "Choose an accuracy."
  if let some why := nameProblem? vs then throw why
  let threeMf := vs.choice "format" == "3mf"
  let name := (vs.text "name").trimAscii.toString
  let ending := if threeMf then ".3mf" else ".stl"
  let name := if name.toLower.endsWith ending then (name.dropEnd 4).toString else name
  if name.isEmpty then throw "Write a name for the file."
  return { decl, name, folder := folderOf s (vs.text "folder"), threeMf, only
           deviation := (ratFloat deviation).toBits, joined := vs.choice "files" == "joined" }

/-! ### The files -/

/-- `t` as a part of the name of a file: letters, digits, `_`, `-` and full stops stay, any other
character becomes `_`. -/
def fileWord (t : String) : String :=
  String.ofList ((t.toList.take 80).map fun c =>
    if c.isAlphanum || c == '_' || c == '-' || c == '.' then c else '_')

/-- Where the files of `job` go, one for each of `bodies`: the name of the body that a file holds,
or empty for a file with the whole. No two are the same, also where case does not count. -/
def pathsOf (job : Cad.PrintJob) (bodies : Array String) : Array System.FilePath := Id.run do
  let ending := if job.threeMf then "3mf" else "stl"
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
    out := out.push (job.folder / s!"{n}.{ending}")
  return out

/-! ### What the user is told -/

/-- The size `n` in bytes, in words. -/
def sizeText (n : Nat) : String :=
  if n < 1000 then s!"{n} bytes" else if n < 1000000 then s!"{n / 1000} kB"
  else s!"{n / 1000000}.{n / 100000 % 10} MB"

/-- `n` files, in words. -/
def filesText (n : Nat) : String := if n == 1 then "one file" else s!"{n} files"

/-- The question before the files `files` of the view of `src`, made as its change `serial`, are
written: where they go, what each holds, and which files they replace. -/
def madeDialog (src : System.FilePath) (serial : Nat) (files : Array Cad.PrintFile) : Dialog :=
  let old := files.filter (·.found != .absent)
  let folder := ((files[0]?.bind (·.path.parent)).map (·.toString)).getD "."
  let lines := files.flatMap fun f =>
    #["", s!"{f.path.fileName.getD f.path.toString} ({sizeText f.bytes})" ++
      (if f.found == .absent then "" else ", replaces the file that is there")] ++ f.words
  let ask := if old.isEmpty then #[] else
    #["", if old.size == 1 then
        s!"“{(old[0]!.path.fileName).getD ""}” already exists. Replacing it will overwrite its \
          current contents."
      else s!"{old.size} of these files already exist. Replacing them will overwrite their current \
        contents."]
  { title := formTitle
    body := #[s!"Ready to write {filesText files.size} to {folder}. Nothing is written yet."] ++
      lines ++ ask
    buttons := #[(if old.isEmpty then "Write" else "Replace",
      .printSave src serial (files.map (·.found))), ("Cancel", .cancel)]
    sel := if old.isEmpty then 0 else 1 }

/-- What the message line says when the files `paths` are written. -/
def savedText (paths : Array System.FilePath) : String :=
  match paths with
  | #[p] => s!"{p.fileName.getD p.toString}: written"
  | _ =>
    let folder := ((paths[0]?.bind (·.parent)).map (·.toString)).getD "."
    s!"{filesText paths.size} written to {folder}"

/-- The dialog for files of which only `saved` were written, for the reason `why`. -/
def refusedDialog (why : String) (saved : Array System.FilePath) : Dialog :=
  { title := formTitle ++ ": not finished"
    body := #[why] ++ (if saved.isEmpty then #["No file was written."] else
      #["", "These files were written:"] ++ saved.map (·.toString))
    buttons := #[("OK", .cancel)] }

end CadPrint

namespace State

/-- The CAD view of `src`. -/
private def printPane? (s : State) (src : System.FilePath) : Option Cad.Pane :=
  (s.allDocs.find? (·.kind == .cad src)).map (·.cad)

/-- Has the CAD view of the answer `a` of the form make the files that it asks for, with the number
of the change that waits for them, or says why not. -/
def startPrint (s : State) (a : Form.Answer) : Except String (State × Nat) := do
  let some vs := a.values? | throw "Nothing was exported."
  let some p := s.printPane? a.src | throw "The CAD view is closed."
  let some decl := p.pick | throw "The picture shows no solid."
  if a.target? != some decl.toString then
    throw "The picture shows another part now. Open Export for Printing again."
  if p.outOfDate then
    throw "The picture is not yet of the text as it is now. Try again when it is."
  let names := (((p.scene.filter (·.decl == decl)).map (·.scene.bodies)).getD #[]).map (·.name)
  let job ← CadPrint.jobOf s decl names (names.filter (p.hidden.contains ·)) vs
  let serial := p.writings + 1
  return (s.modifyCad a.src fun p =>
    { p with writings := serial, printing := some (serial, .print p.version job) }, serial)

/-- Has the CAD view of `src` write the files that it made as its change `serial`, each when what is
at its path is the one of `found`. -/
def savePrint (s : State) (src : System.FilePath) (serial : Nat) (found : Array Recorded) :
    State × Array Cmd :=
  match s.printPane? src with
  | none => s.say "Not exported: the CAD view is closed"
  | some p =>
    ((s.modifyCad src ({ · with printing := some (serial, .printSave p.version serial found) })
      ).withMessage s!"Writing {CadPrint.filesText found.size}…", #[.redraw])

end State

end Ideil.UI
