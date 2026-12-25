/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Std.Data.HashMap
import Ideil.Engine.Protocol
import Ideil.Rt.IO
import Ideil.Rt.SharedRuntime

/-!
# The CAD worker's answers

A CAD worker is an engine worker started with `--cad` (`Ideil.Engine.Worker.Args.cad`). It
elaborates its document as every worker does, with `#cad` set to record its solids without
evaluating them (`workerOptions`), and it answers the CAD requests `Req.cadSolids`, `Req.cadScene`
and `Req.cadPicture` of the protocol from the environment of that elaboration. The other CAD
requests are answered in the same way by `Ideil.Engine.LinksAnswer`, `Ideil.Engine.SketchAnswer`,
`Ideil.Engine.LoftAnswer` and `Ideil.Engine.FeatureAnswer`, which use the checks of this module.

* It answers only for the version that the request names, and only when its engine states that
  version as finished (`EngineStatus.finished`) before and after it reads the environment and the
  text, and the text it holds is that version's (`envAt`). Any other state is an error answer;
  the supervisor never takes an answer for another version.
* It evaluates through the entry points of the `cadview` package (`CadView.Cad.View`), found by
  name in the document's environment, and only when each is declared in the module of its name, one
  of `entryModules`, with the type that the caller states (`evalEntry`): IDEiL links neither leancad
  nor `cadview`, and the file's own import of `CadView` brings them. A scene or a picture is made
  only of a solid that a `#cad` command of the document recorded, or of a definition of the
  document that is a solid; both only when `#cad` would evaluate it.
* It evaluates a solid in the environment after the command that declares it (`envOf`). The
  engine keeps the commands before an edit, so what was computed for a solid serves again after an
  edit below it.
* The offsets of a record count the bytes of the text that Lean reads, the document with its line
  endings made LF. The worker turns them into lines and columns of that text (`positions`), which
  are those of the document, and gives no range for an offset that does not fall on a character.
* It writes a scene or a picture into the folder that the request names, as a file named by the
  SHA-256 of its bytes (`writeAnswer`), through a temporary file created exclusively and renamed
  into place, and answers with the hash. It writes nothing else.

leancad's computations cannot be stopped. The worker never bounds them itself: its supervisor
(`Ideil.Project.CadWorker`) ends the whole process when an answer would be stale or late.

## Main definitions

* `Ideil.Engine.CadAnswer.workerOptions`: the options of a CAD worker's elaboration.
* `Ideil.Engine.CadAnswer.answer`: the handler of the CAD requests.
-/

namespace Ideil.Engine.CadAnswer

open Lean Protocol

/-- The document as the worker holds it: its version and its text as the editor gave it. -/
abbrev Doc := IO (Nat × String)

/-- The options of a CAD worker's elaboration: the project's, with `#cad` and `#sketch` set to
record their solids and sketches without evaluating them (`cad.evaluate` and `sketch.evaluate`, set
as `weak.` so that a file that does not import `CadView` or `SketchView` is not refused for an
unknown option). -/
def workerOptions (project : LeanOptions) : LeanOptions :=
  ⟨(project.values.insert `weak.cad.evaluate (.ofBool false)).insert `weak.sketch.evaluate
    (.ofBool false)⟩

/-- The module of the `cadview` package that declares the entry points. -/
def viewModule : Name := `CadView.Cad.View

/-- The modules whose definitions may be entry points. -/
def entryModules : Array Name := #[viewModule, `CadView.Cad.Source,
  `CadView.Cad.SeveralView, `CadView.Cad.LoftKind, `CadView.Cad.Feature, `CadView.Cad.Write,
  `CadView.Cad.SeveralStep, `CadView.Cad.Print, `CadView.Cad.Picks, `SketchView.View]

/-- The types of the entry points' arguments and results. -/
def tc (n : Name) : Expr := .const n []

/-- `α × β` of two types of `Type`. -/
def prodT (a b : Expr) : Expr := mkApp2 (.const ``Prod [.zero, .zero]) a b

/-- `Array α` of a type of `Type`. -/
def arrayT (a : Expr) : Expr := mkApp (.const ``Array [.zero]) a

/-- `Except String α` of a type of `Type`. -/
def exceptT (a : Expr) : Expr := mkApp2 (.const ``Except [.zero, .zero]) (tc ``String) a

/-- `BaseIO α` of a type of `Type`. -/
def baseIOT (a : Expr) : Expr := mkApp (tc ``BaseIO) a

/-- The arrow `a → b`. -/
def arrowT (a b : Expr) : Expr := .forallE `x a b .default

/-- The type of `CadView.Cad.View.solids`:
`Lean.Environment → Array (Lean.Name × Nat × Nat × Bool)`. -/
def solidsType : Expr :=
  arrowT (tc ``Lean.Environment)
    (arrayT (prodT (tc ``Lean.Name) (prodT (tc ``Nat) (prodT (tc ``Nat) (tc ``Bool)))))

/-- The type of `CadView.Cad.SeveralView.scene`: `Lean.Environment → Lean.Options → Lean.Name →
Nat → Array (UInt64 × UInt64) → Bool → BaseIO (Except String ByteArray)`. -/
def sceneType : Expr :=
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <| arrowT (tc ``Lean.Name) <|
    arrowT (tc ``Nat) <| arrowT (arrayT (prodT (tc ``UInt64) (tc ``UInt64))) <|
      arrowT (tc ``Bool) <| baseIOT <| exceptT (tc ``ByteArray)

/-- The type of `CadView.Cad.SeveralView.picture`. The arguments after the declaration give
the viewing and up directions, pixel count, scene bytes and the names of the hidden bodies. -/
def pictureType : Expr :=
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <| arrowT (tc ``Lean.Name) <|
    arrowT (arrayT (tc ``Float)) <| arrowT (tc ``Nat) <| arrowT (tc ``ByteArray) <|
      arrowT (arrayT (tc ``String)) <| baseIOT <|
        exceptT (prodT (tc ``ByteArray) (prodT (arrayT (tc ``Float)) (tc ``String)))

/-- Why the constant `n` of `env` is not an entry point of type `ty`, or `none` when it is one: it
must be declared in the module that its name begins with, one of `entryModules`, with exactly the
type `ty` (binder names aside). -/
def entryRefusal (env : Environment) (n : Name) (ty : Expr) : Option String :=
  match env.find? n with
  | none => some s!"{n} is not in this file's environment: the file does not import {n.getRoot}"
  | some info =>
    let home := (env.getModuleIdxFor? n).bind fun i => env.allImportedModuleNames[i.toNat]?
    let want := n.getPrefix
    if !entryModules.contains want || home != some want then
      some s!"{n} is not the one of the module {want}"
    else if info.type != ty then some s!"{n} does not have the type that IDEiL evaluates"
    else none

/-- The value of the entry point `n` of `env` as an `α`, after `entryRefusal` found it of type
`ty`, which must be the type of `α`. -/
unsafe def evalEntryUnsafe (α : Type) (env : Environment) (n : Name) (ty : Expr) :
    Except String α := do
  if let some why := entryRefusal env n ty then throw why
  env.evalConst α {} n

/-- The value of the entry point `n` of `env` as an `α` (`evalEntryUnsafe`). The caller passes the
`ty` that states the type of `α`; the check of the declared type against it is what makes the
evaluation sound. -/
@[implemented_by evalEntryUnsafe]
opaque evalEntry (α : Type) (env : Environment) (n : Name) (ty : Expr) :
    Except String α

/-- The error answer when the worker does not hold `version` fully elaborated. -/
def notReady (version : Nat) : String :=
  s!"the CAD worker does not hold version {version} of the document fully elaborated"

/-- The elaborated document of the worker at `version` and its text, when the engine states
that version as finished before and after it reads them, and the text the worker holds is that
version's; else the error answer (`notReady`). -/
def elabAt (eng : Engine) (doc : Doc) (version : Nat) :
    IO (Except String (Ideil.Kernel.ElabResult × String)) := do
  let s0 ← eng.status
  let some r ← eng.elabResult | return .error (notReady version)
  let (v, text) ← doc
  let s1 ← eng.status
  if s0.finished != some version || s1.finished != some version || v != version then
    return .error (notReady version)
  return .ok (r, text)

/-- The environment after the last command of the document that `elabAt` gives, and its text. -/
def envAt (eng : Engine) (doc : Doc) (version : Nat) :
    IO (Except String (Environment × String)) :=
  return (← elabAt eng doc version).map fun (r, text) => (r.finalEnv, text)

/-- The environment after the command of `r` that declares `decl`, which holds all that `decl` can
use; the last one when no command declares it. -/
def envOf (r : Ideil.Kernel.ElabResult) (decl : Name) : Environment :=
  ((r.commands.find? (·.env.contains decl)).map (·.env)).getD r.finalEnv

/-- The positions in `lf` of the byte offsets `offs`: line and column (codepoints), both from 0.
An offset past the end of `lf`, or inside a character, has none. One pass over the text. -/
def positions (lf : String) (offs : Array Nat) : Std.HashMap Nat Pos := Id.run do
  let want := (offs.qsort (· < ·)).toList
  -- (offsets still wanted, line, column, byte offset of the next character, found)
  let step := fun (st : List Nat × Nat × Nat × Nat × Std.HashMap Nat Pos) (c : Char) =>
    let (want, line, col, b, out) := st
    let want := want.dropWhile (· < b)
    let (here, want) := want.span (· == b)
    let out := here.foldl (fun m o => m.insert o ⟨line, col⟩) out
    let b := b + c.utf8Size
    if c == '\n' then (want, line + 1, 0, b, out) else (want, line, col + 1, b, out)
  let (want, line, col, b, out) := lf.foldl step (want, 0, 0, 0, {})
  return (want.filter (· == b)).foldl (fun m o => m.insert o ⟨line, col⟩) out

/-- The type of `SketchView.View.sketches`:
`Lean.Environment → Array (Lean.Name × Nat × Nat)`. -/
def sketchesType : Expr :=
  arrowT (tc ``Lean.Environment) <|
    arrayT (prodT (tc ``Lean.Name) (prodT (tc ``Nat) (tc ``Nat)))

/-- The solids and the sketches that the commands of `env` recorded, in the order of the text: the
definition, the offsets of the term, whether it is the result of an operation, and whether it is a
sketch. A file may import the library of one kind only; one of them must be there. -/
def recorded (env : Environment) : Except String (Array (Name × Nat × Nat × Bool × Bool)) := do
  let sketchEntry := `SketchView.View.sketches
  let sketches ← if (env.find? sketchEntry).isNone then pure #[] else do
    let f ← evalEntry (Environment → Array (Name × Nat × Nat)) env sketchEntry sketchesType
    pure (f env)
  let solidEntry := `CadView.Cad.View.solids
  let solids ←
    if (env.find? solidEntry).isNone && (env.find? sketchEntry).isSome then pure #[] else do
    let f ← evalEntry (Environment → Array (Name × Nat × Nat × Bool)) env solidEntry solidsType
    pure (f env)
  let all := solids.map (fun (d, s, e, r) => (d, s, e, r, false)) ++
    sketches.map fun (d, s, e) => (d, s, e, false, true)
  return all.qsort fun a b => a.2.1 < b.2.1

/-- The answer to `Req.cadSolids version`: solids and sketches. -/
def solidsAt (eng : Engine) (doc : Doc) (version : Nat) : IO Resp := do
  match ← envAt eng doc version with
  | .error e => return .error e
  | .ok (env, text) =>
    match recorded env with
    | .error e => return .error e
    | .ok rs =>
      let pos := positions text.crlfToLf (rs.foldl (fun a (_, s, e, _) => (a.push s).push e) #[])
      return .cadSolids version <| rs.map fun (decl, s, e, result, sketch) =>
        let range? := match pos[s]?, pos[e]? with
          | some a, some b => if s ≤ e then some ⟨a, b⟩ else none
          | _, _ => none
        { decl, range?, result, sketch }

/-- The extension of a scene file. -/
def sceneExt : String := "scene"

/-- The extension of a picture file. -/
def pictureExt : String := "png"

/-- The most pixels each way of a picture that the worker draws. -/
def maxPictureSize : Nat := 1024

/-- Writes `b` into the folder `dir` as the file `<sha256>.<ext>` (`Ideil.Rt.IO.writeDurable`: a
temporary file created exclusively with mode 0600, renamed into place) and gives the hash. Throws
when `dir` is not an absolute path of a folder, or the system gives no SHA-256. -/
def writeAnswer (dir : System.FilePath) (ext : String) (b : ByteArray) : IO String := do
  unless dir.isAbsolute && (← Ideil.Rt.IO.isDir dir) do
    throw (IO.userError s!"{dir} is not a folder for the CAD worker's files")
  let sha := Ideil.Rt.sha256Bytes b
  if sha.length != 64 then throw (IO.userError "no SHA-256 on this system")
  discard <| Ideil.Rt.IO.writeDurable (dir / s!"{sha}.{ext}") b
  return sha

/-- Keep at most the last scene for the worker, keyed by version, solid and hash. -/
abbrev Scenes := IO.Ref (Option (Nat × Name × String × ByteArray))

/-- The division count the editor uses when requesting a scene. -/
def viewDivisions : Nat := 1000

/-- The resolutions at which the editor asks for a scene, coarse first
(`Ideil.UI.Cad.Load.steps`). -/
def viewSteps : Array Nat := #[250, viewDivisions]

/-- Encode a scene through the type-checked plugin entry point: of a part of several bodies, all of
it, or without the bodies that `have_` names and those that would take long (`whole` false). -/
def sceneBytes (env : Environment) (decl : Name) (divisions : Nat)
    (have_ : Array (UInt64 × UInt64) := #[]) (whole : Bool := true) :
    IO (Except String ByteArray) := do
  match evalEntry (Environment → Options → Name → Nat → Array (UInt64 × UInt64) → Bool →
      BaseIO (Except String ByteArray)) env `CadView.Cad.SeveralView.scene sceneType with
  | .error e => return .error e
  | .ok f => f env {} decl divisions have_ whole

/-- The answer to `Req.cadScene version decl dir divisions have_ whole`. -/
def sceneAt (cache : Scenes) (eng : Engine) (doc : Doc) (version : Nat) (decl : Name)
    (dir : System.FilePath) (divisions : Nat) (have_ : Array (UInt64 × UInt64)) (whole : Bool) :
    IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    match ← sceneBytes env decl divisions have_ whole with
    | .error e => return .error e
    | .ok b =>
      let sha256 ← writeAnswer dir sceneExt b
      cache.set (some (version, decl, sha256, b))
      return .cadFile { version, sha256, bytes := b.size }

/-- Recover the exact scene after the supervisor has replaced an idle worker. The GUI
still holds the previous worker's bytes. Recompute at the editor's deviations and compare
their hash before using any point. A custom deviation needs a matching cached scene. -/
def pictureScene (cache : Scenes) (env : Environment) (version : Nat) (decl : Name)
    (hash : String) : IO (Except String ByteArray) := do
  if hash.isEmpty then return .ok .empty
  if let some (v, d, h, bytes) ← cache.get then
    if v == version && d == decl && h == hash then return .ok bytes
  if hash.utf8ByteSize != 64 then return .error "invalid scene hash"
  let mut why := "the scene for this picture changed"
  for n in viewSteps do
    match ← sceneBytes env decl n with
    | .error e => why := e
    | .ok b =>
      if Ideil.Rt.sha256Bytes b == hash then
        cache.set (some (version, decl, hash, b))
        return .ok b
  return .error why

/-- The answer to `Req.cadPicture`. A picture with edges requires the very scene
the worker sent. Do not open any path supplied as a scene identifier. -/
def pictureAt (cache : Scenes) (eng : Engine) (doc : Doc) (version : Nat) (decl : Name)
    (dir : System.FilePath) (way : Array UInt64) (size : Nat) (sceneHash : String)
    (hidden : Array String) : IO Resp := do
  if way.size != 6 then return .error "a picture needs a direction and an up vector"
  if size == 0 || size > maxPictureSize then
    return .error s!"a picture is 1 to {maxPictureSize} pixels each way"
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    let scene ← match ← pictureScene cache env version decl sceneHash with
      | .error e => return .error e
      | .ok b => pure b
    match evalEntry (Environment → Options → Name → Array Float → Nat → ByteArray → Array String →
        BaseIO (Except String (ByteArray × Array Float × String))) env
          `CadView.Cad.SeveralView.picture pictureType with
    | .error e => return .error e
    | .ok f =>
      match ← f env {} decl (way.map Float.ofBits) size scene hidden with
      | .error e => return .error e
      | .ok (b, frame, marks) =>
        return .cadFile
          { version, sha256 := ← writeAnswer dir pictureExt b, bytes := b.size,
            frame := frame.map Float.toBits, sceneHash, marks }

/-- The handler of the requests for solids, scenes and pictures, `none` for any other request. -/
def answer (cache : Scenes) (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadSolids v => some (solidsAt eng doc v)
  | .cadScene v decl dir n have_ whole => some (sceneAt cache eng doc v decl dir n have_ whole)
  | .cadPicture v decl dir way size h hidden =>
    some (pictureAt cache eng doc v decl dir way size h hidden)
  | _ => none

end Ideil.Engine.CadAnswer
