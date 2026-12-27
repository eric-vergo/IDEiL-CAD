/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Json
import Ideil.Engine.FeatureJson
import Ideil.Engine.Types

/-!
# Worker protocol

The wire format between the supervised engine and its worker process. `ideil-engine --serve`
(`Ideil.Engine.Worker`) runs the embedded engine in a child process, and `Ideil.Engine.Supervised`
drives it. There is one JSON object on each line (`Json.compress` never writes a newline), over
`Ideil.Rt.IO` pipes:

* from parent to child: `{"id":n,"req":<Req>}`;
* from child to parent: `{"id":n,"resp":<Resp>}`, and `{"notify":<Notify>}`, which the parent did
  not ask for.

## Main definitions

* `Req`, `Resp`, `Notify`: the requests, their answers, and the pushes of the worker that the parent
  did not ask for.
* `ReqMsg`, `Msg`: one line in each direction, with `encodeLine` and `decodeLine`.
* `WireTokens`: semantic tokens flattened to numbers.
* `importKey`: the import header with comments and layout dropped. It decides when the supervised
  engine replaces its worker.

## Implementation notes

Each `Engine` field is one `Req` constructor, answered by one `Resp` constructor. A new field adds
one of each, one case in `Worker.query` (or `Worker.serve` for a mutation), and one line in
`Supervised`.

`Req.autoBlueprint` is a request that is not an `Engine` field. The worker answers it through the
handler that its caller gives to `Worker.serve` (`EngineMain`), because the extractor is in the
Project layer. `Ideil.Project.AutoBlueprint` sends it to a worker that it starts for that request
only.

`Req.cadSolids`, `Req.cadScene`, `Req.cadPicture`, `Req.cadLinks`, `Req.cadSketch`, `Req.cadDrag`,
`Req.cadLoft`, `Req.cadFeatures`, `Req.cadState`, `Req.cadPicks`, `Req.cadEdit`, `Req.cadStep` and
`Req.cadPrint` are not `Engine` fields either. Only a CAD worker (`ideil-engine --serve --cad`,
`Ideil.Engine.CadAnswer`, `LinksAnswer`, `SketchAnswer`, `LoftAnswer`, `FeatureAnswer`,
`WriteAnswer`, `StepAnswer`, `PrintAnswer`) answers them; the supervisor of the CAD worker
(`Ideil.Project.CadWorker`) sends them through `Supervised.Handle`.

`status` and `diagnostics` are not requested. The worker pushes them (`Notify.status`,
`Notify.diagnostics`), and the parent keeps copies of them in refs. Thus, they do not block.

`seq` in the notifications is the number of mutations (`openDoc`, `update`, `refresh`) that the
worker applied when it read the state. The parent drops pushes that are older than its last
mutation. Thus, an old `busy = false` never writes over the `busy = true` that the parent set on
`update`.

The JSON of `Req`, `Resp` and `Notify` is the derived `ToJson` and `FromJson`. Thus, a new name for
a constructor or a parameter changes the wire format. The types about
the features of a part are of the core; `Ideil.Engine.FeatureJson` writes and reads them.
-/

namespace Ideil.Engine.Protocol

open Lean

/-- A request from the supervised engine to its worker. There is one constructor for each `Engine`
field, except `status` and `diagnostics` (pushed as `Notify`) and `restart`. (The supervised engine
restarts with a new worker, because a process never frees an imported environment.)

* The worker runs the mutations `openDoc`, `update` and `refresh` in order on its reader thread, and
  answers `Resp.unit`.
* The worker answers `shutdown`, and then ends.
* Each other request is a query, which runs on its own thread. -/
inductive Req where
  /-- `Engine.openDoc`. The answer is `Resp.unit`. -/
  | openDoc (path : System.FilePath) (text : String)
  /-- `Engine.update`. The answer is `Resp.unit`. -/
  | update (version : Nat) (text : String)
  /-- `Engine.refresh`. The answer is `Resp.unit`. -/
  | refresh (version : Nat) (text : String)
  /-- `Engine.goalsAt`. The answer is `Resp.goals`. -/
  | goalsAt (pos : Pos)
  /-- `Engine.waitIdle`. The answer is `Resp.bool`. -/
  | waitIdle (timeoutMs : Nat)
  /-- Shuts down the engine of the worker, and exits with code 0 after the answer `Resp.unit`. -/
  | shutdown
  /-- `Engine.hoverAt`. The answer is `Resp.hover`. -/
  | hoverAt (pos : Pos)
  /-- `Engine.definitionAt`. The answer is `Resp.locations`. -/
  | definitionAt (pos : Pos)
  /-- `Engine.completionsAt`. The answer is `Resp.completions`. -/
  | completionsAt (pos : Pos) (maxItems resolveTop : Nat)
  /-- `Engine.semanticTokens`. The answer is `Resp.tokens`. -/
  | semanticTokens
  /-- `Engine.symbols`. The answer is `Resp.symbols`. -/
  | symbols
  /-- `Engine.referencesAt`. The answer is `Resp.ranges`. -/
  | referencesAt (pos : Pos)
  /-- `Engine.renameAt`. The answer is `Resp.edits`. -/
  | renameAt (pos : Pos) (newName : String)
  /-- `Engine.goalsStructuredAt … (spans := spans)`. The answer is `Resp.structured`. -/
  | goalsStructuredAt (pos : Pos) (width : Nat) (spans : Bool)
  /-- `Engine.declStatus`. The answer is `Resp.declStatus`. -/
  | declStatus
  /-- `Engine.auditDecls`. The answer is `Resp.audit`. -/
  | auditDecls (text? : Option String)
  /-- `Engine.verify`. The answer is `Resp.verdict`. -/
  | verify (text : String) (checker : Ideil.Kernel.Verify.Checker) (timeoutMs : Nat)
  /-- `Engine.hoverGoalTerm`. The answer is `Resp.goalHover`. -/
  | hoverGoalTerm (pos : Pos) (goalIdx : Nat) (part : GoalPart) (line col width : Nat)
  /-- `Engine.codeActionsAt`. The answer is `Resp.codeActions`. -/
  | codeActionsAt (range : Range)
  /-- `Engine.evalScratch`. The answer is `Resp.scratch`. -/
  | evalScratch (text : String)
  /-- `Engine.inputs` of the part `scope`. The answer is `Resp.inputs`. -/
  | inputs (scope : InputsScope)
  /-- `Engine.loadedLibs`. The answer is `Resp.libs`. -/
  | loadedLibs
  /-- `Engine.loadedModules`. The answer is `Resp.modules`. -/
  | loadedModules
  /-- Not an `Engine` field: the auto-blueprint extraction (`Ideil.Project.AutoBlueprintCore`), sent
  to a worker started for it only. The file `request` holds the `Request` as JSON. The worker
  imports its modules (which runs their initializers), reads their declarations and writes the
  result to the file that the request names. The answer is `Resp.autoBlueprint`, or `Resp.error`
  from a worker that cannot do the extraction. -/
  | autoBlueprint (request : System.FilePath)
  /-- Not an `Engine` field: the solids of the CAD worker's document at `version`, one for each
  `#cad` command. The answer is `Resp.cadSolids`, or `Resp.error` when the worker's document is not
  at `version` fully elaborated, or the worker is not a CAD worker. -/
  | cadSolids (version : Nat)
  /-- Not an `Engine` field: the scene of the solid `decl` (`CadSolid.decl`) of the CAD worker's
  document at `version`, written into `dir`. The deviation is one of `divisions` equal parts of
  the longest side of the recipe box. The answer is `Resp.cadFile` (a file
  `<sha256>.scene`), or `Resp.error` as for `cadSolids`, or with why the solid has no scene. For a
  part of several bodies, `have_` are the keys of the bodies whose geometry the asker has: the scene
  leaves these out. Without `whole` it can also leave out bodies that would take long; the asker
  then asks again. -/
  | cadScene (version : Nat) (decl : Lean.Name) (dir : System.FilePath) (divisions : Nat)
      (have_ : Array (UInt64 × UInt64) := #[]) (whole : Bool := true)
  /-- The picture of `decl` in the CAD document at `version`. The six words of `way` give
  the viewing and up directions as binary64 bits. Write a square PNG in `dir` and return
  its frame and visibility marks for the scene with hash `sceneHash` (empty for no scene). The
  bodies named in `hidden` are not in the picture.
  The answer is `Resp.cadFile` or `Resp.error` as for `cadScene`. -/
  | cadPicture (version : Nat) (decl : Lean.Name) (dir : System.FilePath) (way : Array UInt64)
      (size : Nat) (sceneHash : String) (hidden : Array String := #[])
  /-- Not an `Engine` field: which source text made each face of the solid `decl` of the CAD
  worker's document at `version`. `sceneHash` names the scene whose faces the answer counts. The
  answer is `Resp.cadLinks`, or `Resp.error` as for `cadSolids`, or when the scene is another. -/
  | cadLinks (version : Nat) (decl : Lean.Name) (sceneHash : String)
  /-- Not an `Engine` field: the sketch `decl` (`CadSolid.sketch`) of the CAD worker's document at
  `version`. The answer is `Resp.cadSketch`, or `Resp.error` as for `cadSolids`. -/
  | cadSketch (version : Nat) (decl : Lean.Name)
  /-- Not an `Engine` field: the numbers of the sketch `decl` when its point `point` is pulled to
  `(x, y)`, two binary64 words. `drag` names the drag: its first move starts from the numbers of the
  document, and each other one from those of the move before. `serial` counts the moves; a move that
  a newer one overtook need not be answered with its own numbers. The answer is `Resp.cadDrag`, or
  `Resp.error`. -/
  | cadDrag (version : Nat) (decl : Lean.Name) (drag serial point : Nat) (x y : UInt64)
  /-- Not an `Engine` field: the kinds that the loft of the solid `decl` of the CAD worker's
  document at `version` can have. The answer is `Resp.cadLoft`, or `Resp.error` as for `cadSolids`,
  or with why its kind cannot be changed. -/
  | cadLoft (version : Nat) (decl : Lean.Name)
  /-- Not an `Engine` field: the commands and the features of the CAD worker's document at `version`
  (`Ideil.Core.Cad.Features`). Nothing is evaluated for it. The answer is `Resp.cadFeatures`, or
  `Resp.error` as for `cadSolids`. -/
  | cadFeatures (version : Nat)
  /-- Not an `Engine` field: what leancad gives for the feature `decl` of the CAD worker's document
  at `version`. It is evaluated only when `#cad` would evaluate it. The answer is `Resp.cadState`,
  or `Resp.error` as for `cadSolids`. -/
  | cadState (version : Nat) (decl : Lean.Name)
  /-- Not an `Engine` field: the picks that mean the edges and faces of the solid `decl` of the CAD
  worker's document at `version`, in the order of its scene. The answer is `Resp.cadPicks`, or
  `Resp.error` as for `cadSolids`. -/
  | cadPicks (version : Nat) (decl : Lean.Name)
  /-- Not an `Engine` field: the edits of the CAD worker's document at `version` that do `edit`. The
  answer is `Resp.cadEdits`, or `Resp.error` as for `cadSolids`, or with why it is not done. -/
  | cadEdit (version : Nat) (edit : Core.Cad.FeatureEdit)
  /-- Not an `Engine` field: the STEP files of the solid `decl` of the CAD worker's document at
  `version`, written into `dir`, with `name` as the name of the product. Of a part of several bodies
  they hold those named in `only`, or all of them when that is empty; `joined` asks for one file
  with all of them, else there is one for each. The answer is `Resp.cadPrints` (files
  `<sha256>.step`, each with `CadPrintFile.step?`), or `Resp.error` as for `cadSolids`, or with why
  there are no such files. -/
  | cadStep (version : Nat) (decl : Lean.Name) (dir : System.FilePath) (name : String)
      (only : Array String) (joined : Bool)
  /-- Not an `Engine` field: the files for a 3D printer of the solid `decl` of the CAD worker's
  document at `version`, written into `dir`, with `name` as the title. They are 3MF files when
  `threeMf` holds, else STL files. `deviation` is the binary64 word of the wanted accuracy in
  millimetres. `only` names the bodies of a part of several, all of them when it is empty, and
  `joined` asks for one file with all of them, else there is one for each. The answer is
  `Resp.cadPrints` (files `<sha256>.<ext>`), or `Resp.error` as for `cadSolids`, or with why there
  are no such files. -/
  | cadPrint (version : Nat) (decl : Lean.Name) (dir : System.FilePath) (name : String)
      (threeMf : Bool) (deviation : UInt64) (only : Array String) (joined : Bool)
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The most entries of `CadStepCheck.left`. -/
def maxStepLeft : Nat := 64

/-- What leancad's check of a STEP file against its solid gave (`Req.cadStep`). A file that
contradicts its solid is not written. -/
structure CadStepCheck where
  /-- The accuracy of the check: 10 to the power `-places`, in the unit of the file. -/
  places : Int
  /-- What the check did not show. Only when it is empty is the file checked against the solid. -/
  left : Array String := #[]
  /-- True when the check showed that the edges fit, and did not compare the surfaces. -/
  fitted : Bool := false
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- A file for a 3D printer (`Req.cadPrint`) or a STEP file (`Req.cadStep`). -/
structure CadPrintFile where
  /-- The name of the body that it holds, empty for a file with the whole part. -/
  body : String
  /-- The SHA-256 of the bytes that the worker wrote, as in `CadFile`. -/
  sha256 : String
  /-- The number of its triangles, `0` for a STEP file. -/
  triangles : Nat := 0
  /-- What a user needs to know first of a file for a printer, one line for each body. -/
  brief : Array String := #[]
  /-- What else a user is told of it, a sentence or two in each entry. -/
  words : Array String := #[]
  /-- The check of a STEP file, `none` for a file for a printer. -/
  step? : Option CadStepCheck := none
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- One solid of the CAD worker's document: one `#cad` command (`Req.cadSolids`). -/
structure CadSolid where
  /-- The definition that holds the command's term: the name that `Req.cadScene` and
  `Req.cadPicture` take. -/
  decl : Lean.Name
  /-- The range of the term in the document, `none` when its offsets do not fall on characters of
  the text that the worker holds. The offsets count the bytes of the text that Lean reads, the
  document with its line endings made LF; the worker turns them into lines and columns of that
  text, which are those of the document. -/
  range? : Option Range
  /-- True when the term is the result of an operation (`LeanKernel.Res LeanKernel.Solid`), false
  when it is a `LeanKernel.Solid`. -/
  result : Bool
  /-- True for a sketch, the definition of a `#sketch` command. -/
  sketch : Bool := false
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- A piece of source text that makes a part of a solid. -/
structure CadLinkPart where
  /-- A key that an edit elsewhere in the file does not change: the definition that holds the
  piece and the piece's place among those of that definition. -/
  key : String
  /-- The module that holds it, `none` for the document itself. -/
  module? : Option Lean.Name := none
  /-- Its range, `none` when its offsets fall on no characters of the text. -/
  range? : Option Range := none
  /-- The piece around it: a smaller place in `CadLinks.parts`. -/
  parent? : Option Nat := none
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The most pieces in an answer to `Req.cadLinks`. -/
def maxLinkParts : Nat := 4096

/-- The most pieces of one face in an answer to `Req.cadLinks`. -/
def maxLinksPerFace : Nat := 64

/-- The answer to `Req.cadLinks`. -/
structure CadLinks where
  /-- The version of the document. -/
  version : Nat
  /-- The solid. -/
  decl : Lean.Name
  /-- The scene whose faces `faces` counts. -/
  sceneHash : String
  /-- The pieces, an outer one before those in it. At most `maxLinkParts`. -/
  parts : Array CadLinkPart
  /-- For each face of the scene, places in `parts`, the innermost first. At most
  `maxLinksPerFace` each. -/
  faces : Array (Array Nat)
  /-- For each face, how many of its pieces, at the start of its list, made it: more than one when
  parts share it, `0` when all that is known is that it was made somewhere inside the first. The
  other pieces are those that the made part went through. -/
  made : Array Nat := #[]
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- What the constraints of a sketch say of one of its entities or constraints. -/
inductive CadSketchState where
  /-- The constraints fix it. -/
  | fixed
  /-- It can still move. -/
  | free
  /-- It takes part in a conflict. -/
  | conflict
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The kind of an entity of a sketch. -/
inductive CadEntityKind where
  /-- A point. -/
  | point
  /-- A line without ends. -/
  | line
  /-- The part of a line between two points. -/
  | segment
  /-- A whole circle. -/
  | circle
  /-- A part of a circle. -/
  | arc
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- An entity of a sketch. -/
structure CadSketchEntity where
  /-- Its kind. -/
  kind : CadEntityKind := .point
  /-- Its name in the source. -/
  name : String := ""
  /-- The variable that its statement binds, for a new statement about it; empty when there is
  none. -/
  var : String := ""
  /-- The places in `CadSketchData.entities` of its points: none for a point; two ends; a centre; a
  centre, start and end. -/
  points : Array Nat := #[]
  /-- For an arc: true when it runs counter-clockwise. -/
  ccw : Bool := true
  /-- Its state. -/
  state : CadSketchState := .free
  /-- The statement that makes it. -/
  range? : Option Range := none
  /-- True for a segment, a circle or an arc that is marked as construction. -/
  construction : Bool := false
  /-- The statement that marks it. -/
  marked? : Option Range := none
  /-- True for an entity that is taken from the part that the sketch lies on. -/
  taken : Bool := false
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- A constraint of a sketch. -/
structure CadSketchConstraint where
  /-- What it says, in the solver's words. -/
  text : String := ""
  /-- The places of the entities it is about. -/
  entities : Array Nat := #[]
  /-- Its state. -/
  state : CadSketchState := .fixed
  /-- True when it repeats what the others fix. -/
  repeats : Bool := false
  /-- The statement. -/
  range? : Option Range := none
  /-- The number in it that a user may change. -/
  dimension? : Option Range := none
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- A `place` statement of a sketch. -/
structure CadSketchPlace where
  /-- The place of its point in `CadSketchData.entities`. -/
  point : Nat := 0
  /-- The statement. -/
  range? : Option Range := none
  /-- Its first number, when both are written out. -/
  x? : Option Range := none
  /-- Its second number, when both are written out. -/
  y? : Option Range := none
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The most entities, the most constraints and the most places in an answer to `Req.cadSketch`. -/
def maxSketchParts : Nat := 4096

/-- The answer to `Req.cadSketch`. -/
structure CadSketchData where
  /-- The version of the document. -/
  version : Nat
  /-- The definition of its `#sketch` command. -/
  decl : Lean.Name
  /-- The entities in the order of the source. -/
  entities : Array CadSketchEntity := #[]
  /-- The constraints in the order of the source. -/
  constraints : Array CadSketchConstraint := #[]
  /-- The places in the order of the source. -/
  places : Array CadSketchPlace := #[]
  /-- The numbers as binary64 words, in the order of the entities: two for a point, one, the radius,
  for a circle or an arc, none for the others. -/
  values : Array UInt64 := #[]
  /-- Degrees of freedom left. -/
  freedom : Int := 0
  /-- The solver's sentence when it refuses, empty when it solves. -/
  refusal : String := ""
  /-- True when the numbers come from the exact solver, false for a numeric fit. -/
  exact : Bool := false
  /-- The line where a new entity is written, the line where a new constraint is, and the column of
  their indentation; `none` when the sketch is not a `sketch do` block of the document. -/
  insert? : Option (Nat × Nat × Nat) := none
  /-- The closed outlines of the sketch: for each one its edges in order, as the place in `entities`
  and whether the outline goes from the start of the entity to its stop. A place in an odd number of
  outlines is in a region of the profile. -/
  outlines : Array (Array (Nat × Bool)) := #[]
  /-- The chains of edges that do not close, in the same form. -/
  opens : Array (Array (Nat × Bool)) := #[]
  /-- Why the edges make no profile, when they do not and the sketch has a solution; else empty. -/
  crossed : String := ""
  /-- The choices that keep the sketch as it is drawn, when the constraints leave several positions:
  the word of each in the source, and its points as places in `entities`. -/
  keep : Array (String × Array Nat) := #[]
  /-- The frame of the plane as binary64 words: its origin, its two directions and its normal, three
  words each. Empty when the plane is not found. -/
  frame : Array UInt64 := #[]
  /-- The plane where the document writes it. -/
  plane? : Option Range := none
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- One choice for a loft (`CadLoftData`). -/
structure CadLoftChoice where
  /-- The name of the choice: the parameter of the call and the key of its value
  (`skin.straight`). -/
  id : String
  /-- Its title. -/
  title : String
  /-- True for a choice that is in force. -/
  now : Bool := false
  /-- Why it cannot be made. -/
  why? : Option String := none
  /-- The new text of the call's arguments; empty when it cannot be made. -/
  newText : String := ""
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The kinds that a loft of the CAD worker's document can have (`Req.cadLoft`). -/
structure CadLoftData where
  /-- The document version. -/
  version : Nat
  /-- The solid. -/
  decl : Lean.Name
  /-- The start of the call that makes the loft. -/
  call : Pos
  /-- The range of the call's arguments, which a choice replaces. -/
  range : Range
  /-- The text of that range, with its line endings made LF. The reader compares it with the
  document, so that a choice never replaces another text. -/
  oldText : String
  /-- The choices. -/
  choices : Array CadLoftChoice := #[]
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- One replacement in the text of the CAD worker's document. -/
structure CadEdit where
  /-- The range that is replaced. -/
  range : Range
  /-- The text of that range, with its line endings made LF. The reader compares it with the
  document, so that an edit never replaces another text. -/
  oldText : String
  /-- The new text. -/
  newText : String
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The edits that change the features of the CAD worker's document (`Req.cadEdit`). -/
structure CadEdits where
  /-- The document version. -/
  version : Nat
  /-- The edits, in the order of the text; no two overlap. -/
  edits : Array CadEdit
  /-- The whole name of the feature to select afterwards; empty for none. -/
  select : String
  /-- What was done. -/
  title : String
  /-- What the user should know. -/
  note : String
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The most choices in a `CadLoftData`. -/
def maxLoftChoices : Nat := 64

/-- A file that the CAD worker wrote for `Req.cadScene` or `Req.cadPicture`. -/
structure CadFile where
  /-- The document version that the file describes. -/
  version : Nat
  /-- The lowercase hexadecimal SHA-256 of the bytes that the worker wrote. The file's name is this
  and the extension of its kind; the reader builds the path from it and its own folder. -/
  sha256 : String
  /-- The number of bytes that the worker wrote. -/
  bytes : Nat
  /-- The frame of a picture, thirteen binary64 words: the directions
  `right`, `up` and `view`, the centre `x` and `y`, `half` and `step`. Empty for a scene. -/
  frame : Array UInt64 := #[]
  /-- The hash of the scene whose points the picture classifies. Empty without a scene. -/
  sceneHash : String := ""
  /-- One ASCII digit per edge point in scene order. A one means visible. -/
  marks : String := ""
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- Semantic tokens flattened to `[line, col, len, kindIdx]*` (a `Token` object per entry is
about five times larger on the wire). -/
structure WireTokens where
  /-- Four numbers per token: line, column, length (codepoints) and the index of its kind in
  `tokenKinds`. -/
  data : Array Nat
  /-- `Tokens.version`. -/
  version : Nat
  /-- `Tokens.coveredThroughLine`. -/
  coveredThroughLine : Nat
  /-- `Tokens.complete`. -/
  complete : Bool
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The token kinds in wire order: a kind's number on the wire is its index here. -/
def tokenKinds : Array TokenKind :=
  #[.keyword, .variable, .property, .function, .sorryLike, .other]

/-- The number of `k` on the wire (its index in `tokenKinds`, or the index of `other` for a kind
that is not listed). -/
def TokenKind.idx (k : TokenKind) : Nat := (tokenKinds.idxOf? k).getD (tokenKinds.size - 1)

/-- `t` flattened for the wire. -/
def WireTokens.ofTokens (t : Tokens) : WireTokens :=
  { data := t.tokens.foldl (init := Array.mkEmpty (4 * t.tokens.size)) fun a k =>
      a.push k.line |>.push k.col |>.push k.len |>.push (TokenKind.idx k.kind)
    version := t.version, coveredThroughLine := t.coveredThroughLine, complete := t.complete }

/-- The tokens back from the wire. An unknown kind number reads as `other`. -/
def WireTokens.toTokens (w : WireTokens) : Tokens := Id.run do
  let mut ts : Array Token := Array.mkEmpty (w.data.size / 4)
  for i in [0:w.data.size / 4] do
    let b := 4 * i
    ts := ts.push { line := w.data[b]!, col := w.data[b+1]!, len := w.data[b+2]!,
                    kind := tokenKinds.getD w.data[b+3]! .other }
  return { tokens := ts, version := w.version, coveredThroughLine := w.coveredThroughLine,
           complete := w.complete }

/-- The worker's answer to one `Req`: the value the embedded engine's field returned. -/
inductive Resp where
  /-- A mutation or `shutdown` was carried out. -/
  | unit
  /-- `waitIdle`'s answer. -/
  | bool (b : Bool)
  /-- `goalsAt`'s answer. -/
  | goals (g : Option Goals)
  /-- `hoverAt`'s answer. -/
  | hover (h : Option HoverInfo)
  /-- `definitionAt`'s answer. -/
  | locations (ls : Array Location)
  /-- `completionsAt`'s answer. -/
  | completions (c : Option Completions)
  /-- `semanticTokens`' answer, flattened. -/
  | tokens (t : Option WireTokens)
  /-- `symbols`' answer. -/
  | symbols (ss : Array Symbol)
  /-- `referencesAt`'s answer. -/
  | ranges (rs : Array Range)
  /-- `renameAt`'s answer. -/
  | edits (es : Option (Array TextEdit))
  /-- `goalsStructuredAt`'s answer. -/
  | structured (g : Option StructuredGoals)
  /-- `declStatus`' answer. -/
  | declStatus (d : Option DeclStatuses)
  /-- The request threw (the exception's text), or was not a query where one was expected. -/
  | error (message : String)
  /-- `auditDecls`' answer. -/
  | audit (a : Option (Array AuditDecl × Nat))
  /-- `verify`'s answer. -/
  | verdict (v : Option Checked)
  /-- `hoverGoalTerm`'s answer. -/
  | goalHover (h : Option GoalTermHover)
  /-- `codeActionsAt`'s answer. -/
  | codeActions (cas : Array CodeAction)
  /-- `evalScratch`'s answer. -/
  | scratch (ds : Array Diagnostic)
  /-- `inputs`' answer. -/
  | inputs (i : InputsState)
  /-- `loadedLibs`' answer: the paths of the libraries. -/
  | libs (paths : Array String)
  /-- `loadedModules`' answer. -/
  | modules (m : Option LoadedModules)
  /-- The answer to `Req.autoBlueprint`. The result is in the file of the request. The answer has
  the counts and timings (ms) of the extraction. -/
  | autoBlueprint (modules declarations importMs extractMs : Nat)
  /-- The answer to `Req.cadSolids`: the solids of the document at `version`, in the order of
  their commands. -/
  | cadSolids (version : Nat) (solids : Array CadSolid)
  /-- The answer to `Req.cadScene` and `Req.cadPicture`: the file that the worker wrote. -/
  | cadFile (f : CadFile)
  /-- The answer to `Req.cadPrint` and `Req.cadStep`: the files that the CAD worker wrote for the
  document at `version`. -/
  | cadPrints (version : Nat) (files : Array CadPrintFile)
  /-- The answer to `Req.cadLinks`. -/
  | cadLinks (l : CadLinks)
  /-- The answer to `Req.cadSketch`. -/
  | cadSketch (s : CadSketchData)
  /-- The answer to `Req.cadDrag`: the numbers after the move `serial`, as `CadSketchData.values`,
  and what the solver says of them (empty when it has nothing to say). -/
  | cadDrag (serial : Nat) (values : Array UInt64) (note : String)
  /-- The answer to `Req.cadLoft`. -/
  | cadLoft (l : CadLoftData)
  /-- The answer to `Req.cadFeatures`. -/
  | cadFeatures (f : Ideil.Core.Cad.Features)
  /-- The answer to `Req.cadState`: the state of `decl` in the document at `version`. -/
  | cadState (version : Nat) (decl : Lean.Name) (state : Ideil.Core.Cad.Built)
  /-- The answer to `Req.cadPicks`: the picks of `decl` in the document at `version`. -/
  | cadPicks (version : Nat) (decl : Lean.Name) (picks : Ideil.Core.Cad.PartPicks)
  /-- The answer to `Req.cadEdit`. -/
  | cadEdits (e : CadEdits)
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- A push from the worker that the parent did not ask for. `seq` is the number of mutations that
the worker applied when it read the state. -/
inductive Notify where
  /-- Sent when `busy`, `progressLine` or `lastError` (or `seq`) changes. The worker polls them
  every 50 ms. -/
  | status (seq : Nat) (s : EngineStatus)
  /-- Sent when the diagnostics (or `seq`) change. When the worker is busy, it sends at most 10 each
  second. -/
  | diagnostics (seq : Nat) (ds : Array Diagnostic)
  /-- The first line of the worker, sent after its engine exists. It tells that the worker is up and
  answers, with its process id. -/
  | hello (pid : Nat)
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- Parent → child line. -/
structure ReqMsg where
  /-- The request id, echoed by the answer's `Msg.resp`. -/
  id : Nat
  /-- The request. -/
  req : Req
  deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- Child → parent line. -/
inductive Msg where
  /-- The answer `r` to request `id` (`{"id":n,"resp":…}`). -/
  | resp (id : Nat) (r : Resp)
  /-- A push (`{"notify":…}`). -/
  | notify (n : Notify)
  deriving BEq, Repr, Inhabited

instance : ToJson Msg where
  toJson
    | .resp id r => Json.mkObj [("id", toJson id), ("resp", toJson r)]
    | .notify n => Json.mkObj [("notify", toJson n)]

instance : FromJson Msg where
  fromJson? j := do
    if let .ok n := j.getObjValAs? Notify "notify" then return .notify n
    return .resp (← j.getObjValAs? Nat "id") (← j.getObjValAs? Resp "resp")

/-- One line, without the trailing newline. -/
def encodeLine {α : Type} [ToJson α] (a : α) : String := (toJson a).compress

/-- One line parsed as JSON and decoded as an `α`. -/
def decodeLine {α : Type} [FromJson α] (s : String) : Except String α := do
  fromJson? (← Json.parse s)

/-! ### Header key (respawn policy) -/

/-- Skips the rest of a nested block comment (its opener already consumed). -/
private partial def skipBlock (depth : Nat) : List Char → List Char × Bool
  | '-' :: '/' :: rest => if depth ≤ 1 then (rest, false) else skipBlock (depth - 1) rest
  | '/' :: '-' :: rest => skipBlock (depth + 1) rest
  | '\n' :: rest => ((skipBlock depth rest).1, true)
  | _ :: rest => skipBlock depth rest
  | [] => ([], false)

/-- Drops whitespace and comments. It also tells if a newline was crossed. -/
private partial def skipWsComments (s : List Char) (nl : Bool := false) : List Char × Bool :=
  match s with
  | '-' :: '-' :: rest => skipWsComments (rest.dropWhile (· != '\n')) nl
  | '/' :: '-' :: rest =>
    let (r, n) := skipBlock 1 rest
    skipWsComments r (nl || n)
  | c :: rest => if c.isWhitespace then skipWsComments rest (nl || c == '\n') else (s, nl)
  | [] => ([], nl)

private def headerWords : List String :=
  ["module", "prelude", "public", "private", "meta", "import", "all"]

private def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '«' || c == '»' || c == '!' || c == '?'
    || c.val > 127

private partial def importWords (s : List Char) (afterImport : Bool) (acc : Array String) :
    Array String :=
  let (s, nl) := skipWsComments s
  let afterImport := afterImport && !nl
  let w := s.takeWhile isNameChar
  if w.isEmpty then acc else
  let ws := String.ofList w
  let rest := s.drop w.length
  if headerWords.contains ws then
    importWords rest (ws == "import" || (afterImport && ws == "all")) (acc.push ws)
  else if afterImport then importWords rest true (acc.push ws)
  else acc

/-- The words of the header (`module`, `public import A.B`, …) with comments and layout dropped. Two
texts with the same key import the same modules. The module names come from the rest of each
`import` line. The key ends at the first other token. -/
def importKey (text : String) : String :=
  " ".intercalate (importWords text.toList false #[]).toList

end Ideil.Engine.Protocol
