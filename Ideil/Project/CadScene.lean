/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Decode
import Ideil.Project.CadWorker

/-!
# A CAD worker's scene, decoded

The bytes of a scene answer (`Ideil.Project.CadWorker.Answer`), already checked against their hash,
decoded with the bounded decoder of the scene format (`CadView.Scene.decode`, its default caps).
The hash ties the bytes to the worker's answer, not to anything trusted: the worker runs the
folder's code, so every check of the decoder applies.

The other answers come as JSON and are checked here in the same way: every index is a place of the
list it counts, every list has a cap, every number is finite, and every range is a range of the
document (`checkLinks`, `checkSketch`, `checkLoft`).

## Main definitions

* `Ideil.Project.CadWorker.Answer.scene`: the scene of an answer.
* `Ideil.Project.CadWorker.Session.links`: which source text made each face of a scene.
* `Ideil.Project.CadWorker.Session.sketch`, `Ideil.Project.CadWorker.Session.drag`: a sketch, and
  its numbers while a point is dragged.
* `Ideil.Project.CadWorker.Session.loft`: the kinds that a loft can have.
-/

namespace Ideil.Project.CadWorker

/-- The scene of the answer `a` (`CadView.Scene.decode`), or why there is none: `a` is a picture
or a STEP file, or the decoder refuses its bytes. -/
def Answer.scene (a : Answer) : Except String CadView.Scene :=
  match a.kind with
  | .scene .. =>
    match CadView.Scene.decode a.bytes with
    | .ok s => .ok s
    | .error e => .error s!"the CAD worker's scene is refused: {e.text}"
  | .picture .. => .error "a picture, not a scene"
  | .step .. => .error "a STEP file, not a scene"

open Ideil.Engine Ideil.Engine.Protocol

/-- The most bytes of a key, a name or a sentence in an answer about links or a sketch. -/
def maxTextBytes : Nat := 4096

/-- True if `r` is a range of the text whose lines are `lines`, its start not after its stop. -/
def rangeIn (lines : Array String) (r : Range) : Bool :=
  posIn lines r.start && posIn lines r.stop && compare r.start r.stop != .gt

/-- The links `l` with each range kept only when it is one of `text`, or why they are refused: a
list is too long, a text is too large, or a place is outside its list. The range of a piece in
another module is kept as it is; whoever opens that module's file checks it there. -/
def checkLinks (text : String) (l : CadLinks) : Except String CadLinks := do
  if l.parts.size > maxLinkParts then throw "too many pieces of source"
  for h : i in [0:l.parts.size] do
    let p := l.parts[i]
    if p.key.utf8ByteSize > maxTextBytes then throw "a key is too long"
    if p.parent?.any (· ≥ i) then throw "a piece lies in one that does not come before it"
  for f in l.faces do
    if f.size > maxLinksPerFace then throw "too many pieces of source for one face"
    if f.any (· ≥ l.parts.size) then throw "a face names a piece that is not there"
  if l.made.size != l.faces.size || (l.made.zip l.faces).any (fun (n, f) => n > f.size) then
    throw "a face has fewer pieces than made it"
  let lines := (text.splitOn "\n").toArray
  let parts := l.parts.map fun p =>
    if p.module?.isSome then p else { p with range? := p.range?.filter (rangeIn lines) }
  return { l with parts }

/-- The number of values of an entity in `CadSketchData.values`. -/
def valuesOf : CadEntityKind → Nat
  | .point => 2
  | .circle | .arc => 1
  | .line | .segment => 0

/-- The number of points that an entity names. -/
def pointsOf : CadEntityKind → Nat
  | .point => 0
  | .line | .segment => 2
  | .circle => 1
  | .arc => 3

/-- True if every number of `values`, binary64 words, is finite. -/
def finiteValues (values : Array UInt64) : Bool := values.all fun b => (Float.ofBits b).isFinite

/-- The words of the choices between two points. -/
def sideWords : List String := ["east", "west", "north", "south"]

/-- The words of the choices about a point and the line through two others. -/
def turnWords : List String := ["left", "right", "ahead", "behind"]

/-- The sketch `d` with each range kept only when it is one of `text`, or why it is refused: a list
is too long, a text is too large, a place is outside its list, or the numbers are not finite or not
as many as the entities need. -/
def checkSketch (text : String) (d : CadSketchData) : Except String CadSketchData := do
  let n := d.entities.size
  if n > maxSketchParts || d.constraints.size > maxSketchParts ||
      d.places.size > maxSketchParts then
    throw "the sketch has too many parts"
  let long (t : String) : Bool := t.utf8ByteSize > maxTextBytes
  if long d.refusal || long d.crossed || d.entities.any (fun e => long e.name || long e.var) ||
       d.constraints.any (long ·.text) then
    throw "a text of the sketch is too long"
  for e in d.entities do
    if e.points.size != pointsOf e.kind then throw "an entity has a wrong number of points"
    unless e.points.all fun i => d.entities[i]?.any (·.kind == .point) do
      throw "an entity names a point that is not there"
  if d.constraints.any fun c => c.entities.size > n || c.entities.any (· ≥ n) then
    throw "a constraint names an entity that is not there"
  if d.keep.size > maxSketchParts then throw "the sketch has too many parts"
  unless d.keep.all fun (w, ps) => (if sideWords.contains w then ps.size == 2 else
      turnWords.contains w && ps.size == 3) &&
      ps.all fun i => d.entities[i]?.any (·.kind == .point) do
    throw "a choice of the sketch is not one that IDEiL knows"
  unless d.places.all fun p => d.entities[p.point]?.any (·.kind == .point) do
    throw "a place names a point that is not there"
  if d.values.size != d.entities.foldl (fun k e => k + valuesOf e.kind) 0 then
    throw "the sketch has a wrong number of values"
  unless finiteValues d.values do throw "a value of the sketch is not a finite number"
  unless (d.frame.isEmpty || d.frame.size == 12) && finiteValues d.frame do
    throw "the plane of the sketch is not three directions at a point"
  -- an entity is in one outline or open chain, once
  let round := d.outlines.flatten ++ d.opens.flatten
  if round.size > n || round.any (fun (i, _) => !d.entities[i]?.any fun e =>
      e.kind != .point && e.kind != .line) then
    throw "an outline names an edge that is not there"
  let lines := (text.splitOn "\n").toArray
  let keep (r? : Option Range) : Option Range := r?.filter (rangeIn lines)
  let entities := d.entities.map fun e =>
    { e with range? := keep e.range?, marked? := keep e.marked? }
  let constraints := d.constraints.map fun c =>
    { c with range? := keep c.range?, dimension? := keep c.dimension? }
  let places := d.places.map fun p =>
    { p with range? := keep p.range?, x? := keep p.x?, y? := keep p.y? }
  let insert? := d.insert?.filter fun (a, b, col) => a ≤ lines.size && b ≤ lines.size && col ≤ 256
  return { d with entities, constraints, places, insert?, plane? := keep d.plane? }

/-- The text of the range `r` of the lines `lines`, its line endings made LF. -/
def textIn (lines : Array String) (r : Range) : String :=
  let part (i : Nat) : String :=
    let l := lines.getD i ""
    let l := if i == r.stop.line then (l.take r.stop.col).toString else l
    let l := if i == r.start.line then (l.drop r.start.col).toString else l
    if i < r.stop.line && l.endsWith "\r" then (l.dropEnd 1).toString else l
  "\n".intercalate ((List.range' r.start.line (r.stop.line + 1 - r.start.line)).map part)

/-- The choices `l` for a loft, or why they are refused: the range of the call is not one of `text`
or has another text than the worker says, there are too many choices, or a text is too large. -/
def checkLoft (text : String) (l : CadLoftData) : Except String CadLoftData := do
  if l.choices.size > maxLoftChoices then throw "the loft has too many choices"
  if l.choices.any fun c => [c.id, c.title, c.why?.getD "", c.newText].any
      (·.utf8ByteSize > maxTextBytes) then throw "a text of the loft is too long"
  let lines := (text.splitOn "\n").toArray
  unless rangeIn lines l.range && rangeIn lines ⟨l.call, l.range.start⟩ do
    throw "the call of the loft is not in the document"
  if textIn lines l.range != l.oldText then
    throw "the call of the loft is not the one in the document"
  return l

/-- An answer about the document at its newest version `v`: `req v` sent to the worker within `ms`,
and `take` of the response with the text of that version. The answer counts only while the document
is at that version, trust permits its folder and the worker's settings hold. -/
def Session.answerOf {α : Type} (s : Session) (req : Nat → Req) (ms : Nat) (what : String)
    (take : Resp → Nat → String → Except String α) : IO (Except String α) := s.newest do
  let (r, v) ← match ← s.ready with | .ok x => pure x | .error e => return .error e
  match ← s.ask r v (req v) ms what true with
  | .error e => return .error e
  | .ok resp =>
    if let some why ← s.refusal then return .error why
    if let some why ← s.settingsWarning? then return .error why
    let d ← s.doc.get
    if d.version != v then return .error staleText
    return take resp v d.text

/-- Which source text made each face of the scene `hash` of `decl`, checked (`checkLinks`). -/
def Session.links (s : Session) (decl : Lean.Name) (hash : String) :
    IO (Except String CadLinks) :=
  s.answerOf (.cadLinks · decl hash) s.cfg.lateMs "links to the source" fun resp v text =>
    match resp with
    | .cadLinks l =>
      if l.version != v || l.decl != decl || l.sceneHash != hash then .error staleText
      else checkLinks text l
    | _ => .error "the CAD worker gave another answer"

/-- The sketch `decl` of the document, checked (`checkSketch`). -/
def Session.sketch (s : Session) (decl : Lean.Name) : IO (Except String CadSketchData) :=
  s.answerOf (.cadSketch · decl) s.cfg.lateMs "sketch" fun resp v text =>
    match resp with
    | .cadSketch d =>
      if d.version != v || d.decl != decl then .error staleText else checkSketch text d
    | _ => .error "the CAD worker gave another answer"

/-- The kinds that the loft `decl` of the document can have, checked (`checkLoft`). -/
def Session.loft (s : Session) (decl : Lean.Name) : IO (Except String CadLoftData) :=
  s.answerOf (.cadLoft · decl) s.cfg.lateMs "kinds of the loft" fun resp v text =>
    match resp with
    | .cadLoft l =>
      if l.version != v || l.decl != decl then .error staleText else checkLoft text l
    | _ => .error "the CAD worker gave another answer"

/-- The edits `e` of `text` as the editor takes them, or why they are refused
(`Core.Cad.editsRefusal?`), or a text of them is too long. -/
def checkEdits (text : String) (e : CadEdits) : Except String Core.Cad.FeatureEdits := do
  if [e.select, e.title, e.note].any (·.utf8ByteSize > maxTextBytes) then
    throw "a text of the change is too long"
  let edits := e.edits.map fun x =>
    { start := ⟨x.range.start.line, x.range.start.col⟩
      stop := ⟨x.range.stop.line, x.range.stop.col⟩, oldText := x.oldText, newText := x.newText :
      Core.Cad.SourceEdit }
  if let some why := Core.Cad.editsRefusal? (text.splitOn "\n").toArray edits then throw why
  return { version := e.version, edits, select := e.select, title := e.title, note := e.note }

/-- The edits of the document that do `edit`, checked (`checkEdits`). -/
def Session.edits (s : Session) (edit : Core.Cad.FeatureEdit) :
    IO (Except String Core.Cad.FeatureEdits) :=
  s.answerOf (.cadEdit · edit) s.cfg.lateMs "change of the features" fun resp v text =>
    match resp with
    | .cadEdits e => if e.version != v then .error staleText else checkEdits text e
    | _ => .error "the CAD worker gave another answer"

/-- The numbers of the sketch `decl` after the move `serial` of its point `point` to `(x, y)`, two
binary64 words, with the version of the document they are of and what the solver says. -/
def Session.drag (s : Session) (decl : Lean.Name) (serial point : Nat) (x y : UInt64) :
    IO (Except String (Nat × Array UInt64 × String)) :=
  s.answerOf (.cadDrag · decl serial point x y) s.cfg.lateMs "moved sketch" fun resp v _ =>
    match resp with
    | .cadDrag n values note =>
      if n != serial then .error "the CAD worker answered another move of the point"
      else if values.size > 2 * maxSketchParts || !finiteValues values then
        .error "a value of the sketch is not a finite number"
      else if note.utf8ByteSize > maxTextBytes then .error "a text of the sketch is too long"
      else .ok (v, values, note)
    | _ => .error "the CAD worker gave another answer"

end Ideil.Project.CadWorker
