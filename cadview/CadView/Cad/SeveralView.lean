/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.View
import CadView.Scene.Color
import CadView.Scene.Merge

/-!
# The scene and the picture of a part of several bodies

The entry points that IDEiL's CAD worker evaluates for a scene and a picture. For a single solid and
for a loft they are those of `CadView.Cad.View`. For a part of several bodies:

* **Only what is new.** The request names the bodies that the view has, by the keys of their recipes
  (`keyOf`). The scene leaves out their geometry (`CadView.Scene.BodyState.kept`), and nothing is
  computed for them but the evaluation of the part, so an edit that changes one body draws one body.
* **Body by body.** The bodies are drawn side by side. `patience` milliseconds after the first one
  the scene is sent with those that are drawn, and the others are said to be on their way
  (`BodyState.pending`); the view shows these and asks again.
* **An answer in a second.** A request that need not have all bodies is answered after `pollMs`
  milliseconds also when no body is ready, or none is known yet (`Scene.workingText`). The
  evaluation and the drawings go on in the process, and the next request finds them. So the view can
  ask for something else in between, and a body that takes long costs no other body anything.
* **Each by itself.** A body is drawn at the resolution of its own box, so its geometry does not
  depend on the other bodies. One that leancad cannot draw is named with the reason, and the others
  are drawn.

A picture is ray-cast for each visible body in one frame, and each pixel shows the nearest one in
its own color.

## Main definitions

* `CadView.Cad.SeveralView.scene`, `CadView.Cad.SeveralView.picture`: the entry points.
* `CadView.Cad.SeveralView.sceneOf`: the scene of bodies.

## Tags

CAD, scene, body, picture, worker
-/

namespace CadView.Cad.SeveralView

open Lean LeanKernel

/-- A body of a part as the worker keeps it: with its boundary once that is computed. -/
structure Kept where
  /-- Its name. -/
  name : String
  /-- Its recipe. -/
  solid : Solid
  /-- The key of its recipe (`keyOf`). -/
  key : UInt64 × UInt64
  /-- Its boundary, or why there is none. -/
  boundary : Thunk (Except String Brep)
  /-- The recipe of a body that is no exact solid (`LeanKernel.Body.shown`). -/
  shown? : Option Loft.Built := none

/-- A text that tells the recipe `b` from others, `none` for one with a loft or a large solid. -/
def shapeText? : Loft.Built → Option String
  | .solid s => (Measure.recipe? true (.ok s)).map fun bytes => s!"solid {hash bytes}"
  | .approx t f name => some (reprStr (t, f, name))
  | .union a b => return s!"({← shapeText? a}) ∪ ({← shapeText? b})"
  | .inter a b => return s!"({← shapeText? a}) ∩ ({← shapeText? b})"
  | .diff a b => return s!"({← shapeText? a}) \\ ({← shapeText? b})"
  | .loft .. | .refused _ => none

/-- What tells the recipe of the body `x` from others: two hashes of its bytes
(`CadView.Cad.Measure.bodyRecipe?`), `Scene.noKey` for a recipe that is too large for them. The view
shows geometry of a recipe with the same key, so an equal key of two recipes would show an older
picture; no number depends on it. -/
def keyOf (x : Body) : UInt64 × UInt64 :=
  match (x.shown.bind shapeText?).map String.toUTF8 <|> Measure.bodyRecipe? x with
  | some bytes => (hash bytes, hash (bytes.push 0x5A))
  | none => Scene.noKey

/-- The body `x` as the worker keeps it. A recipe with a number that is not of leancad's form is
refused, and its boundary is not asked for (`badNumber?`). -/
def keep (x : Body) : Kept :=
  { name := x.name, solid := x.solid, key := keyOf x, shown? := x.shown
    boundary := Thunk.mk fun _ => match badNumber? x.solid with
      | some why => .error (toString why)
      | none => x.boundary.get.mapError toString }

/-- How long a scene waits for further bodies before it is sent with those that are drawn, in
milliseconds. -/
def patience : Nat := 300

/-- The most time that a request waits for a new body, in milliseconds, when it need not have all.
-/
def pollMs : Nat := 1000

/-- The drawings of the bodies of a part that a later request can still use: the resolution, and for
each body its drawing, if there is one. -/
abbrev Drawings := Option (Nat × Array (Option (Task (Except String Scene))))

/-- The scene of the body `x` alone at the resolution `divisions`, or why there is none. -/
def bodyScene (x : Kept) (divisions : Nat) : Except String Scene := do
  if let some b := x.shown? then return ← View.builtSceneOf b divisions
  let b ← x.boundary.get
  let δ := View.deviationOf x.solid divisions
  if divisions == 0 || !Mesh.deviationValid δ then throw "invalid requested scene deviation"
  let room ← View.budget b divisions δ
  let m ← Mesh.tessellateWithin b δ room
  m.namedScene b x.solid

/-- `t` as the message of a body: without the characters that the format refuses, cut after 400. -/
def shownText (t : String) : String :=
  let t := String.ofList (t.toList.filter (Scene.textCharOk true))
  if t.length ≤ 400 then t else (t.take 400).copy ++ "…"

/-- True if the format holds `name` as the name of a body. -/
def nameOk (name : String) : Bool :=
  name.utf8ByteSize ≤ Scene.maxBodyNameBytes && name.all (Scene.textCharOk false)

/-- The scene of the bodies `all` at the resolution `divisions`, with the colors `colors` that the
command gives. The geometry of a body whose key is among `have_` is left out. With `whole` no body
is left for a later scene; else one that is not drawn in time is (`patience`, `pollMs`). `under`
holds the drawings of the bodies `all` that an earlier request began, and those of this one after
it. -/
def sceneOf (all : Array Kept) (colors : Array (String × UInt32)) (divisions : Nat)
    (have_ : Array (UInt64 × UInt64)) (whole : Bool) (under : IO.Ref Drawings) :
    BaseIO (Except String Scene) := do
  if let some x := all.find? (!nameOk ·.name) then
    return .error s!"a name of a body has {x.name.utf8ByteSize} bytes or holds a character that is \
      not shown"
  let known := Std.HashSet.ofArray have_
  let mut bodies := Array.emptyWithCapacity all.size
  let mut parts : Array Scene := #[]
  let wanted (x : Kept) : Bool := x.key == Scene.noKey || !known.contains x.key
  let begun := match ← under.get with
    | some (d, ts) => if d == divisions then ts else #[]
    | none => #[]
  let drawings := all.mapIdx fun i x =>
    if !wanted x then none else
    match begun[i]?.join with
    | some t => some t
    | none => some (Task.spawn fun _ => bodyScene x divisions)
  under.set (some (divisions, drawings))
  unless whole do waitFor (drawings.filterMap id)
  for h : i in [0:all.size] do
    let x := all[i]
    let body : Scene.Body :=
      { name := x.name, color := (colors.find? (·.1 == x.name)).map (·.2), key := x.key }
    let some drawing := drawings[i]?.join | do
      bodies := bodies.push { body with state := .kept }
      parts := parts.push {}
      continue
    if !whole && !(← IO.hasFinished drawing) then
      bodies := bodies.push { body with state := .pending }
      parts := parts.push {}
      continue
    match ← IO.wait drawing with
    | .error why =>
      bodies := bodies.push { body with state := .failed, message := shownText why }
      parts := parts.push {}
    | .ok sc =>
      bodies := bodies.push { body with
        divisions := divisions.toUInt32, deviation := sc.deviation
        -- (a drawing that states its bound needs no words for each body)
        message := if sc.deviation > 0 then "" else sc.message
        vertices := sc.vertexCount, faces := sc.faces.size, edges := sc.edges.size }
      parts := parts.push sc
  return .ok <| Scene.join bodies parts
    "Each body is drawn by itself, and every part is labeled approximate."
where
  /-- Waits until all of `ts` have finished, until one of them has and `patience` milliseconds are
  over, or until `pollMs` are. -/
  waitFor (ts : Array (Task (Except String Scene))) : BaseIO Unit := do
    let began ← IO.monoMsNow
    -- (each round takes 2 ms or more)
    for _ in [0:pollMs] do
      let done ← ts.filterM fun t => IO.hasFinished t
      if done.size == ts.size then return
      let ms := (← IO.monoMsNow) - began
      if ms ≥ pollMs || !done.isEmpty && ms > patience then return
      IO.sleep 2

/-- The bodies that the last request evaluated, with all that they came from. -/
private structure Last where
  /-- The environment in which the definition was evaluated. -/
  env : Environment
  /-- The record of the definition. -/
  record : Record
  /-- What the definition gives. -/
  part : Task (Except String (Res Bodies))
  /-- Its bodies, or why there are none. -/
  value : Task (Except String (Array Kept))
  /-- The drawings under way. -/
  under : IO.Ref Drawings

/-- The bodies of the last request, for the next one about the same part. As for the boundary of a
single solid, the reference belongs to the process. -/
private initialize last : IO.Ref (Option Last) ← IO.mkRef none

/-- What the part of the record `r` depends on in `env`, as the memo of the measures has it
(`CadView.Cad.memoKey`): the term, all that it reaches in the file, and the code of that. There is
none when the scan of the term did not see all. -/
private def keyIn (env : Environment) (r : Record) : BaseIO (Option MemoKey) := do
  let act : MetaM (Option MemoKey) := do
    let some e := (env.find? r.decl).bind (·.value? (allowOpaque := true)) | return none
    let s ← scanTerm env e scanBudget (← csimpForms)
    return if s.complete then some (memoKey env e s 0) else none
  let ctx : Core.Context :=
    { fileName := "<cad>", fileMap := default, maxRecDepth := 10000, maxHeartbeats := 0 }
  match ← (act.run'.toIO ctx { env }).toBaseIO with
  | .ok (k, _) => return k
  | .error _ => return none

/-- The last evaluation, when it is that of the part of the record `r` in `env`: the same definition
of the same environment, or the same term over the same import with all that it reaches unchanged.
An edit below the part, or of something that the part does not use, so leaves it its bodies. -/
private def lastFor? (env : Environment) (opts : Options) (r : Record) : BaseIO (Option Last) := do
  let some k ← last.get | return none
  if opts != {} || r.result != k.record.result then return none
  if k.record.decl == r.decl && sameEnv k.env env then return some k
  let term (env : Environment) (r : Record) : Option Expr :=
    ((env.find? r.decl).bind (·.value? (allowOpaque := true))).map withoutSyntax
  -- (another part of the file has another term, which costs no scan)
  if !sameImport k.env env || term k.env k.record != term env r then return none
  let some a ← keyIn k.env k.record | return none
  let some b ← keyIn env r | return none
  return if a == b then some k else none

/-- The evaluation of the part of the record `r`, from the last request or begun now. -/
private def begun (env : Environment) (opts : Options) (r : Record) : BaseIO Last := do
  if let some k ← lastFor? env opts r then
    -- (the next request about this text finds it at once)
    let k := { k with env, record := r }
    last.set (some k)
    return k
  -- (the bodies before are not needed while these are computed)
  last.set none
  let part := Task.spawn (prio := .dedicated) fun _ => evalBodies env opts r.decl r.result id
  let value := part.map (prio := .dedicated) fun p => do
    match ← p with
    | .error why => .error (match why.feature with
        | some f => s!"in the feature {f}: {why}"
        | none => toString why)
    | .ok b => .ok (b.list.toArray.map keep)
  let k : Last := { env, record := r, part, value, under := ← IO.mkRef none }
  if opts == {} then last.set (some k)
  return k

/-- The bodies of the part of the record `r`, from the last request or evaluated now. -/
def bodiesOf (env : Environment) (opts : Options) (r : Record) :
    BaseIO (Except String (Array Kept)) := do
  IO.wait (← begun env opts r).value

/-- What the definition of the record `r` gives, when the last request for a scene or a picture was
about it and has evaluated it. The boundaries that the bodies have by now are in it. -/
def evaluated? (env : Environment) (opts : Options) (r : Record) :
    BaseIO (Option (Except String (Res Bodies))) := do
  let some k ← lastFor? env opts r | return none
  if ← IO.hasFinished k.part then return some k.part.get else return none

/-- The scene of the solid or of the part `decl` (`CadView.Cad.View.shapeOf`, `sceneOf`), or why
there is none. `have_` are the keys of the bodies whose geometry the view has, and `whole` asks for
all bodies at once; a single solid has no use for either. Without `whole` the answer for a part of
several bodies comes in about a second (`pollMs`), and it is `Scene.workingText` while its bodies
are not known. -/
def scene (env : Environment) (opts : Options) (decl : Name) (divisions : Nat)
    (have_ : Array (UInt64 × UInt64)) (whole : Bool) : BaseIO (Except String ByteArray) := do
  let (within, r) ← match ← View.shapeOf env opts decl with
    | .error e => return .error e
    | .ok x => pure x
  if !r.bodies then return ← View.scene env opts decl divisions
  let k ← begun within opts r
  unless whole do
    let began ← IO.monoMsNow
    for _ in [0:pollMs] do
      if (← IO.hasFinished k.value) || (← IO.monoMsNow) - began ≥ pollMs then break
      IO.sleep 2
    unless ← IO.hasFinished k.value do return .error Scene.workingText
  let all ← match ← IO.wait k.value with
    | .error e => return .error e
    | .ok all => pure all
  let s ← sceneOf all r.colors divisions have_ whole k.under
  return do
    let s ← s
    (Scene.encodeChecked s).mapError fun e => s!"the scene of this part is not written: {e.text}"

/-- The box that holds the boxes of all of `bs`. -/
private def around (bs : List Box) : Option Box := do
  let b :: rest := bs | none
  let two (f : Rat → Rat → Rat) (a b : Rat × Rat × Rat) : Rat × Rat × Rat :=
    (f a.1 b.1, f a.2.1 b.2.1, f a.2.2 b.2.2)
  return rest.foldl (fun a b => ⟨two min a.lo b.lo, two max a.hi b.hi⟩) b

/-- The most colors of a picture: its palette has 255 entries, and each color needs some levels of
brightness. The bodies whose colors come after these are gray. -/
def maxColors : Nat := 32

/-- The pixels of a picture of several bodies. -/
structure Pixels where
  /-- The colors that the pixels name. The first is that of the background. -/
  palette : Array (UInt8 × UInt8 × UInt8)
  /-- One place of `palette` for each pixel, row by row from the top. -/
  pixels : ByteArray
  /-- The bodies in the frame of the picture. -/
  casts : Array Cast

/-- The pixels of the bodies `all`, each with its color, `size` each way in the directions `way`:
each pixel shows the nearest body. -/
def pixelsOf (all : Array (Kept × UInt32)) (way : Array Float) (size : Nat) :
    Except String Pixels := do
  let #[x, y, z, u, v, w] := way | throw "invalid camera"
  if let some (k, _) := all.find? (·.1.shown?.isSome) then
    throw s!"there is no ray-cast picture of the body {k.name}, which is in floating point: its \
      triangles are the drawing"
  let drawn := all.filter fun (k, _) => k.boundary.get.isOk
  let boxes := drawn.filterMap fun (k, c) => k.solid.extent.map (k, c, ·)
  let some box := around (boxes.toList.map (·.2.2)) | throw "no body of this part is shown"
  let casts ← boxes.mapM fun (k, c, _) =>
    return (← Cast.within k.solid box ⟨x, y, z⟩ ⟨u, v, w⟩ size, c)
  let gray : UInt32 := 0x9AA3AD
  let hues := (casts.foldl (fun l (_, c) => if l.contains c then l else l.push c) #[]).extract 0
    maxColors |>.push gray
  let levels := 255 / hues.size
  let shades := hues.flatMap fun c => (Array.range levels).map fun i =>
    -- the darkest level keeps a fifth of the color
    let t := 0.2 + 0.8 * (i.toFloat / (levels - 1).toFloat)
    let ch (s : UInt32) : UInt8 := (((c >>> s) &&& 0xFF).toFloat * t).toUInt8
    (ch 16, ch 8, ch 0)
  let rows := (Array.range size).map fun j => Task.spawn fun _ => Id.run do
    let mut out : ByteArray := ⟨Array.replicate size 0⟩
    let mut depth : FloatArray := ⟨Array.replicate size (1 / 0)⟩
    for (c, hue) in casts do
      let at_ := (hues.findIdx? (· == hue)).getD (hues.size - 1)
      let mut i := 0
      for p in c.row none (c.look j) j do
        if let some (shade, _, t) := p then
          if t < depth.get! i then
            depth := depth.set! i t
            let level := ((levels - 1).toFloat * min 1 (max 0 (1.6 * shade))).toUInt8
            out := out.set! i (1 + (at_ * levels).toUInt8 + level)
        i := i + 1
    return out
  return { palette := #[((0, 0, 0) : UInt8 × UInt8 × UInt8)] ++ shades
           pixels := rows.foldl (fun b r => b ++ r.get) .empty, casts := casts.map (·.1) }

/-- The picture of the bodies `all`, each with its color, in the directions `way`
(`CadView.Cad.View.picture`), with one mark for each point of the edges of `scene`. -/
def pictureOf (all : Array (Kept × UInt32)) (way : Array Float) (size : Nat) (scene : ByteArray) :
    Except String (ByteArray × Array Float × String) := do
  let p ← pixelsOf all way size
  let some first := p.casts[0]? | throw "no body of this part is shown"
  let png := Draw.png size size p.palette p.pixels
  let marks ← if scene.isEmpty then pure "" else do
    let sc ← (Scene.decode scene).mapError (·.text)
    pure (marksOf p.casts sc (all.map (·.1.name)))
  return (png, first.frame, marks)
where
  /-- One digit for each point of the edges of `sc`: `1` where no body hides it, `0` elsewhere and
  for each edge of a body that is not among `shown`. -/
  marksOf (casts : Array Cast) (sc : Scene) (shown : Array String) : String := Id.run do
    let mut out := ""
    let mut e := 0
    for b in sc.bodies do
      let on := shown.contains b.name
      for k in [e:e + b.edges] do
        let edge := sc.edges[k]!
        for i in [0:edge.pointCount] do
          let a := edge.points
          let p := ⟨a.get! (3 * i), a.get! (3 * i + 1), a.get! (3 * i + 2)⟩
          out := out.push (if on && casts.all (·.visible p) then '1' else '0')
      e := e + b.edges
    return out

/-- The picture of the solid or the part `decl` (`CadView.Cad.View.shapeOf`) in the directions `way`
(`CadView.Cad.View.picture`), without the bodies named in `hidden`. -/
def picture (env : Environment) (opts : Options) (decl : Name) (way : Array Float) (size : Nat)
    (scene : ByteArray) (hidden : Array String) :
    BaseIO (Except String (ByteArray × Array Float × String)) := do
  let (within, r) ← match ← View.shapeOf env opts decl with
    | .error e => return .error e
    | .ok x => pure x
  if !r.bodies then return ← View.picture env opts decl way size scene
  let all ← match ← bodiesOf within opts r with
    | .error e => return .error e
    | .ok all => pure all
  let colored := all.mapIdx fun i k =>
    (k, ((r.colors.find? (·.1 == k.name)).map (·.2)).getD (Scene.defaultColor i))
  return pictureOf (colored.filter (!hidden.contains ·.1.name)) way size scene

end CadView.Cad.SeveralView
