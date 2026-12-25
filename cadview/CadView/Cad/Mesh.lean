/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Mesh.Crossing
import CadView.Cad.Mesh.Face
import CadView.Scene.Basic

/-!
# Triangles with a stated bound

`CadView.Cad.Mesh.tessellate` cuts the faces of leancad's boundary (`LeanKernel.Brep`) into
triangles and samples its edges into polylines, for a requested deviation `δ`, and states a bound
on how far the result is from the boundary. The bound is derived, not proved: the derivation
assumes one step (the strip between an edge and the triangles along it), and it is computed in
floating point. Only the bound of a chord where two surfaces cross is computed in intervals rounded
outward (`CadView.Cad.Mesh.Crossing`). `CadView.Cad.Mesh.sceneOf` writes the result as a scene
(`CadView.Scene`). The method, the bound and its derivation are in `docs/design/cad-mesh.md`.

* Each edge is sampled once (`CadView.Cad.Mesh.Track.sample`); its polyline and the boundary of both
  faces along it use the same points, and the ends of edges that meet at a vertex of the boundary
  are the same point, so the triangles of the faces close up.
* A face with a regular parameterization is cut into triangles in its chart
  (`CadView.Cad.Mesh.cutFace`, `CadView.Cad.Mesh.wholeGrid`), counter-clockwise seen from outside,
  each vertex with the surface's normal.
* The budget: a chord is within `δ / 4` of its arc, a chord in a face's chart has a bound of at
  most `δ / 8`, and a triangle a bound of at most `δ / 4`. A face's bound is its largest triangle
  bound plus twice the largest of its edges' chord and chart bounds; it is at most `δ`.
* A curve that leancad follows in floating point, as that of two tori, and an edge whose ends it
  placed approximately are sampled as closely (`CadView.Cad.Mesh.Followed`), and the faces along
  them are cut into triangles. But nothing bounds how far leancad's points are from the curve, so
  such an edge has no bound (`unbounded?`), and neither has the scene (deviation 0).
* A face without a chart gets no triangles. The message names its kind. An edge that is not
  sampled at all uses a fallback polyline, and the faces along it get no triangles. A scene with
  such a part states no bound either.
* A requested deviation that is not a finite number above 0 draws only fallback polylines.
  The message says why. An unresolved arc is omitted.

Every face and edge is labeled approximate: the triangles and points are computed in floating
point, and the conversion receives a solid, not the term that made it, so nothing here can say
that a part is exact in the scene format's sense.

## Main definitions

* `CadView.Cad.Mesh.Mesh`: a boundary's triangles, polylines and bounds.
* `CadView.Cad.Mesh.tessellate`: the mesh of a boundary for a requested deviation.
* `CadView.Cad.Mesh.sceneOf`: the scene of a boundary for a requested deviation.
* `CadView.Cad.Mesh.faceId`, `CadView.Cad.Mesh.tagsOf`, `CadView.Cad.Mesh.edgeNames`: what tells
  the parts apart.
* `CadView.Cad.Mesh.Mesh.partScene`, `CadView.Cad.Mesh.Mesh.namedScene`: the scene with its parts.

## Tags

CAD, tessellation, mesh, bound, scene
-/

namespace CadView.Cad.Mesh

open LeanKernel

/-- The identifier of the face of the surface `surf` (its index in `Brep.surfs`) on the side
`out`: `2 surf` for the side of the surface's own solid, `2 surf + 1` for the other. It lasts as
long as the surface keeps its index, and gives back the index (`id / 2`) and the side
(`id % 2`). -/
def faceId (surf : Nat) (out : Bool) : Nat := 2 * surf + (if out then 0 else 1)

/-- The names of the face `f` as the scene holds them, in the kernel's order, and whether some were
left out because a face holds no more than `Scene.maxFaceTags`. A name that the scene format does
not hold (`Scene.textCharOk`, `Scene.maxTagBytes`) is refused. -/
def tagsOf (f : FaceTags) : Except String (Array String × Bool) := do
  for name in f.tags do
    if name.utf8ByteSize > Scene.maxTagBytes || !name.all (Scene.textCharOk false) then
      throw "invalid name on a CAD surface"
  let names := f.tags.toArray
  return (names.extract 0 Scene.maxFaceTags, names.size > Scene.maxFaceTags)

/-- What tells the edges of `b` apart, in the order of `Brep.edges`: the identifiers of the faces of
each (`faceId`), each once and in increasing order; how many edges before it lie between the same
faces, which is `LeanKernel.EdgeTags.nth`; and whether that number comes from exact numbers: no edge
between those faces is on a traced curve, whose arcs are ordered in floating point. The work is
linear in the edges. -/
def edgeNames (b : Brep) : Array (Array Nat × Nat × Bool) := Id.run do
  let key (e : Edge) : Array Nat :=
    e.uses.foldl (init := #[]) fun acc u =>
      let i := faceId u.surf u.out
      if acc.contains i then acc else (acc.push i).insertionSort (· < ·)
  let mut seen : Std.HashMap (Array Nat) (Nat × Bool) := {}
  let mut out := #[]
  for e in b.edges do
    let k := key e
    let (n, traced) := seen.getD k (0, false)
    out := out.push (k, n)
    seen := seen.insert k (n + 1, traced || e.curve matches .traced _)
  return out.map fun (k, n) => (k, n, !(seen.getD k (0, false)).2)

/-- A face of the mesh. -/
structure MeshFace where
  /-- The index of the face's surface in `Brep.surfs`. -/
  surf : Nat
  /-- Whether the face's solid is the surface's own. -/
  out : Bool
  /-- The kind of the surface (`LeanKernel.Surf.kind`). -/
  kind : String
  /-- The triangles, or why the face has none. -/
  sheet : Except String Sheet
  /-- The largest bound of a triangle (`Chart.quad`). -/
  triBound : Float := 0
  /-- The face's bound: `triBound` plus twice the largest chord and chart bound of its edges. It
  says nothing where an edge has no bound (`MeshEdge.chord`). -/
  bound : Float := 0
  deriving Inhabited

/-- An edge of the mesh. -/
structure MeshEdge where
  /-- The index of the edge in `Brep.edges`. -/
  index : Nat
  /-- The points of the polyline, in the curve's direction, as indices into `Mesh.points`. -/
  points : Array Nat
  /-- The bound of a chord against the curve (with how far a vertex at an end lies from the
  curve's end, where that is more than rounding), or why there is none. -/
  chord : Except String Float
  /-- The largest bound of a chord in the charts of the edge's faces. -/
  seg : Float := 0
  /-- Whether the points are close enough together for the faces along the edge to be cut into
  triangles. An edge can have such points and no bound (`unbounded?`). -/
  sampled : Bool := true
  deriving Inhabited

/-- The points `line` of an edge's polyline, as indices into `points`, with the point `id` put in
where it lies between two of them, on the edge's surfaces `on` and no further than `tol` from the
chord. leancad splits an edge only where it knows the place exactly, so a vertex that is placed
approximately can lie within another edge of its face, which is pinched there. -/
def withVertex (points : Array F3) (on : Array Held) (tol : Float) (line : Array Nat) (id : Nat) :
    Array Nat := Id.run do
  let p := points[id]!
  let near := 1e-7 * (1 + len p)
  if line.contains id || on.any (fun s => !((s.away p).abs ≤ near)) then return line
  for q in [1:line.size] do
    let (a, b) := (points[line[q - 1]!]!, points[line[q]!]!)
    let d := b - a
    let t := V3.dot (p - a) d / V3.dot d d
    if t > 0 && t < 1 && len (p - a) > near && len (p - b) > near &&
        len (p - (a + V3.smul t d)) ≤ tol then
      return line.extract 0 q ++ #[id] ++ line.extract q line.size
  return line

/-- The points `line` of the polyline of an edge that goes through the point `id` without an end
there, with `id` among them: in place of a point at the same place (but not of an end, one of
`ends`), or put in (`withVertex`). -/
def through (points : Array F3) (on : Array Held) (tol : Float) (ends : Std.HashSet Nat)
    (line : Array Nat) (id : Nat) : Array Nat :=
  let p := points[id]!
  let near := 1e-7 * (1 + len p)
  if on.any (fun s => !((s.away p).abs ≤ near)) || line.contains id then line else
  let line := line.map fun k =>
    if len (points[k]! - p) ≤ near && !ends.contains k then id else k
  withVertex points on tol line id

/-- A boundary's triangles and polylines, with their bounds (see the module docstring). -/
structure Mesh where
  /-- The table of points. -/
  points : Array F3 := #[]
  /-- The faces, in the order of `Brep.faces`. -/
  faces : Array MeshFace := #[]
  /-- The edges, in the order of `Brep.edges`. -/
  edges : Array MeshEdge := #[]
  /-- The requested deviation. -/
  deviation : Float
  /-- The reason for refusing the entire mesh. -/
  refusal : Option String := none
  deriving Inhabited

/-- The most triangles of one face. -/
def faceCap : Nat := 300000

/-- The surface index and side of each face of `Brep.faces b`, in its order: the surfaces with
edges, each side that has edges, then the whole faces whose index names a surface (`Brep.faces`
drops the others). -/
def faceSides (b : Brep) : List (Nat × Bool) :=
  b.faceSides

/-- The axis of a sphere's chart for a face whose edges pass through the points `ps`: the
candidate whose poles lie furthest from every point (in angle about the centre `c`). The
candidates are the three axes, the four diagonals and the axes of circles of the face. -/
def sphereAxis (c : F3) (ps : Array F3) (more : Array F3) : F3 := Id.run do
  let base : Array F3 := #[⟨0, 0, 1⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 1, -1⟩, ⟨1, -1, 1⟩,
    ⟨-1, 1, 1⟩, ⟨1, 2, 3⟩]
  let cands := (base ++ more).map unit
  let mut best := cands[0]!
  let mut score := -1.0
  for a in cands do
    let m := ps.foldl (fun m p => min m (1 - (V3.dot (unit (p - c)) a).abs)) 1
    if m > score then
      score := m
      best := a
  return best

/-- Fallback points in the curve's direction. For an arc, use the same relative
angle as the bounded path, including when the kernel has moved an endpoint.
Omit an unresolved arc rather than drawing a full revolution. -/
def trailOf (e : Edge) : Array F3 :=
  let ps := match e.curve, e.ends with
    | .tubed .., _ => ({ edge := e, fwd := true } : Coedge).trail.toArray
    | .circle .., some _ | .ellipse .., some _ =>
      match Path.of? { e with tips := none } with
      | .ok p => (Array.range 97).map fun (i : Nat) => p.at_ (p.t₁ * (i.toFloat / 96))
      | .error _ => #[]
    | .beside c u v s, some (.turn x y, .turn x' y') =>
      let arc : Except String (Array F3) := do
        let (angle, atAngle) ← arcOf (x, y) (x', y')
        let (c, u, v) := (← Patch.position c, ← Patch.semiAxis u, ← Patch.semiAxis v)
        let d := len u * (← Patch.scalar s)
        return (Array.range 97).map fun (i : Nat) =>
          let (a, b) := atAngle (angle * (i.toFloat / 96))
          let n := unit (u.smul (a / u.dot u) + v.smul (b / v.dot v))
          c + u.smul a + v.smul b + n.smul d
      arc.toOption.getD #[]
    | _, _ => ({ edge := e, fwd := true } : Coedge).trail.toArray
  ps.filter fun p => p.x.isFinite && p.y.isFinite && p.z.isFinite

/-- The mesh of `b` with no faces, each edge drawn by `trailOf`, for the reason `why`. -/
def edgesOnly (b : Brep) (δ : Float) (why : String) : Mesh := Id.run do
  let mut m : Mesh := { deviation := δ, refusal := some why }
  for (e, i) in b.edges.zipIdx do
    let ps := trailOf e
    let ids := (Array.range ps.size).map (m.points.size + ·)
    m := { m with points := m.points ++ ps,
                  edges := m.edges.push { index := i, points := ids, chord := .error "no faces",
                                            sampled := false } }
  return m

/-- Whether `δ` may be a requested deviation: a finite number above 0. -/
def deviationValid (δ : Float) : Bool := δ.isFinite && δ > 0

/-- The kernel uses at most 97 points for an analytic trail. A traced arc
takes two endpoints and at most one point per knot. -/
def trailLimit (e : Edge) : Nat :=
  match e.curve with
  | .traced g => g.size + 3
  | .tubed .. => 33
  | _ => 97

/-- Reserve the fixed records and all whole grids, including only one vertex per
pole and omitting the single collapsed triangle per cell next to a pole. -/
def remaining (b : Brep) (δ : Float) (caps : Scene.Caps := {}) : Except String Scene.Caps := do
  if b.edges.length > caps.edges || b.whole.length > caps.faces then throw budgetError
  let faces := (faceSides b).length
  let faceBytes := Scene.faceMinBytes + Scene.maxSurfaceBytes
  let edgeBytes := Scene.edgeMinBytes - Scene.edgeMinPoints * Scene.pointBytes +
    4 * Scene.maxEdgeFaces
  let fixed := Scene.headerBytes + caps.messageBytes + faces * faceBytes +
    b.edges.length * edgeBytes
  if faces > caps.faces || fixed > caps.fileBytes then throw budgetError
  let mut room := { caps with fileBytes := caps.fileBytes - fixed }
  let ss := b.surfs.toArray
  for (i, side) in b.whole do
    let some s := ss[i]? | continue
    let .ok c := Chart.of? s side | continue
    let poles := c.singularV.1.isSome && c.singularV.2.isSome
    if !c.periodicU || (!poles && !c.periodicV) then continue
    let .ok (nu, nv) := gridSize c (δ / 4) faceCap | throw budgetError
    let n := nu * (if poles then nv - 1 else nv)
    room ← spend room (if poles then n + 2 else n) (2 * n) 0
  return room

/-- Draw only the fallback trails if all of them fit. -/
def fallback (b : Brep) (δ : Float) (why : String) (room : Scene.Caps) : Except String Mesh := do
  let _ ← spend room 0 0 (b.edges.foldl (fun n e => n + trailLimit e) 0)
  return edgesOnly b δ why

/-- Sample edges and refine trimmed faces within the space left after reserving
all fixed records and whole surfaces with `remaining`. -/
def tessellateWithin (b : Brep) (δ : Float) (available : Scene.Caps) : Except String Mesh := do
  let mut room := available
  let edgeTol := δ / 4
  let segTol := δ / 8
  let triTol := δ / 4
  let faces ← match b.faces with
    | .ok fs => pure fs
    | .error e => return ← fallback b δ (toString e) room
  let sides := (faceSides b).toArray
  let faces := faces.toArray
  if sides.size != faces.size then
    return ← fallback b δ "the faces do not match the surfaces of the boundary" room
  -- The paths of the edges.
  let paths := b.edges.toArray.map Track.of?
  -- The charts of the faces.
  let mut charts : Array (Except String Chart) := #[]
  for k in [0:faces.size] do
    let f := faces[k]!
    let axis ← match f.surf with
      | .sphere c _ => do
        let c ← Patch.position c
        let ps := f.loops.foldl (init := #[]) fun acc l => l.foldl (init := acc) fun acc ce =>
          match Track.of? ce.edge with
          | .ok p => acc ++ p.rough
          | .error _ => acc
        let more := f.loops.foldl (init := #[]) fun acc l => l.foldl (init := acc) fun acc ce =>
          match ce.edge.curve with
          | .circle _ a _ _ _ =>
            match Patch.direction a with
            | .ok (_, v) => acc ++ #[v, (frameOf (unit v)).1]
            | .error _ => acc
          | _ => acc
        pure (sphereAxis c ps more)
      | _ => pure (⟨0, 0, 1⟩ : F3)
    charts := charts.push (Chart.of? f.surf f.out axis)
  -- The faces along each edge, by index in `faces`.
  let mut along : Array (Array Nat) := b.edges.toArray.map fun _ => #[]
  for k in [0:faces.size] do
    for l in faces[k]!.loops do
      for ce in l do
        if let some i := ce.number b then
          if !(along[i]!.contains k) then along := along.modify i (·.push k)
  -- The vertices of the boundary, as points.
  let mut points : Array F3 := #[]
  let mut endPoint : Std.HashMap Nat Nat := {}
  -- Two vertices at one place that one face comes to, as where it is pinched, are one point.
  let mut placed : Std.HashMap (UInt64 × UInt64 × UInt64) (List (Nat × List Nat)) := {}
  for (p, ends) in b.vertices faces.toList do
    let p ← Patch.position p
    let near := ends.flatMap fun n => (along[n / 2]!).toList
    let key := ((p.x + 0).toBits, (p.y + 0).toBits, (p.z + 0).toBits)
    let there := placed.getD key []
    let id := ((there.find? fun (_, fs) => fs.any near.contains).map (·.1)).getD points.size
    if id == points.size then points := points.push p
    placed := placed.insert key ((id, near) :: there)
    for n in ends do endPoint := endPoint.insert n id
  -- The edges, each sampled once.
  let mut edges : Array MeshEdge := #[]
  for i in [0:b.edges.length] do
    let e := b.edges[i]!
    let limit := min room.points (room.fileBytes / Scene.pointBytes)
    let sampled : Except String (Array F3 × Option Float × Float) := do
      let p ← paths[i]!
      let cs := along[i]!.filterMap fun k => (charts[k]!).toOption
      match p.sample cs edgeTol segTol limit with
      | some r => pure r
      | none => throw "an edge that needs more than 65536 steps"
    match sampled with
    | .ok (ps, chord, seg) =>
      room ← spend room 0 0 ps.size
      let mut ids : Array Nat := #[]
      -- How far a vertex that stands for an end lies from the curve's end, past rounding.
      let mut off := 0.0
      for q in [0:ps.size] do
        let pre := if q == 0 then endPoint.get? (2 * i)
          else if q + 1 == ps.size then
            (if (paths[i]!.toOption.map (·.closed)).getD false then some ids[0]!
             else endPoint.get? (2 * i + 1))
          else none
        match pre with
        | some id =>
          let d := len (points[id]! - ps[q]!)
          if d > 1e-12 * (1 + len ps[q]!) then off := max off d
          ids := ids.push id
        | none =>
          points := points.push ps[q]!
          ids := ids.push (points.size - 1)
      let chord : Except String Float := match unbounded? e, chord with
        | some why, _ => .error why
        | none, some chord => .ok (chord + off)
        | none, none => .error "an edge with no bound"
      edges := edges.push { index := i, points := ids, chord, seg }
    | .error why =>
      if limit < 65537 && paths[i]!.toOption.isSome then throw budgetError
      let _ ← spend room 0 0 (trailLimit e)
      let ps := trailOf e
      room ← spend room 0 0 ps.size
      let ids := (Array.range ps.size).map (points.size + ·)
      points := points ++ ps
      edges := edges.push { index := i, points := ids, chord := .error why, sampled := false }
  -- The vertices at the ends of edges with no bound, within the other edges of their faces, and the
  -- faces that are pinched at them.
  let mut pinched : Array Bool := faces.map fun _ => false
  if edges.any (·.chord matches .error _) then
    let mut loose : Array (Array Nat) := faces.map fun _ => #[]
    for e in edges do
      if e.sampled && e.chord matches .error _ then
        for k in along[e.index]! do
          loose := loose.modify k (· ++ #[e.points[0]!, e.points.back!])
    for i in [0:edges.size] do
      let e := edges[i]!
      if !e.sampled then continue
      let on := along[i]!.map fun k => faces[k]!.surf.held
      let mut line := e.points
      for k in along[i]! do
        for id in loose[k]! do line := withVertex points on edgeTol line id
      if line.size != e.points.size then
        edges := edges.set! i { e with points := line }
        for k in along[i]! do pinched := pinched.set! k true
  -- The places where an edge without ends goes through a vertex of one of its faces, as where a
  -- hole touches the border of its face, and where an edge goes through the tip of a horn torus.
  -- leancad has no vertex on the edge there, and the face, which is pinched, needs one point.
  let ends := endPoint.fold (fun s _ id => s.insert id) (∅ : Std.HashSet Nat)
  let mut corners : Array (Array Nat) := faces.map fun _ => #[]
  for i in [0:edges.size] do
    for k in along[i]! do
      for n in [2 * i, 2 * i + 1] do
        if let some id := endPoint.get? n then corners := corners.modify k (·.push id)
  for k in [0:faces.size] do
    if let .ok c := charts[k]! then
      if let some p := c.hornTip? then
        room ← spend room 1 0 0
        points := points.push p
        corners := corners.modify k (·.push (points.size - 1))
  for i in [0:edges.size] do
    let e := edges[i]!
    let closed := (paths[i]!.toOption.map (·.closed)).getD false
    let horned := along[i]!.any fun k => (charts[k]!).toOption.any (·.hornTip?.isSome)
    if !e.sampled || !(closed || horned) then continue
    let on := along[i]!.map fun k => faces[k]!.surf.held
    let mut line := e.points
    for k in along[i]! do
      for id in corners[k]! do line := through points on edgeTol ends line id
    if line.size != e.points.size then room ← spend room 0 0 (line.size - e.points.size)
    edges := edges.set! i { e with points := line }
  -- The faces.
  let mut out : Array MeshFace := #[]
  for k in [0:faces.size] do
    let f := faces[k]!
    let (surf, side) := sides[k]!
    let sheet : Except String Sheet := do
      let c ← (charts[k]!).mapError fun kind => s!"the tessellation does not cover the kind {kind}"
      if f.loops.isEmpty then
        wholeGrid c points triTol faceCap
      else
        let mut loops : Array (Array Nat) := #[]
        -- Whether an edge is only close to the surface.
        let mut rough := false
        for l in f.loops do
          let mut ids : Array Nat := #[]
          for ce in l do
            let some i := ce.number b | throw "an edge of it is not among the boundary's edges"
            let me := edges[i]!
            if !me.sampled then
              let why := match me.chord with | .error why => why | .ok _ => "not sampled"
              throw s!"an edge of it is {why}"
            rough := rough || me.chord matches .error _
            let ps := if ce.fwd then me.points else me.points.reverse
            ids := ids ++ ps.pop
          loops := loops.push ids
        -- leancad's loop goes past such a vertex on one edge, and through it on others.
        if pinched[k]! then loops := loops.flatMap simpleLoops
        if let .patch patch := c.shape then
          let mut lo := 1 / (0 : Float)
          let mut hi := -lo
          let near := if rough then 1e-7 else 1e-12
          for loop in loops do
            for i in loop do
              let p := points[i]!
              let uv := c.param p
              let drift := len (p - c.point uv)
              if !(drift ≤ near * (1 + len p)) then
                throw "its trim is outside the chart"
              if (f.surf matches .saddle ..) && max uv.u.abs uv.v.abs > 1 + 1e-12 then
                throw "its trim is outside the saddle"
              lo := min lo uv.v
              hi := max hi uv.v
          if !patch.valid lo hi then throw "its profile crosses a singularity"
        cutFace c points loops segTol triTol faceCap room
    match sheet with
    | .ok s =>
      if !f.loops.isEmpty then room ← spend room s.corners.size s.tris.size 0
      points := s.points
      let triBound := s.tris.foldl (fun m t => max m (s.triQuad t)) 0
      let edgeTerm := f.loops.foldl (init := 0) fun m l => l.foldl (init := m) fun m ce =>
        match ce.number b with
        | some i => match edges[i]!.chord with
          | .ok ch => max m (ch + edges[i]!.seg)
          | .error _ => m
        | none => m
      out := out.push { surf, out := side, kind := f.surf.kind, sheet := .ok s, triBound,
                        bound := triBound + 2 * edgeTerm }
    | .error why =>
      if why == budgetError then throw budgetError
      out := out.push { surf, out := side, kind := f.surf.kind, sheet := .error why }
  return { points, faces := out, edges, deviation := δ }

/-- The mesh of the boundary `b` at the requested deviation `δ`. An invalid
deviation gives only fallback trails. A scene over budget is refused. -/
def tessellate (b : Brep) (δ : Float) : Mesh := Id.run do
  if !deviationValid δ then
    return edgesOnly b 0 s!"the requested deviation {δ} is not a finite number above 0"
  match (remaining b δ).bind (tessellateWithin b δ) with
  | .ok m => return m
  | .error why => return { deviation := δ, refusal := some why }

/-- The bound that `m` states for the whole when every face has triangles and every edge a bound,
and `none` otherwise: the largest bound of a face or of a chord, or the requested deviation when
that is 0 (a boundary of planes and lines, drawn exactly but for rounding), since a scene reads 0
as no bound. It is always a finite number above 0, so the scene can carry it, and `none` when it
would not be. -/
def Mesh.bound? (m : Mesh) : Option Float := do
  if m.refusal.isSome || (m.faces.isEmpty && m.edges.isEmpty) then none
  let mut worst := 0.0
  for f in m.faces do
    match f.sheet with
    | .ok s =>
      if !f.bound.isFinite || !(s.tris.any fun (a, b, c) =>
          let (i, j, k) := (s.corners[a]!.point, s.corners[b]!.point, s.corners[c]!.point)
          i != j && j != k && k != i) then none
      worst := max worst f.bound
    | .error _ => none
  for e in m.edges do
    match e.chord with
    | .ok c => worst := max worst c
    | .error _ => none
  let d := if worst > 0 then worst else m.deviation
  if d.isFinite && d > 0 && d ≤ m.deviation then return d else none

/-- A positive finite binary64 number rounded up to six significant decimal digits.
Convert the significand exactly before discarding any digits, including for subnormals. -/
def upperDecimal (d : Float) : String :=
  let bits := d.toBits.toNat
  let e := bits / 2^52
  let m := bits % 2^52 + (if e == 0 then 0 else 2^52)
  let k := max e 1
  let places : Nat := 1075 - k
  let exactDigits := m * 2^(k - 1075) * 5^places
  let digits := (toString exactDigits).length
  let scale := 10^(digits - 6)
  let rounded := ((exactDigits + scale - 1) / scale) * 10^(6 - digits)
  let s := toString rounded
  let exponent := (digits : Int) - places - 1 + (s.length - 6)
  let fraction := ((s.drop 1).take 5).toString
  let mantissa := (s.take 1).toString ++ "." ++ fraction
  if exponent == 0 then mantissa else s!"{mantissa}e{exponent}"

/-- The words of the message of the scene of `m`: the bound that the scene states
(`Mesh.bound?`, the scene's deviation), or why it states none. -/
def Mesh.message (m : Mesh) : String :=
  match m.bound? with
  | some d =>
    s!"Mesh bound derived with one assumed step (within {upperDecimal d}). \
      This bounds the triangles and polylines against the boundary in both directions. \
      The step is at the edges of faces. The calculation uses floating point. \
      Every part is labeled approximate."
  | none =>
    let missing := m.faces.filterMap fun f => match f.sheet with
      | .error why => some s!"a face of kind {f.kind} has no triangles: {why}"
      | .ok _ => none
    -- The edges with one reason are named together.
    let rough := m.edges.foldl (init := (#[] : Array (String × Bool × Array Nat))) fun acc e =>
      match e.chord with
      | .error why =>
        let out := e.points.size < 2
        match acc.findIdx? fun (w, o, _) => w == why && o == out with
        | some k => acc.modify k fun (w, o, l) => (w, o, l.push e.index)
        | none => acc.push (why, out, #[e.index])
      | .ok _ => acc
    let rough := rough.map fun (why, out, l) =>
      let note := if out then "omitted" else "drawn without a bound"
      if l.size == 1 then s!"edge {l[0]!} is {note}: {why}" else
        let named := ", ".intercalate ((l.toList.take 8).map toString)
        let more := if l.size > 8 then s!" and {l.size - 8} more" else ""
        s!"edges {named}{more} are {note}: {why}"
    let head := "No bound on this drawing is stated; every part is labeled approximate."
    let refused := match m.refusal with
      | some r => s!" The faces are not drawn: {r}."
      | none => ""
    let odd := if missing.isEmpty && rough.isEmpty && m.refusal.isNone then
      #["the drawing has no usable bound within the requested deviation"] else #[]
    let lines := (missing ++ rough ++ odd).toList.take 20
    let more := if missing.size + rough.size > 20 then
      s!" And {missing.size + rough.size - 20} more." else ""
    head ++ refused ++ String.join (lines.map (" " ++ · ++ ".")) ++ more

/-- The scene of `m`: each face with triangles over vertices of its own (the points of the face,
each with the face's normal there), each edge as a polyline, every part labeled approximate, each
face with the kind of its surface, the deviation `Mesh.bound?` (or 0), and the message. A triangle
whose corners stand for fewer than three points (on a line that maps to one point) is left out. -/
def Mesh.scene (m : Mesh) : Scene := Id.run do
  let mut vertices : Array Float := #[]
  let mut faces : Array Scene.Face := #[]
  for f in m.faces do
    let id := faceId f.surf f.out
    let mut tris : Array UInt32 := #[]
    if let .ok s := f.sheet then
      let mut own : Std.HashMap Nat Nat := {}
      let mut index : Array Nat := #[]
      for k in s.corners do
        match own.get? k.point with
        | some j => index := index.push j
        | none =>
          let j := vertices.size / 6
          let p := m.points[k.point]!
          let n := s.chart.normal k.at_
          vertices := vertices ++ #[p.x, p.y, p.z, n.x, n.y, n.z]
          own := own.insert k.point j
          index := index.push j
      for (a, b, c) in s.tris do
        let (pa, pb, pc) := (s.corners[a]!.point, s.corners[b]!.point, s.corners[c]!.point)
        if pa != pb && pb != pc && pc != pa then
          tris := tris ++ #[index[a]!.toUInt32, index[b]!.toUInt32, index[c]!.toUInt32]
    faces := faces.push { id := id.toUInt32, surface := f.kind, triangles := tris }
  let edges := m.edges.filterMap fun e =>
    if e.points.size < 2 then none else
    some { id := e.index.toUInt32
           points := e.points.foldl (init := .empty) fun a i =>
             let p := m.points[i]!; ((a.push p.x).push p.y).push p.z : Scene.Edge }
  let s : Scene := { vertices := ⟨vertices⟩, faces, edges, deviation := (m.bound?).getD 0,
                     message := m.message }
  return { s with box := s.tightBox }

/-- `Mesh.scene` with, for each edge, the faces that meet in it and its place among the edges
between them (`edgeNames`). An edge has no faces when the scene draws none of them, or more meet in
it than the format holds. -/
def Mesh.partScene (m : Mesh) (b : Brep) : Scene := Id.run do
  let scene := m.scene
  let mut places : Std.HashMap Nat UInt32 := {}
  for (f, i) in scene.faces.zipIdx do
    places := places.insert f.id.toNat i.toUInt32
  let names := edgeNames b
  let edges := scene.edges.map fun e =>
    match names[e.id.toNat]? with
    | none => e
    | some (ids, nth, steady) =>
      let faces := (ids.filterMap (places.get? ·)).insertionSort (· < ·)
      if faces.size != ids.size || faces.size > Scene.maxEdgeFaces then e
      else { e with faces, nth := nth.toUInt32, steady }
  return { scene with edges }

/-- `Mesh.partScene` with the names that the recipe `s` gives each face (`tagsOf`). When a face has
more names than the format holds, the message says that some are left out. -/
def Mesh.namedScene (m : Mesh) (b : Brep) (s : Solid) : Except String Scene := do
  let scene := m.partScene b
  if s.surfTags.all (·.2.isEmpty) then return scene
  let mut names : Std.HashMap Nat (Array String) := {}
  let mut cut := false
  for f in b.faceTags s do
    let (tags, more) ← tagsOf f
    names := names.insert (faceId f.surf f.out) tags
    cut := cut || more
  let faces ← scene.faces.mapM fun f => do
    let some tags := names[f.id.toNat]? | throw "missing CAD face"
    return { f with tags }
  let note := if !cut then "" else
    (if scene.message.isEmpty then "" else " ") ++
      s!"Some faces have more than {Scene.maxFaceTags} names, and only the first are kept."
  return { scene with faces, message := scene.message ++ note }

/-- The scene of the boundary `b` for the requested deviation `δ` (`tessellate`, then
`Mesh.partScene`). -/
def sceneOf (b : Brep) (δ : Float) : Scene := (tessellate b δ).partScene b

end CadView.Cad.Mesh
