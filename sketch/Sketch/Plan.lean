/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch.Model

/-!
# The construction planner

The planner turns a sketch into a sequence of ruler-and-compass construction steps, or says why
it cannot. It works on the shape of the sketch only, with no numbers: a step names the entities
and the constraints it reads, and the solver (`Sketch.solve`) runs the steps in exact numbers.

A point is placed where two loci meet. A locus is a line, the two lines at a distance from a line,
or a circle, that a constraint gives once its other entities are placed: a distance to a placed
point gives a circle, a horizontal segment from a placed point gives a line, a radius and a placed
touching line give the two lines at that distance, and so on (`Sketch.Plan.loci`). Each
constraint is used by one step at most; a radius is found from one constraint. The directions of
lines are followed from constraint to constraint (horizontal, vertical, parallel, perpendicular,
at an angle), so that a segment whose direction is known gives a line from its placed end. Two
points that touch two circles with one segment are placed together (`Sketch.Step.touch`). A
meeting keeps the point's next pairs of loci, which the solver tries when the first pair comes out
as one curve.

When every unknown is reached, the constraints that no step used are extra: each one repeats what
the others fix, or conflicts with it, which the solver decides exactly. When the steps stop
earlier, the planner first finds the direction constraints that the others decide by their angles
alone (`Sketch.Plan.dirDecided`): one that conflicts makes the sketch over-determined, and one
that repeats is not counted. Then it counts: with more unknowns than equations left, the sketch is
under-determined, and the free unknowns are named; otherwise no sequence of these steps reaches
it, and the planner names the unknowns and constraints it could not reach.

Every function here is total, structurally recursive or bounded by a fuel argument, and uses no
floating-point number, so that a later check can run it inside Lean's kernel.

## Main definitions

* `Sketch.Dir`, `Sketch.Line`, `Sketch.Len`, `Sketch.Locus`: what a step reads.
* `Sketch.Step`, `Sketch.Plan`: the steps.
* `Sketch.plan`: the planner.
-/

namespace Sketch

open LeanKernel

/-- A direction, read from values already found. -/
inductive Dir where
  /-- Along the `x` axis. -/
  | axis
  /-- From the point `a` to the point `b`. -/
  | of (a b : Nat)
  /-- The direction `d` turned counter-clockwise by `degrees`. -/
  | turn (d : Dir) (degrees : Rat)
deriving Repr, Inhabited, DecidableEq

/-- A line, read from values already found: through the point `through` along `dir`. -/
structure Line where
  /-- A placed point of the line. -/
  through : Nat
  /-- The direction of the line. -/
  dir : Dir
deriving Repr, Inhabited, DecidableEq

/-- A length, read from values already found. -/
inductive Len where
  /-- A dimension written in the sketch. -/
  | given (d : Surd)
  /-- The radius of the round entity `o`. -/
  | radius (o : Nat)
  /-- The distance between the points `a` and `b`. -/
  | between (a b : Nat)
  /-- The distance from the point `p` to the line `l`. -/
  | fromLine (p : Nat) (l : Line)
  /-- The sum of two lengths. -/
  | add (a b : Len)
  /-- The difference of two lengths. -/
  | sub (a b : Len)
deriving Repr, Inhabited

/-- A set of points that a point to be placed lies on. -/
inductive Locus where
  /-- A line. -/
  | line (l : Line)
  /-- The two lines at the distance `d` from the line `l`, one on each side. -/
  | offset (l : Line) (d : Len)
  /-- The circle about the point `centre` with the radius `r`. -/
  | circle (centre : Nat) (r : Len)
  /-- The circle with the segment from the point `a` to the point `b` as a diameter: the
  points from which `a` and `b` are seen at a right angle. -/
  | thales (a b : Nat)
deriving Repr, Inhabited

/-- A construction step. Each names the constraints it uses (places in `Sketch.all`); a step that
can find more than one position names the choices (places in `Sketch.choices`) that pick one. -/
inductive Step where
  /-- The point `p` is at `(x, y)`. -/
  | fix (p : Nat) (x y : Surd) (uses : List Nat)
  /-- The point `p` is at the placed point `q`. -/
  | same (p q : Nat) (uses : List Nat)
  /-- The point `p` is where the loci `a` and `b` meet. When the two loci come out as one
  curve, the pairs `alts` (two other loci of `p` and the constraints they use) are tried in turn.
  -/
  | meet (p : Nat) (a b : Locus) (uses deciders : List Nat) (alts : List (Locus × Locus × List Nat))
  /-- The radius of the round entity `o` is the length `r`. -/
  | size (o : Nat) (r : Len) (uses : List Nat)
  /-- The points `p` and `q` are where one line touches the circle about `c` with radius `r`
  (at `p`) and the circle about `d` with radius `e` (at `q`). -/
  | touch (p q c : Nat) (r : Len) (d : Nat) (e : Len) (uses deciders : List Nat)
deriving Repr, Inhabited

/-- The constraints a step uses. -/
def Step.uses : Step → List Nat
  | fix _ _ _ u | same _ _ u | meet _ _ _ u _ _ | size _ _ u | touch _ _ _ _ _ _ u _ => u

/-- The unknowns a step finds. -/
def Step.finds : Step → List Unknown
  | fix p .. | same p .. | meet p .. => [.point p]
  | size o .. => [.radius o]
  | touch p q .. => [.point p, .point q]

/-- A plan: the steps in order, and the constraints that no step uses (places in `Sketch.all`),
which the solver checks. -/
structure Plan where
  /-- The construction steps, in the order they run. -/
  steps : List Step
  /-- The constraints that no step uses. -/
  extra : List Nat
deriving Repr, Inhabited

/-- How a direction is known, for telling parallel lines apart before any number is found: a
base (`none` for the `x` axis, or a straight entity whose direction comes from its own points)
and an angle from it in degrees. -/
structure DirKey where
  /-- The base: the `x` axis, or a straight entity. -/
  base : Option Nat
  /-- The angle from the base, in degrees. -/
  off : Rat
deriving Repr, Inhabited, DecidableEq

/-- Whether two keys are known to be parallel: one base, and angles a whole number of half turns
apart. -/
def DirKey.parallel (a b : DirKey) : Bool := a.base == b.base && ((a.off - b.off) / 180).den == 1

/-- The key turned by `degrees`. -/
def DirKey.turn (k : DirKey) (degrees : Rat) : DirKey := { k with off := k.off + degrees }

/-- A direction a straight entity has: its key, its value, and the unused constraint it comes
through (`none` when it comes from its two placed points). -/
structure DirInfo where
  /-- The key, for telling parallel lines apart. -/
  key : DirKey
  /-- The direction. -/
  dir : Dir
  /-- The unused constraint that gives it, if any. -/
  via : Option Nat
deriving Repr, Inhabited

/-- What the planner knows: the placed points and found radii by entity, and the used constraints
by place in `Sketch.all`. -/
structure PlanState where
  /-- The points placed, by entity. -/
  placed : Array Bool
  /-- The radii found, by entity. -/
  sized : Array Bool
  /-- The constraints used, by place in `Sketch.all`. -/
  used : Array Bool
  /-- The steps so far, in order. -/
  steps : Array Step
deriving Inhabited

namespace Plan

/-- The flag at place `i`, `false` past the end. -/
def flag (a : Array Bool) (i : Nat) : Bool := a.getD i false

/-- The array with `true` at each place of `is`. -/
def mark (a : Array Bool) (is : List Nat) : Array Bool := is.foldl (·.setIfInBounds · true) a

/-- What the planner reads of a sketch, worked out once: the entities and constraints as arrays,
the static keys of the straight entities, which points lie on which round entities, and the
constraints about each unknown. -/
structure Ctx where
  /-- The sketch. -/
  sketch : Sketch
  /-- Its entities. -/
  ents : Array Entity
  /-- Every constraint (`Sketch.all`). -/
  cons : Array Constraint
  /-- The static direction key of each straight entity. -/
  keys : Array (Option DirKey)
  /-- The pairs `(p, o)` of a point on a round entity, by a constraint. -/
  rims : List (Nat × Nat)
  /-- For each entity, the places of the constraints whose unknowns include it. -/
  about : Array (List Nat)

/-- The two ends of the entity `i`, when it is straight. -/
def Ctx.ends (c : Ctx) (i : Nat) : Option (Nat × Nat) := (c.ents.getD i default).ends?

/-- The centre of the entity `i`, when it is round. -/
def Ctx.centre (c : Ctx) (i : Nat) : Option Nat := (c.ents.getD i default).centre?

/-- Whether the entity `i` is straight. -/
def Ctx.straight (c : Ctx) (i : Nat) : Bool := (c.ends i).isSome

/-- Whether the entity `i` is round. -/
def Ctx.round (c : Ctx) (i : Nat) : Bool := (c.centre i).isSome

/-- Whether the entity `i` is a point. -/
def Ctx.point (c : Ctx) (i : Nat) : Bool := (c.ents.getD i default).isPoint

/-- Whether a constraint says that the point `p` lies on the round entity `o`. -/
def Ctx.rim (c : Ctx) (o p : Nat) : Bool := c.rims.contains (p, o)

/-- One pass of the static keys: each direction constraint between a straight entity with a key
and one without gives the second its key. -/
def keyPass (cons : Array Constraint) (keys : Array (Option DirKey)) : Array (Option DirKey) :=
  cons.foldl (init := keys) fun keys c =>
    let get := fun (i : Nat) => keys.getD i none
    let link := fun (keys : Array (Option DirKey)) (l m : Nat) (deg : Rat) =>
      match get l, get m with
      | some k, none => keys.setIfInBounds m (some (k.turn deg))
      | none, some k => keys.setIfInBounds l (some (k.turn (-deg)))
      | _, _ => keys
    match c with
    | .horizontal l => if (get l).isNone then keys.setIfInBounds l (some ⟨none, 0⟩) else keys
    | .vertical l => if (get l).isNone then keys.setIfInBounds l (some ⟨none, 90⟩) else keys
    | .parallel l m => link keys l m 0
    | .perpendicular l m => link keys l m 90
    | .angle l m a => link keys l m a
    | _ => keys

/-- The static keys of the straight entities: from the axis constraints through the direction
constraints, and from its own points for a straight entity they do not reach. -/
def staticKeys (ents : Array Entity) (cons : Array Constraint) : Array (Option DirKey) :=
  let none0 : Array (Option DirKey) := ents.map fun _ => none
  let rec go : Nat → Array (Option DirKey) → Array (Option DirKey)
    | 0, k => k
    | n + 1, k =>
      let k' := keyPass cons k
      if (k'.map Option.isSome) == (k.map Option.isSome) then k' else go n k'
  let keys := go (cons.size + 1) none0
  -- A straight entity no constraint reaches is its own base; then the constraints carry its key.
  let rec seed : Nat → List Nat → Array (Option DirKey) → Array (Option DirKey)
    | 0, _, k => k
    | _, [], k => k
    | n + 1, i :: rest, k =>
      if (ents.getD i default).ends?.isSome && (k.getD i none).isNone then
        seed n rest (go (cons.size + 1) (k.setIfInBounds i (some ⟨some i, 0⟩)))
      else seed n rest k
  seed ents.size (List.range ents.size) keys

/-- The context of a sketch. -/
def Ctx.of (s : Sketch) : Ctx :=
  let ents := s.entities.toArray
  let cons := s.all.toArray
  let rims := s.all.filterMap fun
    | .onObject p o => if (ents.getD o default).centre?.isSome then some (p, o) else none
    | _ => none
  let about := cons.zipIdx.foldl (init := ents.map fun _ => ([] : List Nat)) fun acc (c, k) =>
    (c.unknowns s).foldl (init := acc) fun acc u =>
      let i := match u with | .point p => p | .radius o => o
      acc.modify i (fun l => if l.contains k then l else k :: l)
  { sketch := s, ents, cons, keys := staticKeys ents cons, rims, about := about.map List.reverse }

/-- One pass of the directions known now: each unused direction constraint between a straight
entity with a direction and one without gives the second one, through that constraint. -/
def dirPass (cx : Ctx) (st : PlanState) (dirs : Array (Option DirInfo)) :
    Array (Option DirInfo) :=
  cx.cons.zipIdx.foldl (init := dirs) fun dirs (c, k) =>
    if flag st.used k then dirs else
    let get := fun (i : Nat) => dirs.getD i none
    let key := fun (i : Nat) => (cx.keys.getD i none).getD ⟨some i, 0⟩
    let set := fun (dirs : Array (Option DirInfo)) (i : Nat) (d : Dir) =>
      dirs.setIfInBounds i (some { key := key i, dir := d, via := some k })
    let link := fun (dirs : Array (Option DirInfo)) (l m : Nat) (deg : Rat) =>
      match get l, get m with
      | some i, none => set dirs m (.turn i.dir deg)
      | none, some i => set dirs l (.turn i.dir (-deg))
      | _, _ => dirs
    match c with
    | .horizontal l => if (get l).isNone then set dirs l .axis else dirs
    | .vertical l => if (get l).isNone then set dirs l (.turn .axis 90) else dirs
    | .parallel l m => link dirs l m 0
    | .perpendicular l m => link dirs l m 90
    | .angle l m a => link dirs l m a
    | _ => dirs

/-- The directions known now: from two placed points, then through the unused direction
constraints. -/
def dirsNow (cx : Ctx) (st : PlanState) : Array (Option DirInfo) :=
  let seeds := cx.ents.zipIdx.map fun (e, i) =>
    match e.ends? with
    | some (a, b) =>
      if flag st.placed a && flag st.placed b then
        some { key := (cx.keys.getD i none).getD ⟨some i, 0⟩, dir := .of a b, via := none }
      else none
    | none => none
  let rec go : Nat → Array (Option DirInfo) → Array (Option DirInfo)
    | 0, d => d
    | n + 1, d =>
      let d' := dirPass cx st d
      if (d'.map Option.isSome) == (d.map Option.isSome) then d' else go n d'
  go (cx.cons.size + 1) seeds

/-- The straight entity `l` as a line from values found, with its key: through a placed end
along its known direction. -/
def knownLine (cx : Ctx) (st : PlanState) (dirs : Array (Option DirInfo)) (l : Nat) :
    Option (Line × DirKey) := do
  let (a, b) ← cx.ends l
  let i ← dirs.getD l none
  if flag st.placed a then some (⟨a, i.dir⟩, i.key)
  else if flag st.placed b then some (⟨b, i.dir⟩, i.key)
  else none

/-- A locus that a point can be placed on: the locus, the constraints it uses, its key when it
is one line, and its cost (a line 0, a circle 1, two lines 2). -/
structure Cand where
  /-- The locus. -/
  locus : Locus
  /-- The constraints it uses. -/
  uses : List Nat
  /-- The key of its direction, when it is one line. -/
  key : Option DirKey
  /-- Its cost: how many positions it can add, and how hard its numbers are. -/
  cost : Nat
deriving Inhabited

/-- What places a point by itself: a fixed position, or a placed point it is at. -/
def direct (cx : Ctx) (st : PlanState) (p : Nat) : Option Step :=
  (cx.about.getD p []).findSome? fun k =>
    if flag st.used k then none else
    match cx.cons.getD k default with
    | .fixed q x y => if q == p then some (.fix p x y [k]) else none
    | .coincident a b =>
      if a == p && flag st.placed b then some (.same p b [k])
      else if b == p && flag st.placed a then some (.same p a [k]) else none
    | _ => none

/-- The loci of the unplaced point `p` that the unused constraints give now. -/
def loci (cx : Ctx) (st : PlanState) (dirs : Array (Option DirInfo)) (p : Nat) : List Cand :=
  let placed := flag st.placed
  let sized := flag st.sized
  let keyOf := fun (l : Nat) => (cx.keys.getD l none).getD ⟨some l, 0⟩
  let line := fun (l : Line) (k : Nat) (key : Option DirKey) =>
    ({ locus := .line l, uses := [k], key, cost := 0 } : Cand)
  let circle := fun (c : Nat) (r : Len) (k : Nat) =>
    ({ locus := .circle c r, uses := [k], key := none, cost := 1 } : Cand)
  let fromCons := (cx.about.getD p []).flatMap fun k =>
    if flag st.used k then [] else
    match cx.cons.getD k default with
    | .distance a b d =>
      if a == p && cx.point b && placed b then [circle b (.given d) k]
      else if b == p && placed a then [circle a (.given d) k]
      else if a == p && cx.straight b then
        match knownLine cx st dirs b with
        | some (l, key) => [⟨.offset l (.given d), [k], some key, 2⟩]
        | none => []
      else match cx.ends b, dirs.getD b none with
        -- an end of a line of known direction, at the distance `d` from a placed point
        | some (x, y), some i =>
          if (x == p || y == p) && placed a then
            [⟨.offset ⟨a, i.dir⟩ (.given d), [k], some i.key, 2⟩]
          else []
        | _, _ => []
    | .onObject q o =>
      if q == p && cx.straight o then
        match knownLine cx st dirs o with
        | some (l, key) => [line l k (some key)]
        | none => []
      else match cx.centre o with
        | some c =>
          if q == p && placed c && sized o then [circle c (.radius o) k]
          else if c == p && placed q && sized o then [circle q (.radius o) k]
          else []
        | none => []
    | .equal a b =>
      let one := fun (a b : Nat) =>
        match cx.ends a, cx.ends b with
        | some (x, y), some (u, v) =>
          if !(placed u && placed v) then [] else
          if x == p && placed y then [circle y (.between u v) k]
          else if y == p && placed x then [circle x (.between u v) k] else []
        | _, _ => []
      one a b ++ one b a
    | .tangent a b inner =>
      match cx.ends a, cx.centre b, cx.ends b, cx.centre a with
      | some _, some _, _, _ => lineRound k a b
      | _, _, some _, some _ => lineRound k b a
      | _, _, _, _ => roundRound k a b inner
    | _ => []
  -- A segment with a known direction from an unused constraint and a placed other end.
  let fromDirs := cx.ents.zipIdx.toList.filterMap fun (e, l) =>
    match e.ends?, dirs.getD l none with
    | some (a, b), some { dir, via := some k, .. } =>
      if flag st.used k then none
      else if a == p && placed b then some (line ⟨b, dir⟩ k (some (keyOf l)))
      else if b == p && placed a then some (line ⟨a, dir⟩ k (some (keyOf l)))
      else none
    | _, _ => none
  fromCons ++ fromDirs
where
  /-- The loci from the constraint `k`: the straight entity `l` touches the round entity `o`.
  -/
  lineRound (k l o : Nat) : List Cand :=
    let placed := flag st.placed
    match cx.ends l, cx.centre o with
    | some (a, b), some c =>
      let keyOf := (cx.keys.getD l none).getD ⟨some l, 0⟩
      let dir := (dirs.getD l none).map (·.dir)
      -- the point where the line touches: an end of the line on the circle
      let touchAt := if cx.rim o a then some (a, b) else if cx.rim o b then some (b, a) else none
      let asTouch := match touchAt with
        | some (t, other) =>
          if t != p || !placed c then [] else
          match dir with
          | some d => [⟨.line ⟨c, .turn d 90⟩, [k], some (keyOf.turn 90), 0⟩]
          | none =>
            if placed other then [⟨.thales c other, [k], none, 1⟩] else []
        | none => []
      let asCentre :=
        if c != p then [] else
        let foot := match touchAt, dir with
          | some (t, _), some d =>
            if placed t then [⟨.line ⟨t, .turn d 90⟩, [k], some (keyOf.turn 90), 0⟩] else []
          | _, _ => []
        let away := match knownLine cx st dirs l with
          | some (line, key) =>
            if flag st.sized o then [⟨.offset line (.radius o), [k], some key, 2⟩] else []
          | none => []
        foot ++ away
      asTouch ++ asCentre
    | _, _ => []
  /-- The loci from the constraint `k`: the round entities `o` and `o'` touch. -/
  roundRound (k o o' : Nat) (inner : Bool) : List Cand :=
    let placed := flag st.placed
    let sized := flag st.sized
    match cx.centre o, cx.centre o' with
    | some c, some c' =>
      -- a point on both circles, where they touch
      let shared := cx.rims.filterMap fun (q, r) => if r == o && cx.rim o' q then some q else none
      let atShared := shared.flatMap fun t =>
        if t == p && placed c && placed c' then
          [⟨.line ⟨c, .of c c'⟩, [k], none, 0⟩]
        else if c' == p && placed c && placed t then
          [⟨.line ⟨c, .of c t⟩, [k], none, 0⟩]
        else if c == p && placed c' && placed t then
          [⟨.line ⟨c', .of c' t⟩, [k], none, 0⟩]
        else []
      let both := if inner then Len.sub (.radius o) (.radius o') else .add (.radius o) (.radius o')
      let byCentres :=
        if !(sized o && sized o') then []
        else if c' == p && placed c then [⟨.circle c both, [k], none, 1⟩]
        else if c == p && placed c' then [⟨.circle c' both, [k], none, 1⟩]
        else []
      if shared.isEmpty then byCentres else atShared
    | _, _ => []

/-- How a radius can be found now: the first unused constraint that gives it. -/
def sizeOf (cx : Ctx) (st : PlanState) (dirs : Array (Option DirInfo)) (o : Nat) :
    Option Step := do
  let c ← cx.centre o
  (cx.about.getD o []).findSome? fun k =>
    if flag st.used k then none else
    let placed := flag st.placed
    match cx.cons.getD k default with
    | .radius q r => if q == o then some (.size o (.given r) [k]) else none
    | .equal a b =>
      let other := if a == o then b else a
      if (a == o || b == o) && cx.round other && flag st.sized other then
        some (.size o (.radius other) [k]) else none
    | .onObject t q =>
      if q == o && placed t && placed c then some (.size o (.between c t) [k]) else none
    | .tangent a b inner =>
      let other := if a == o then b else a
      if cx.straight other then
        if placed c then (knownLine cx st dirs other).map fun (l, _) => .size o (.fromLine c l) [k]
        else none
      else match cx.centre other with
        | some c' =>
          if !inner && placed c && placed c' && flag st.sized other then
            some (.size o (.sub (.between c c') (.radius other)) [k])
          else none
        | none => none
    | _ => none

/-- The choices that can pick among the positions of the points `ps` once they are placed: those
about one of them whose other points are placed or among them. -/
def deciders (cx : Ctx) (st : PlanState) (ps : List Nat) : List Nat :=
  cx.sketch.choices.zipIdx.filterMap fun (c, j) =>
    let pts := c.points
    if pts.any ps.contains && pts.all fun q => ps.contains q || flag st.placed q then some j
    else none

/-- The most pairs of loci a meeting keeps to try when its first pair comes out as one curve. -/
def maxAlts : Nat := 6

/-- The meetings of two loci of `p`: two loci that use different constraints and are not two
parallel lines, by increasing cost (a pair's cost is the sum of its loci's, at most 4), and in the
order of the loci within one cost. -/
def pairs (cands : List Cand) : List (Nat × Cand × Cand) :=
  let all := cands.zipIdx.flatMap fun (a, i) =>
    (cands.drop (i + 1)).filterMap fun b =>
      let parallel := match a.key, b.key with
        | some x, some y => x.parallel y
        | _, _ => false
      if parallel || a.uses.any b.uses.contains then none
      else some (a.cost + b.cost, a, b)
  (List.range 5).flatMap fun c => all.filter (·.1 == c)

/-- The best meeting of two loci of `p`, with the cost and the next pairs to try. -/
def bestPair (cands : List Cand) : Option (Nat × Cand × Cand × List (Locus × Locus × List Nat)) :=
  match pairs cands with
  | (cost, a, b) :: rest =>
    some (cost, a, b, (rest.take maxAlts).map fun (_, x, y) => (x.locus, y.locus, x.uses ++ y.uses))
  | [] => none

/-- Two unplaced points placed together: the ends `p` and `q` of a straight entity that touches
the round entity `o` at `p` and `o'` at `q`, with both centres placed and both radii found. -/
def touchStep (cx : Ctx) (st : PlanState) : Option Step :=
  let free := fun (k : Nat) => !flag st.used k
  -- the unused tangent constraints between a straight and a round entity, as (k, l, o)
  let tangents := cx.cons.zipIdx.toList.filterMap fun (c, k) =>
    if !free k then none else
    match c with
    | .tangent a b _ =>
      if cx.straight a && cx.round b then some (k, a, b)
      else if cx.round a && cx.straight b then some (k, b, a) else none
    | _ => none
  -- the unused constraint that puts the point `p` on the round entity `o`
  let onAt := fun (p o : Nat) => cx.cons.zipIdx.toList.findSome? fun (c, k) =>
    match c with
    | .onObject q r => if q == p && r == o && free k then some k else none
    | _ => none
  tangents.findSome? fun (k, l, o) =>
    tangents.findSome? fun (k', l', o') =>
      if k == k' || l != l' then none else do
      let (a, b) ← cx.ends l
      let c ← cx.centre o
      let c' ← cx.centre o'
      let (p, q) ← if cx.rim o a && cx.rim o' b then some (a, b) else none
      if flag st.placed p || flag st.placed q || !(flag st.placed c && flag st.placed c') ||
          !(flag st.sized o && flag st.sized o') then none
      else
        let m ← onAt p o
        let m' ← onAt q o'
        some (.touch p q c (.radius o) c' (.radius o') [k, k', m, m'] (deciders cx st [p, q]))

/-- The next step: a radius, a point placed by itself, the best meeting of two loci, or two
points that touch two circles; `none` when no step can be taken. -/
def next (cx : Ctx) (st : PlanState) : Option Step :=
  let dirs := dirsNow cx st
  let n := cx.ents.size
  let rounds := (List.range n).filter fun o => cx.round o && !flag st.sized o
  let points := (List.range n).filter fun p => cx.point p && !flag st.placed p
  (rounds.findSome? (sizeOf cx st dirs)).orElse fun _ =>
  (points.findSome? (direct cx st)).orElse fun _ =>
  let none' : Option (Nat × Nat × Cand × Cand × List _) := none
  let best := points.foldl (init := none') fun best p =>
    match bestPair (loci cx st dirs p), best with
    | some (cost, a, b, alts), some (c, _) =>
      if cost < c then some (cost, p, a, b, alts) else best
    | some (cost, a, b, alts), none => some (cost, p, a, b, alts)
    | none, _ => best
  match best with
  | some (_, p, a, b, alts) =>
    some (.meet p a.locus b.locus (a.uses ++ b.uses) (deciders cx st [p]) alts)
  | none => touchStep cx st

/-- The state after a step. -/
def after (st : PlanState) (step : Step) : PlanState :=
  let placed := step.finds.filterMap fun | .point p => some p | _ => none
  let sized := step.finds.filterMap fun | .radius o => some o | _ => none
  { placed := mark st.placed placed, sized := mark st.sized sized,
    used := mark st.used step.uses, steps := st.steps.push step }

/-- Steps until none can be taken, at most `fuel` of them. -/
def run (cx : Ctx) : Nat → PlanState → PlanState
  | 0, st => st
  | fuel + 1, st =>
    match next cx st with
    | some step => run cx fuel (after st step)
    | none => st

/-- A direction constraint as an edge from one node to another, the nodes being the straight
entities and the `x` axis (the node `axis`): the direction of the second node is that of the
first turned counter-clockwise by the angle in degrees, up to a half turn. -/
def dirEdge (axis : Nat) : Constraint → Option (Nat × Nat × Rat)
  | .horizontal l => some (axis, l, 0)
  | .vertical l => some (axis, l, 90)
  | .parallel l m => some (l, m, 0)
  | .perpendicular l m => some (l, m, 90)
  | .angle l m a => some (l, m, a)
  | _ => none

/-- The direction constraints among `order` (places in `Sketch.all`, taken in that order) that
the ones before them decide by their angles alone: `(k, true)` when the constraint `k` repeats
what they fix, `(k, false)` when it conflicts with it. Each node keeps the node its direction is
known from and the angle from that node; an edge between two nodes known from one node is decided,
and any other edge joins their two groups. -/
def dirDecided (cx : Ctx) (order : List Nat) : List (Nat × Bool) :=
  let axis := cx.ents.size
  let init : Array (Nat × Rat) := (Array.range (axis + 1)).map fun i => (i, 0)
  (order.foldl (init := (init, ([] : List (Nat × Bool)))) fun (lab, out) k =>
    match dirEdge axis (cx.cons.getD k default) with
    | none => (lab, out)
    | some (l, m, d) =>
      let (rl, ol) := lab.getD l (l, 0)
      let (rm, om) := lab.getD m (m, 0)
      if rl == rm then (lab, out ++ [(k, ((om - ol - d) / 180).den == 1)])
      else (lab.map fun (r, o) => if r == rm then (rl, ol + d - om + o) else (r, o), out)).2

/-- Why the steps stopped before every unknown was reached. A direction constraint that the others
decide by their angles alone (`dirDecided`) is over-determined when it conflicts with them, and is
not counted as an equation when it repeats them. Then the sketch is under-determined when more
unknowns than equations are left, and otherwise not constructible by these steps. -/
def stuck (cx : Ctx) (st : PlanState) : Refusal :=
  let s := cx.sketch
  let known := fun | Unknown.point p => flag st.placed p | .radius o => flag st.sized o
  let free := s.unknowns.filter (!known ·)
  let left := (List.range cx.cons.size).filter fun k =>
    !flag st.used k && ((cx.cons.getD k default).unknowns s).any (!known ·)
  let byUse := (List.range cx.cons.size).filter (flag st.used ·) ++
    (List.range cx.cons.size).filter (!flag st.used ·)
  let decided := (dirDecided cx byUse).filter fun (k, _) => left.contains k
  let conflicts := decided.filterMap fun (k, ok) => if ok then none else some k
  let repeats := decided.filterMap fun (k, ok) => if ok then some k else none
  let counted := left.filter (!repeats.contains ·)
  let freedom : Int := ((free.map Unknown.freedom).sum : Nat) -
    ((counted.map fun k => (cx.cons.getD k default).equations).sum : Nat)
  let names := ", ".intercalate (free.map (·.describe s))
  let anchored := s.all.any fun | .fixed .. => true | _ => false
  let repeated := String.join
    (repeats.map fun k => s!"; {s.describe k} repeats what the others fix")
  if !conflicts.isEmpty then
    { kind := .overDetermined, unknowns := free, constraints := conflicts,
      message := s!"over-determined: {"; ".intercalate (conflicts.map fun k =>
        s!"{s.describe k} conflicts with the others")}, by the directions they fix" }
  else if freedom > 0 then
    { kind := .underDetermined, unknowns := free, constraints := counted, freedom,
      message := s!"under-determined: {freedom} degree{if freedom == 1 then "" else "s"} of \
        freedom left by count (unknowns less equations); free: {names}" ++ repeated ++
        (if anchored then "" else "; no point is fixed, so the whole sketch can still move") }
  else
    { kind := .notConstructible, unknowns := free, constraints := counted, freedom,
      message := s!"not constructible by these steps: the constraints fix {names} by their \
        count, but no step reaches them; the constraints among them: \
        {"; ".intercalate (counted.map s.describe)}" ++ repeated }

end Plan

open Plan in
/-- The plan of a sketch: its construction steps and its extra constraints, or why there is none
(a malformed sketch; an under-determined one; one these steps cannot construct). A plan with
extra constraints is over-determined, and the solver says whether each repeats or conflicts. -/
def plan (s : Sketch) : Except Refusal Plan := do
  if let some why := s.malformed then
    throw { kind := .malformed, message := s!"malformed: {why}" }
  let cx := Ctx.of s
  let n := cx.ents.size
  let st : PlanState :=
    { placed := Array.replicate n false, sized := Array.replicate n false,
      used := Array.replicate cx.cons.size false, steps := #[] }
  let st := run cx (2 * n + 1) st
  let known := fun | Unknown.point p => flag st.placed p | .radius o => flag st.sized o
  unless s.unknowns.all known do throw (stuck cx st)
  return { steps := st.steps.toList, extra := (List.range cx.cons.size).filter (!flag st.used ·) }

end Sketch
