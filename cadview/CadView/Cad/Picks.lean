/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.SeveralView

/-!
# What a click on an edge or a face can write

A form takes edges and faces by clicks in the picture, and the text says which ones are meant by a
pick with names, `.edge "base.top" "base.right"`. The entry point `list` gives, for each edge and
each face of a solid in the order of its scene, the pick that means it alone, or leancad's sentence
that says why there is none. Every pick was tried by leancad against the solid
(`LeanKernel.Brep.edgePicks`, `LeanKernel.Brep.facePicks`), so none is made from names here.

With them come the picks for groups of edges (all of a face, and all that no pick tells apart), the
edges that a round goes along with the one that is picked (`LeanKernel.Brep.runOn`), and the
directions of flat faces and straight edges in whole numbers.

The answer is a JSON text with the shape of `Ideil.Core.Cad.PartPicks`.

## Main definitions

* `CadView.Cad.Picks.list`: the entry point.
* `CadView.Cad.Picks.ofBrep`: the picks of one solid.

## Tags

CAD, edge, face, pick, worker
-/

namespace CadView.Cad.Picks

open Lean LeanKernel

/-! ### The answer -/

/-- A pick as the source writes it, or why there is none. -/
structure PickText where
  /-- The term, empty when there is none. -/
  text : String := ""
  /-- Why there is none. -/
  why : String := ""
  deriving ToJson, Inhabited

/-- A pick for several edges, with their places. -/
structure GroupPick where
  /-- The term, empty when there is none. -/
  text : String := ""
  /-- The places of its edges. -/
  edges : Array Nat := #[]
  deriving ToJson, Inhabited

/-- A direction in whole numbers, and for a flat face its level along it. -/
structure Heading where
  /-- The three numbers, or none. -/
  numbers : Array String := #[]
  /-- The number `direction · point` of a flat face. -/
  level : String := ""
  deriving ToJson, Inhabited

/-- An edge. -/
structure EdgeWay where
  /-- The pick for it alone. -/
  pick : PickText := {}
  /-- The pick for all edges that cannot be told from it. -/
  group : GroupPick := {}
  /-- The other edges that run on smoothly from it. -/
  chain : Array Nat := #[]
  /-- Its direction. -/
  heading : Heading := {}
  /-- For an edge that `Solid.easedOn` can round: the first edge that runs from the same tip. -/
  tip? : Option Nat := none
  deriving ToJson, Inhabited

/-- A face. -/
structure FaceWay where
  /-- The pick for it. -/
  pick : PickText := {}
  /-- The picks for its edges, one for each of its names. -/
  around : Array GroupPick := #[]
  /-- Its direction, out of the solid. -/
  heading : Heading := {}
  deriving ToJson, Inhabited

/-- The edges and faces of a solid. -/
structure PartPicks where
  /-- The edges in the order of the scene. -/
  edges : Array EdgeWay := #[]
  /-- The faces in the order of the scene. -/
  faces : Array FaceWay := #[]
  deriving ToJson, Inhabited

/-! ### Texts -/

/-- The names `l` as a list term. -/
def namesTerm (l : List String) : String := s!"[{", ".intercalate (l.map String.quote)}]"

/-- The pick `p` as the source writes it, without the arguments that have their default. -/
def edgeText : EdgePick → String
  | .edge a b nth count ends =>
    s!".edge {a.quote} {b.quote}" ++ (if nth == 0 then "" else s!" (nth := {nth})") ++
      (if count == 1 then "" else s!" (count := {count})") ++
      (if ends.isEmpty then "" else s!" (ends := {namesTerm ends})")
  | .around a count => s!".around {a.quote} {count}"

/-- The pick `p` as the source writes it, without the arguments that have their default. -/
def faceText : FacePick → String
  | .face a also count =>
    s!".face {a.quote}" ++ (if also.isEmpty then "" else s!" (also := {namesTerm also})") ++
      (if count == 1 then "" else s!" (count := {count})")

/-- The answer `r` of leancad about one part, written by `text`. -/
def told {α : Type} (text : α → String) : Res α → PickText
  | .ok p => { text := text p }
  | .error e => { why := e.why }

/-- The longest number of a direction, in characters. A longer one comes from a rounded angle, and
nobody would write it. -/
def maxDigits : Nat := 12

/-- The direction `v` in the smallest whole numbers, with the number `d` divided by the same factor,
or nothing when their ratios are no fractions or are too long. -/
def headingOf (v : P3) (d? : Option Surd := none) : Heading := Id.run do
  let some first := [v.x, v.y, v.z].find? (!·.isZero) | return {}
  -- (its sign stays)
  let one := if first.sign < 0 then -first.inv else first.inv
  let part (x : Surd) : Option Rat := (x * one).rat?
  let (some x, some y, some z) := (part v.x, part v.y, part v.z) | return {}
  let den := (x.den.lcm y.den).lcm z.den
  let whole := [x, y, z].map fun (q : Rat) => (q * (den : Rat)).num
  let common := whole.foldl (fun g n => g.gcd n.natAbs) 0
  if common == 0 then return {}
  let numbers := (whole.map fun n => toString (n / (common : Int))).toArray
  if numbers.any (·.length > maxDigits) then return {}
  match d? with
  | none => return { numbers }
  | some d =>
    let some level := part d | return { numbers }
    let level := level * (den : Rat) / (common : Rat)
    let text := if level.den == 1 then toString level.num else s!"{level.num}/{level.den}"
    return { numbers, level := if text.length > 2 * maxDigits then "" else text }

/-! ### The picks of a solid -/

/-- The most edges for which the smooth chains are looked for. -/
def maxChained : Nat := 2000

/-- For each edge of `b` the places of the others that run on smoothly from it. Running on is the
same from either edge, so one search serves a whole chain. -/
def chains (b : Brep) : Array (Array Nat) := Id.run do
  let edges := b.edges.toArray
  let mut out : Array (Array Nat) := Array.replicate edges.size #[]
  if edges.size > maxChained then return out
  let mut done : Array Bool := Array.replicate edges.size false
  for h : i in [0:edges.size] do
    if done[i]?.getD true then continue
    let run := b.runOn [edges[i]]
    let mine := if run.length ≤ 1 then #[i] else
      (Array.range edges.size).filter fun k => (edges[k]?).any fun e => run.any (·.is e)
    for k in mine do
      done := done.setIfInBounds k true
      out := out.setIfInBounds k (mine.filter (· != k))
  return out

/-- For each edge of `b` that runs straight out from the tip of a cone (`Brep.spurOf`) the place of
the first edge from the same tip. -/
def tips (b : Brep) : Array (Option Nat) := Id.run do
  let mut seen : Array (P3 × Nat) := #[]
  let mut out := #[]
  for (e, k) in b.edges.zipIdx do
    let .ok (some c) := b.spurOf e | out := out.push none; continue
    match seen.find? (·.1 == c.tip) with
    | some (_, i) => out := out.push (some i)
    | none => seen := seen.push (c.tip, k); out := out.push (some k)
  return out

/-- The picks of the boundary `b` of `s`. -/
def ofBrep (s : Solid) (b : Brep) : PartPicks := Id.run do
  let edges := b.edges.toArray
  let sides := b.faceSides.toArray
  let names := b.edgeNaming s
  let runs := chains b
  let tips := tips b
  let group (p : EdgePick) (k? : Option Nat) : GroupPick :=
    match b.pickNamed s names [p] with
    | .ok l => if k?.all l.contains then { text := edgeText p, edges := l.toArray } else {}
    | .error _ => {}
  let mut out : PartPicks := {}
  for (r, k) in (b.edgePicks s (List.range edges.size)).zipIdx do
    let alike : GroupPick := match r, names[k]? with
      | .error _, some (x :: rest) => Id.run do
        for a in x.sure do
          for c in rest.flatMap (·.sure) do
            if a == c then continue
            let n := (Brep.fittingEdges [] names false (.edge a c)).length
            if n > 1 then
              let g := group (.edge a c (count := n)) (some k)
              if !g.text.isEmpty then return g
        return {}
      | _, _ => {}
    let heading := match (edges[k]?).map (·.curve) with
      | some (.line _ v) => headingOf v
      | _ => {}
    let way : EdgeWay :=
      { pick := told edgeText r, group := alike, chain := runs[k]?.getD #[], heading
        tip? := tips[k]?.join }
    out := { out with edges := out.edges.push way }
  for (r, k) in (b.facePicks s (List.range sides.size)).zipIdx do
    let around : List GroupPick := match r with
      | .ok (.face a also _) => (a :: also).filterMap fun a =>
        let n := (Brep.fittingEdges [] names false (.around a 0)).length
        if n == 0 then none else some (group (.around a n) none)
      | .error _ => []
    let heading := match (sides[k]?).bind fun (i, o) => (b.surfs[i]?).map (·.facingOut o) with
      | some (.plane n d) => headingOf n (some d)
      | _ => {}
    let way : FaceWay := { pick := told faceText r, around := around.toArray, heading }
    out := { out with faces := out.faces.push way }
  return out

/-- `x` with its edges `n` places further on. -/
def shifted (x : PartPicks) (n : Nat) : PartPicks :=
  let far (l : Array Nat) : Array Nat := l.map (· + n)
  { edges := x.edges.map fun e =>
      { e with chain := far e.chain, group := { e.group with edges := far e.group.edges }
               tip? := e.tip?.map (· + n) }
    faces := x.faces.map fun f =>
      { f with around := f.around.map fun g => { g with edges := far g.edges } } }

/-- The picks of the solid `decl` (`CadView.Cad.View.shapeOf`) as the JSON text of a `PartPicks`. Of
a part of several bodies each body has its own picks, one body after the other as in the scene; a
body without a boundary has no edge and no face there. A loft has no picks. -/
def list (env : Environment) (opts : Options) (decl : Name) :
    BaseIO (Except String String) := do
  let (within, r) ← match ← View.shapeOf env opts decl with
    | .error e => return .error e
    | .ok x => pure x
  if r.loft then return .error "the edges and faces of a loft have no names to pick them by"
  if !r.bodies then
    return (← View.boundaryIn env opts decl within r).map fun (s, b) =>
      (toJson (ofBrep s b)).compress
  match ← SeveralView.bodiesOf within opts r with
  | .error e => return .error e
  | .ok all =>
    let work := all.map fun x => Task.spawn fun _ => match x.boundary.get with
      | .ok b => ofBrep x.solid b
      | .error _ => {}
    let mut out : PartPicks := {}
    for t in work do
      let x := shifted (← IO.wait t) out.edges.size
      out := { edges := out.edges ++ x.edges, faces := out.faces ++ x.faces }
    return .ok (toJson out).compress

end CadView.Cad.Picks
