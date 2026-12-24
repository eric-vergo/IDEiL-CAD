/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import LeanKernel
import CadView.Cad.View

/-!
# Which source text made a face

`CadView.Cad.Source.links` is an entry point of IDEiL's CAD worker, as those of
`CadView.Cad.View`: the worker finds it by name in the environment of the user's file and evaluates
it after it has checked that it is declared here with the type it expects.

## The way

A *piece* is a part of the source text that stands for a solid, for the result of an operation, or
for a function that gives one. The elaborator's record (the information trees) says which term each
piece became.

* **Matching.** Each piece is looked up in the term of its definition (`assign`), from the outside
  in: a piece is searched only inside the term of the piece around it. Variables are compared by
  name and by order. Two pieces that became the same term, and cannot be told apart by what is
  around them, are left out.
* **A noted copy.** Every definition of the file that makes solids and that the solid reaches gets a
  copy (`Copy.visit`) in which the value of each piece carries a note of its own
  (`LeanKernel.Solid.note`), a name that no user text can hold. Unions, intersections, differences
  and placements keep the notes of their parts, so also a solid made under a binder, in a list or by
  recursion shows where it came from.
* **Sides.** A face lies on one side of its surface, and only a part that ends on that side made it
  (`onSide`): a cutter flush with the top of a plate did not make the top.
* **Operations.** A function of the kernel that builds a new recipe, or a function of another
  module, is given its solids without the notes, and what it was given and gave is kept
  (`Entry`). A surface of its result that one of the given solids has comes from there; any other
  is made by the operation.
* **The check.** The copy without its notes must be the very recipe of the solid. Else there are no
  links.

The surface of a face is looked up among the surfaces of the recipe with `LeanKernel.Surf.same`, so
two parts that share a surface both made it. Where a solid comes from a term that no piece stands
for, the innermost piece around it is named, and the face is marked as made somewhere inside it.

Nothing here decides a label or a value: the copies live in an environment that is dropped.

## Main definitions

* `CadView.Cad.Source.links`: the entry point.

## Tags

CAD, source, information tree
-/

namespace CadView.Cad.Source

open Lean Meta LeanKernel

/-! ### Notes while a copy is evaluated -/

/-- What one evaluation of a noted term gave. -/
structure Entry where
  /-- The place of the piece plus one, or `0` for a term that no piece stands for. -/
  piece : Nat
  /-- The place plus one of the definition of another module that made the value, or `0`. -/
  outside : Nat
  /-- True for an operation, whose own parts carry no notes. -/
  op : Bool
  /-- True when the operation was also given something whose solids are not in `inputs`. -/
  loose : Bool
  /-- The solids that the operation was given, with their notes. -/
  inputs : List Solid
  /-- The value of an operation, without notes. -/
  value : Solid
  deriving Inhabited

/-- The entries of the evaluation under way. A CAD worker evaluates one request at a time. -/
private initialize entries : IO.Ref (Array Entry) ← IO.mkRef #[]

/-- The most entries of one evaluation. -/
def maxEntries : Nat := 100000

/-- The start of the names that the notes carry. -/
def noteStart : String := "\x01cad-source:"

/-- The entry that the note `n` names. -/
def entryOf? (n : Note) : Option Nat :=
  match n.tags with
  | [t] => if t.startsWith noteStart then (t.drop noteStart.length).toNat? else none
  | _ => none

/-- `s` without the notes of this module. -/
def strip : Solid → Solid
  | .union a b => .union (strip a) (strip b)
  | .inter a b => .inter (strip a) (strip b)
  | .diff a b => .diff (strip a) (strip b)
  | .note n s => if (entryOf? n).isSome then strip s else .note n (strip s)
  | s => s

/-- True if `a` and `b`, without their notes, are one recipe, their surfaces compared as leancad
compares them. -/
def sameRecipe : Solid → Solid → Bool
  | .note _ a, b => sameRecipe a b
  | a, .note _ b => sameRecipe a b
  | .union a b, .union c d | .inter a b, .inter c d | .diff a b, .diff c d =>
    sameRecipe a c && sameRecipe b d
  | .prim l _, .prim m _ =>
    l.length == m.length && (l.zip m).all fun ((s, x), (t, y)) => x == y && s.same t == some false
  | _, _ => false

/-- `s` without the notes of this module that are not true of what they are around: a note is kept
only when it is around the very recipe that its operation gave (`es`). -/
def sift (es : Array Entry) : Solid → Solid
  | .union a b => .union (sift es a) (sift es b)
  | .inter a b => .inter (sift es a) (sift es b)
  | .diff a b => .diff (sift es a) (sift es b)
  | .note n s =>
    match entryOf? n with
    | none => .note n (sift es s)
    | some i =>
      if (es[i]?).any fun e => e.op && sameRecipe e.value s then .note n (sift es s) else sift es s
  | s => s

/-- Notes one solid (`noteOne`). -/
unsafe def noteOneUnsafe (piece outside : Nat) (op loose : Bool) (inputs : List Solid)
    (s : Solid) : Solid :=
  unsafeBaseIO <| entries.modifyGet fun es =>
    if es.size ≥ maxEntries then (s, es) else
    -- an operation that was given functions of this file can hold what they made as it was
    let inside := if !op then s else if loose then sift es s else strip s
    let value := if op then strip s else .refused default
    (.note { tags := [noteStart ++ toString es.size] } inside,
      es.push { piece, outside, op, loose, inputs, value })

/-- `s` with a note that names a new entry. It has the points of `s`. It is opaque, so that no
theorem can say that it is `s`: the compiled code adds the note. -/
@[implemented_by noteOneUnsafe]
opaque noteOne (piece outside : Nat) (op loose : Bool) (inputs : List Solid) (s : Solid) : Solid

/-- A type whose values hold solids that can be listed and changed one by one. -/
class Holds (α : Type) where
  /-- The solids in a value. -/
  list : α → List Solid
  /-- A value with each solid changed. -/
  map : (Solid → Solid) → α → α

instance : Holds Solid := ⟨fun s => [s], fun f s => f s⟩

instance {α : Type} [Holds α] : Holds (List α) :=
  ⟨(·.flatMap Holds.list), fun f => .map (Holds.map f)⟩

instance {α : Type} [Holds α] : Holds (Array α) :=
  ⟨(·.toList.flatMap Holds.list), fun f => .map (Holds.map f)⟩

instance {α : Type} [Holds α] : Holds (Option α) :=
  ⟨(·.toList.flatMap Holds.list), fun f => .map (Holds.map f)⟩

instance {ε α : Type} [Holds α] : Holds (Except ε α) :=
  ⟨fun | .ok a => Holds.list a | .error _ => [], fun f => .map (Holds.map f)⟩

/-- `a` with each of its solids noted. -/
def noted {α : Type} [Holds α] (piece outside : Nat) (op loose : Bool) (inputs : List Solid)
    (a : α) : α :=
  Holds.map (noteOne piece outside op loose inputs) a

/-- `a` with no solid noted. -/
def stripped {α : Type} [Holds α] (a : α) : α := Holds.map strip a

/-! ### The pieces of the text -/

/-- A piece of the text with the term it became. -/
inductive Node where
  /-- The range, the term in the form of `canon`, and the pieces in it. -/
  | mk (range : Syntax.Range) (key : Expr) (kids : Array Node)
  deriving Inhabited

/-- The range of a node. -/
def Node.range : Node → Syntax.Range | mk r _ _ => r

/-- The term of a node. -/
def Node.key : Node → Expr | mk _ k _ => k

/-- The nodes in a node. -/
def Node.kids : Node → Array Node | mk _ _ k => k

/-- `e` with each free variable replaced by its name and its place in the order of first use, and
without what the elaborator adds beside the term (`mdata`, the kind of a `let`). A variable that
`full?` knows as a definition becomes that constant. -/
partial def canon (name : FVarId → Name) (full? : FVarId → Option Name) (e : Expr) : Expr :=
  (go e).run' {}
where
  /-- The walk, with the places of the variables met. -/
  go (e : Expr) : StateM (Std.HashMap FVarId Nat) Expr := do
    if !e.hasFVar && !e.hasMVar && !e.isMData && e.approxDepth == 0 then return e
    match e with
    | .fvar v =>
      if let some c := full? v then return .const c []
      let m ← get
      let i := m.getD v m.size
      set (m.insert v i)
      return .fvar ⟨(name v).num i⟩
    | .mdata _ e => go e
    | .app f a => return .app (← go f) (← go a)
    | .lam n t b i => return .lam n (← go t) (← go b) i
    | .forallE n t b i => return .forallE n (← go t) (← go b) i
    | .letE n t v b _ => return .letE n (← go t) (← go v) (← go b) false
    | .proj t i b => return .proj t i (← go b)
    | e => return e

/-- The nodes of the tree `t` whose ranges satisfy `keep`; the pieces in any other are lifted to the
place around it. -/
partial def nodesOf (keep : Syntax.Range → Bool) (ctx? : Option Elab.ContextInfo) :
    Elab.InfoTree → Array Node
  | .context i t => nodesOf keep (i.mergeIntoOuter? ctx?) t
  | .hole _ => #[]
  | .node i cs =>
    let kids := cs.foldl (init := #[]) fun a c =>
      a ++ nodesOf keep (i.updateContext? ctx?) c
    match i, ctx? with
    | .ofTermInfo ti, some ctx =>
      match ti.stx.getRange? (canonicalOnly := true) with
      | some r =>
        if ti.isBinder || !keep r then kids else
        let e := (instantiateMVarsCore ctx.mctx ti.expr).1
        if e.hasMVar || e.hasLooseBVars then kids else
        #[.mk r (canon (fun v => (ti.lctx.find? v).elim .anonymous (·.userName))
          ti.lctx.auxDeclToFullName.get? e) kids]
      | none => kids
    | _, _ => kids

/-! ### The places of a term -/

/-- One place of a term. -/
structure Place where
  /-- The path to it. -/
  pos : SubExpr.Pos
  /-- The term there, its variables free. -/
  expr : Expr
  /-- One past the last place inside it, in the list of all. -/
  stop : Nat
  deriving Inhabited

/-- The state of `placesOf`: the places so far and the names of the variables. -/
structure PlacesState where
  /-- The places, an outer one before those in it. -/
  places : Array Place := #[]
  /-- The names of the variables. -/
  names : Std.HashMap FVarId Name := {}

/-- The most places of the term of one definition. -/
def maxPlaces : Nat := 20000

/-- All places of `e`, which stands at `pos`: itself, the arguments of an application, its function
unless it is a constant, the bodies of functions, and the values and bodies of `let`. -/
partial def placesOf (e : Expr) (pos : SubExpr.Pos) : StateT PlacesState (Except String) Unit := do
  let i := (← get).places.size
  if i ≥ maxPlaces then throw "a definition of this solid is too long to follow"
  modify fun s => { s with places := s.places.push ⟨pos, e, 0⟩ }
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    unless f.isConst do placesOf f (pos.pushNaryFn args.size)
    for h : j in [0:args.size] do placesOf args[j] (pos.pushNaryArg args.size j)
  | .lam n _ b _ => under n b pos.pushBindingBody
  | .letE n _ v b _ =>
    placesOf v pos.pushLetValue
    under n b pos.pushLetBody
  | .proj _ _ b => placesOf b pos.pushProj
  | _ => pure ()
  modify fun s => { s with places := s.places.modify i ({ · with stop := s.places.size }) }
where
  /-- The places of the body `b` of a binder named `n`. -/
  under (n : Name) (b : Expr) (pos : SubExpr.Pos) : StateT PlacesState (Except String) Unit := do
    let v : FVarId := ⟨.num `_place (← get).names.size⟩
    modify fun s => { s with names := s.names.insert v n }
    placesOf (b.instantiate1 (.fvar v)) pos

instance : BEq SubExpr.Pos := inferInstanceAs (BEq Nat)

instance : Hashable SubExpr.Pos := inferInstanceAs (Hashable Nat)

/-- The ranges of the pieces that stand for each place (its number in `PlacesState.places`), the
outermost first. -/
abbrev Found := Std.HashMap Nat (Array Syntax.Range)

/-- The range of the piece that a face can lead to, for each place that has one. -/
abbrev Chosen := Std.HashMap SubExpr.Pos Syntax.Range

/-- Finds the places of `nodes` among those of `st` from `lo` to `hi`. A node that is nowhere there
gives way to the nodes in it. The nodes are taken from the largest term to the smallest, and a place
inside one already given to another node is no longer open; two nodes with one term both lose it. -/
partial def assign (st : PlacesState) (lo hi : Nat) (nodes : Array Node) (found : Found) :
    Found := Id.run do
  let keyAt := fun (i : Nat) =>
    canon (st.names.getD · .anonymous) (fun _ => none) st.places[i]!.expr
  let at_ := fun (n : Node) (taken : Array (Nat × Nat)) => Id.run do
    let mut out := #[]
    for i in [lo:hi] do
      let e := st.places[i]!.expr
      if e.getAppNumArgs != n.key.getAppNumArgs then continue
      if e.getAppFn.isConst != n.key.getAppFn.isConst then continue
      if e.getAppFn.isConst && e.getAppFn.constName! != n.key.getAppFn.constName! then continue
      if taken.any fun (a, b) => a ≤ i && i < b then continue
      if keyAt i == n.key then out := out.push i
    return out
  -- the nodes that have a place, the others replaced by those in them
  let rec settle (taken : Array (Nat × Nat)) (n : Node) : Array (Node × Array Nat) :=
    let places := at_ n taken
    if places.isEmpty then n.kids.flatMap (settle taken) else #[(n, places)]
  let mut found := found
  let mut taken : Array (Nat × Nat) := #[]
  let mut open_ := nodes.flatMap (settle #[])
  while !open_.isEmpty do
    let size := fun (p : Node × Array Nat) =>
      let i := p.2[0]!; st.places[i]!.stop - i
    let big := open_.foldl (fun m p => max m (size p)) 0
    let some (n, _) := open_.find? (size · == big) | break
    let (same, rest) := open_.partition (·.1.key == n.key)
    let places := at_ n taken
    if same.size == 1 then
      for i in places do
        found := found.insert i ((found.getD i #[]).push n.range)
        found := assign st i st.places[i]!.stop n.kids found
    else
      -- none of the places in `found` for a term that two pieces stand for
      for i in places do found := found.erase i
    taken := taken ++ places.map fun i => (i, st.places[i]!.stop)
    open_ := rest.flatMap fun (m, _) => settle taken m
  return found

/-- One range for each place of `found`: the innermost that holds the ranges chosen inside the
place. A term whose text lies elsewhere has none, as the rest of a `do` block has when the
elaborator records it at one of its lines. -/
def choose (st : PlacesState) (found : Found) : Chosen := Id.run do
  let mut out : Chosen := {}
  -- from the last place to the first: the places inside one come after it
  let mut chosen : Array (Nat × Syntax.Range) := #[]
  for k in [0:st.places.size] do
    let i := st.places.size - 1 - k
    let some ranges := found[i]? | continue
    let place := st.places[i]!
    let inside := chosen.filter (·.1 < place.stop)
    let some r := ranges.reverse.find? fun r =>
      inside.all fun (_, q) => r.start ≤ q.start && q.stop ≤ r.stop | continue
    out := out.insert place.pos r
    chosen := chosen.push (i, r)
  return out

/-! ### The noted copies -/

/-- A piece that a face can lead to: the definition that holds it, its module when that is not this
file, and its range: line and column of its start and of its end, both from 0. -/
structure Piece where
  /-- The definition. -/
  holder : Name
  /-- The module. -/
  module? : Option Name := none
  /-- The start. -/
  start : Nat × Nat
  /-- The end. -/
  stop : Nat × Nat
  deriving BEq, Hashable, Inhabited

/-- The state of the copying. -/
structure CopyState where
  /-- The pieces. -/
  pieces : Array Piece := #[]
  /-- Their places. -/
  index : Std.HashMap Piece Nat := {}
  /-- The definitions copied or to be copied, with the names of the copies. -/
  copies : NameMap Name := {}
  /-- Those still to be copied. -/
  todo : List Name := []
  /-- Whether a type that a constant names holds solids. -/
  holds : NameMap Bool := {}

/-- What the copying of one definition reads. -/
structure CopyCtx where
  /-- The definition. -/
  holder : Name
  /-- The text of the file. -/
  map : FileMap
  /-- The pieces of its places. -/
  found : Chosen

/-- The monad of the copying. -/
abbrev CopyM := ReaderT CopyCtx <| StateRefT CopyState MetaM

/-- True if the declaration `c` is of this file. -/
def ofFile (env : Environment) (c : Name) : Bool := (env.getModuleIdxFor? c).isNone

/-- The module of the imported declaration `c`. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  ((env.getModuleIdxFor? c).bind (env.allImportedModuleNames[·.toNat]?)).getD .anonymous

/-- The functions of the kernel that keep the notes of the solids they are given and add no
surface: the Boolean operations, the placements and the notes. -/
def clearKernel : List Name :=
  [``Solid.union, ``Solid.inter, ``Solid.diff, ``Solid.note, ``Solid.instUnion, ``Solid.instInter,
    ``Solid.instSDiff, ``Solid.cuts, ``Solid.placed, ``Solid.moved, ``Solid.scaled, ``Solid.turned,
    ``Solid.turnedBy, ``Solid.upright, ``Solid.tagged, ``Solid.withTags, ``Solid.withMark,
    ``Solid.noted]

/-- True if a value of a type that names the constant `c` can hold a solid: `c` is
`LeanKernel.Solid`, or a type or a definition whose own declaration names such a constant. -/
partial def constHolds (c : Name) : StateRefT CopyState MetaM Bool := do
  if c == ``Solid then return true
  if let some b := (← get).holds.find? c then return b
  modify fun s => { s with holds := s.holds.insert c false }
  let used ← match (← getEnv).find? c with
    | some (.inductInfo i) =>
      i.ctors.foldlM (init := #[]) fun a k => return a ++ (← getConstInfo k).type.getUsedConstants
    | some (.defnInfo d) =>
      -- a definition stands for a type only when its own type ends in a sort
      if d.type.getForallBody.isSort then pure d.value.getUsedConstants else pure #[]
    | _ => pure #[]
  let b ← used.anyM constHolds
  modify fun s => { s with holds := s.holds.insert c b }
  return b

/-- True if a value of the type `t`, or what a function of that type gives, can hold a solid. -/
partial def typeHolds (t : Expr) : StateRefT CopyState MetaM Bool := do
  let rec last : Expr → Expr
    | .forallE _ _ b _ => last b
    | .mdata _ e => last e
    | e => e
  (last t).getUsedConstants.anyM constHolds

/-- The value to copy for the definition `c` of this file, `none` when it has none that runs: the
twin that the compiler runs for a recursive definition, with its calls of itself by the name of the
definition, else its own value. -/
def valueOf? (c : Name) : MetaM (Option Expr) := do
  let env ← getEnv
  if (Compiler.getImplementedBy? env c).isSome || isExtern env c then return none
  let some info := env.find? c | return none
  let v? := match env.find? (Compiler.mkUnsafeRecName c) with
    | some (.defnInfo d) => some d.value
    | _ => match info with
      | .defnInfo d => some d.value
      | _ => none
  return v?.map fun v => v.replace fun
    | .const n us => (Compiler.isUnsafeRecName? n).map (.const · us)
    | _ => none

/-- `e` with the proofs that the elaborator set apart put back, and without `mdata`. -/
partial def plain (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let aux? := fun (e : Expr) => do
    let .const c us := e.getAppFn | none
    unless ofFile env c && (c.componentsRev.head?.any fun n => n.toString.startsWith "_proof_") do
      none
    let info ← env.find? c
    let v ← info.value? (allowOpaque := true)
    some ((v.instantiateLevelParams info.levelParams us).beta e.getAppArgs)
  let e := e.replace aux?
  return canonLets e
where
  /-- `e` without `mdata` and with every `let` of one kind. -/
  canonLets (e : Expr) : Expr := e.replace fun
    | .mdata _ e => some (canonLets e)
    | .letE n t v b true => some (canonLets (.letE n t v b false))
    | _ => none

namespace Copy

/-- The place of the piece `p` plus one. -/
def pieceIndex (p : Piece) : CopyM Nat := do
  if let some i := (← get).index[p]? then return i + 1
  let i := (← get).pieces.size
  modify fun s => { s with pieces := s.pieces.push p, index := s.index.insert p i }
  return i + 1

/-- The place plus one of the piece at `pos`, `0` for none. -/
def pieceAt (pos : SubExpr.Pos) : CopyM Nat := do
  let ctx ← read
  let some r := ctx.found[pos]? | return 0
  let p := fun (i : String.Pos.Raw) => let q := ctx.map.toPosition i; (q.line - 1, q.column)
  pieceIndex { holder := ctx.holder, start := p r.start, stop := p r.stop }

/-- The place plus one of the definition `c` of another module than leancad's and Lean's own, `0`
when it is not one or its place is not known. -/
def outsideAt (c : Name) : CopyM Nat := do
  let env ← getEnv
  if ofFile env c then return 0
  let m := moduleOf env c
  if [`LeanKernel, `CadView, `Init, `Std, `Lean].contains m.getRoot then return 0
  let some r ← findDeclarationRanges? c | return 0
  let p := fun (q : Position) => (q.line - 1, q.column)
  pieceIndex { holder := c, module? := m, start := p r.range.pos, stop := p r.range.endPos }

/-- The copy of the constant `c`, when it is a definition of this file that makes solids. -/
def copyOf? (c : Name) : CopyM (Option Name) := do
  if let some n := (← get).copies.find? c then return some n
  let env ← getEnv
  unless ofFile env c do return none
  if env.isConstructor c || isMatcherCore env c || env.isProjectionFn c then return none
  let info ← getConstInfo c
  unless info.isDefinition || info matches .opaqueInfo _ do return none
  unless ← typeHolds info.type do return none
  if (← valueOf? c).isNone then return none
  let n := .str (.str c "_cadSource") "copy"
  modify fun s => { s with copies := s.copies.insert c n, todo := c :: s.todo }
  -- the name alone, so that terms with it have a type; `copyAll` drops it before it adds the copies
  addDecl <| .axiomDecl
    { name := n, levelParams := info.levelParams, type := info.type, isUnsafe := true }
  return some n

/-- How a constant treats the solids it is given. -/
inductive Kind where
  /-- It keeps their notes and makes no surface of its own that it does not note. -/
  | clear
  /-- It may build a new recipe. -/
  | op
  deriving BEq

/-- The kind of the constant `c`, which is not copied. A function whose type names no type of
solids can only hand on the solids that it is given. -/
def kindOf (c : Name) : CopyM Kind := do
  let env ← getEnv
  if clearKernel.contains c then return .clear
  if c == ``Solid.prim || c == ``Solid.refused then return .op
  if env.isConstructor c || isMatcherCore env c || env.isProjectionFn c || isCasesOnRecursor env c
    then return .clear
  let used := (← getConstInfo c).type.getUsedConstants
  return if ← used.anyM (constHolds ·) then .op else .clear

/-- The term `e` noted, when its type is one whose solids can be listed (`Holds`). -/
def note? (piece outside : Nat) (op loose : Bool) (inputs e : Expr) : CopyM (Option Expr) := do
  let t ← instantiateMVars (← whnfR (← inferType e))
  let some inst ← synthInstance? (← mkAppM ``Holds #[t]) | return none
  return some <| mkAppN (mkConst ``noted)
    #[t, inst, mkRawNatLit piece, mkRawNatLit outside, toExpr op, toExpr loose, inputs, e]

/-- What `visit` found out of a term: `hidden` is a constant whose value holds solids that carry no
notes. -/
structure Seen where
  /-- The noted term. -/
  expr : Expr
  /-- The constant. -/
  hidden? : Option Name := none

mutual

/-- The noted copy of the term `e` at `pos`. A term that makes no solid stays as it is. -/
partial def visit (e : Expr) (pos : SubExpr.Pos) : CopyM Seen := do
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      let r ← visit (b.instantiate1 x) pos.pushBindingBody
      return { r with expr := ← mkLambdaFVars #[x] r.expr }
  | .letE n t v b _ =>
    let v' ← visit v pos.pushLetValue
    withLetDecl n t v'.expr fun x => do
      let r ← visit (b.instantiate1 x) pos.pushLetBody
      let body ← mkLetFVars (usedLetOnly := false) #[x] r.expr
      return { expr := body, hidden? := r.hidden? <|> v'.hidden? }
  | .proj s i b =>
    unless ← typeHolds (← inferType e) do return { expr := e }
    let r ← visit b pos.pushProj
    clear { r with expr := .proj s i r.expr } pos
  | .fvar _ | .const .. | .app .. =>
    unless ← typeHolds (← instantiateMVars (← inferType e)) do return { expr := e }
    let t ← whnfR (← inferType e)
    if t.isForall then
      -- a function that is not written as one: its values are noted
      forallTelescopeReducing t fun xs _ => do
        let r ← call (mkAppN e xs) e.getAppNumArgs pos
        return { r with expr := ← mkLambdaFVars xs r.expr }
    else call e e.getAppNumArgs pos
  | _ => return { expr := e }

/-- The noted copy of the call `e`, whose first `own` arguments stand in the text at `pos`. -/
partial def call (e : Expr) (own : Nat) (pos : SubExpr.Pos) : CopyM Seen := do
  let f := e.getAppFn
  let args := e.getAppArgs
  let mut hidden? : Option Name := none
  let mut out := #[]
  for h : j in [0:args.size] do
    let a := args[j]
    if j < own && (← typeHolds (← instantiateMVars (← inferType a))) && !(← isType a) then
      let r ← visit a (pos.pushNaryArg own j)
      hidden? := hidden? <|> r.hidden?
      out := out.push r.expr
    else out := out.push a
  let (f', kind) ← match f with
    | .const c us =>
      match ← copyOf? c with
      | some n => pure (.const n us, Kind.clear)
      | none => pure (f, ← kindOf c)
    | .fvar _ => pure (f, .clear)
    | _ =>
      let r ← visit f (if own == 0 then pos else pos.pushNaryFn own)
      hidden? := hidden? <|> r.hidden?
      pure (r.expr, .clear)
  if kind == .clear && hidden?.isNone then return ← clear { expr := mkAppN f' out } pos
  -- an operation: it gets its solids without notes, and they are kept beside its value
  let rec bind (j : Nat) (given : Array Expr) (inputs : Array Expr) (loose : Bool) :
      CopyM Seen := do
    if h : j < out.size then
      let a := out[j]
      let t ← instantiateMVars (← whnfR (← inferType a))
      if (← isType a) || !(← typeHolds t) then return ← bind (j + 1) (given.push a) inputs loose
      match ← synthInstance? (← mkAppM ``Holds #[t]) with
      | some inst =>
        withLetDecl (.mkSimple s!"given_{j}") t a fun x => do
          let r ← bind (j + 1) (given.push (mkAppN (mkConst ``stripped) #[t, inst, x]))
            (inputs.push (mkAppN (mkConst ``Holds.list) #[t, inst, x])) loose
          return { r with expr := ← mkLetFVars (usedLetOnly := false) #[x] r.expr }
      | none =>
        -- a constant of another module holds none of this file's solids
        let foreign := a.isConst && hidden?.isSome
        bind (j + 1) (given.push a) inputs (loose || !foreign)
    else
      let all ← inputs.foldrM (init := ← mkListLit (mkConst ``Solid) []) fun a l =>
        mkAppM ``List.append #[a, l]
      let c? := hidden? <|> f.constName?
      let outside ← match c? with
        | some c => outsideAt c
        | none => pure 0
      let e' := mkAppN f' given
      match ← note? (← pieceAt pos) outside true loose all e' with
      | some n => return { expr := n }
      | none => return { expr := e', hidden? := c? }
  bind 0 #[] #[] false

/-- The term `r` that keeps the notes of its parts, with the note of its own piece, if one stands
for it. -/
partial def clear (r : Seen) (pos : SubExpr.Pos) : CopyM Seen := do
  let p ← pieceAt pos
  if p == 0 || r.hidden?.isSome then return r
  let some e ← note? p 0 false false (← mkListLit (mkConst ``Solid) []) r.expr | return r
  return { r with expr := e }

end

end Copy

/-! ### The surfaces of a noted recipe -/

/-- A surface where a recipe has it. -/
structure Spot where
  /-- The surface. -/
  surf : Surf
  /-- The side of it on which the recipe ends there: true when the solid that this place gives lies
  inside the surface, as `LeanKernel.Use.out` counts. -/
  out : Bool
  /-- The entries of the notes around it, the innermost first, each with the place of the surface
  among those inside that note. -/
  notes : List (Nat × Nat)
  deriving Inhabited

/-- Every surface of `s`, in the order of `LeanKernel.Solid.surfsOf`. -/
def spots (s : Solid) : Array Spot :=
  go s true [] #[]
where
  /-- The surfaces of `s` after `out`, inside the notes `above`: each an entry and the number of
  surfaces before the note. `add` is false where `s` is taken away. -/
  go (s : Solid) (add : Bool) (above : List (Nat × Nat)) (out : Array Spot) : Array Spot :=
    match s with
    | .prim sides _ => sides.foldl (init := out) fun out (t, flip) =>
        out.push ⟨t, add != flip, above.map fun (i, first) => (i, out.size - first)⟩
    | .union a b | .inter a b => go b add above (go a add above out)
    | .diff a b => go b (!add) above (go a add above out)
    | .refused _ => out
    | .note n s =>
      match entryOf? n with
      | some i => go s add ((i, out.size) :: above) out
      | none => go s add above out

/-- The places of `l` with the surface `t` where the solid ends on the side `out` of it. A solid
grows with each part that is added and shrinks with each that is taken away, so a face on one side
of a surface comes from such a place alone: the end of a cutter flush with a face makes none of
it. -/
def onSide (l : Array Spot) (t : Surf) (out : Bool) : Array Spot :=
  l.filter fun s => (t.same s.surf).any fun turned => (s.out != turned) == out

/-- What made a surface. -/
structure Origin where
  /-- The makers, or none when they are not known. -/
  makers : Array Nat := #[]
  /-- The pieces around them, the innermost first. -/
  around : Array Nat := #[]
  deriving Inhabited

/-- The two origins of one surface as one. A piece around both comes after those around one. -/
def Origin.join (a b : Origin) : Origin :=
  let makers := b.makers.foldl (fun m p => if m.contains p then m else m.push p) a.makers
  let rest := (a.around.filter (!b.around.contains ·)) ++ b.around
  { makers, around := rest }

/-- `o` with the piece `p` around it (a place plus one, `0` for none). -/
def Origin.within (o : Origin) (p : Nat) : Origin :=
  if p == 0 || o.around.contains (p - 1) then o else { o with around := o.around.push (p - 1) }

/-- What `originOf` keeps: the origin of each surface of an operation's value, and the surfaces of
the solids it was given. -/
structure OriginState where
  /-- By entry and place of the surface. -/
  known : Std.HashMap (Nat × Nat) Origin := {}
  /-- By entry. -/
  given : Std.HashMap Nat (Array Spot) := {}
  /-- By entry. -/
  values : Std.HashMap Nat (Array Spot) := {}

/-- The origin of a surface inside the notes `notes` (`Spot.notes`). -/
partial def originOf (es : Array Entry) (notes : List (Nat × Nat)) : StateM OriginState Origin := do
  let (i, k) :: outer := notes | return {}
  let some e := es[i]? | return {}
  let inner ← if e.op then made e i k else pure {}
  let o := inner.within e.piece
  return outer.foldl (fun o (j, _) => o.within ((es[j]?).elim 0 (·.piece))) o
where
  /-- The origin of the surface `k` of the value of the operation `i`, its own piece left out unless
  it made the surface. -/
  made (e : Entry) (i k : Nat) : StateM OriginState Origin := do
    if let some o := (← get).known[(i, k)]? then return o
    let given ← match (← get).given[i]? with
      | some l => pure l
      | none =>
        let l := e.inputs.foldl (fun a s => a ++ spots s) #[]
        modify fun s => { s with given := s.given.insert i l }
        pure l
    let values ← match (← get).values[i]? with
      | some l => pure l
      | none =>
        let l := spots e.value
        modify fun s => { s with values := s.values.insert i l }
        pure l
    let some t := values[k]? | return {}
    let from_ := onSide given t.surf t.out
    let o ← if from_.isEmpty then
        let own := if e.loose then #[] else
          (#[e.outside, e.piece].filter (· != 0)).map (· - 1)
        pure { makers := own.extract 0 1, around := own }
      else from_.foldlM (init := ({} : Origin)) fun o s => return o.join (← originOf es s.notes)
    modify fun s => { s with known := s.known.insert (i, k) o }
    return o

/-! ### The entry point -/

/-- The most pieces of an answer. -/
def maxParts : Nat := 4096

/-- The most pieces of one face. -/
def maxPerFace : Nat := 64

/-- A piece in an answer: its key, the module that holds it (`none`: this file), the line and column
of its start and of its end, and the piece around it. -/
abbrev Part := String × Option Name × (Nat × Nat) × (Nat × Nat) × Option Nat

/-- The answer of `links`: the pieces, for each face the places of those that made its surface and
of those around them, and for each face how many, at the start of its list, made it. -/
abbrev Answer := Array Part × Array (Array Nat) × Array Nat

/-- `a` comes before `b` in a text. -/
def before (a b : Nat × Nat) : Bool := a.1 < b.1 || a.1 == b.1 && a.2 < b.2

/-- The pieces in the order of an answer, with the new place of each: by definition, then in the
order of the text, an outer piece before those in it. -/
def arrange (pieces : Array Piece) : Array Part × Array Nat := Id.run do
  let holders := pieces.foldl (fun a p => if a.contains p.holder then a else a.push p.holder) #[]
  let rank := fun (p : Piece) => (holders.idxOf? p.holder).getD 0
  let order := (Array.range pieces.size).qsort fun i j =>
    let (a, b) := (pieces[i]!, pieces[j]!)
    if rank a != rank b then rank a < rank b
    else if a.start != b.start then before a.start b.start else before b.stop a.stop
  let mut parts : Array Part := #[]
  let mut place := Array.replicate pieces.size 0
  let mut above : List Nat := []
  let mut holder := Name.anonymous
  let mut count := 0
  for i in order do
    let p := pieces[i]!
    if p.holder != holder then
      holder := p.holder
      count := 0
      above := []
    above := above.dropWhile fun j => before parts[j]!.2.2.2.1 p.stop
    place := place.set! i parts.size
    let key := s!"{p.holder}#{count}"
    let k := parts.size
    parts := parts.push (key, p.module?, p.start, p.stop, above.head?)
    above := k :: above
    count := count + 1
  return (parts, place)

/-- The nodes of the text of the definition `c` of this file, or of the term of the record `r`. -/
def nodesFor (trees : Array Elab.InfoTree) (map : FileMap) (c : Name) (r? : Option Record) :
    MetaM (Array Node) := do
  let raw := fun (r : DeclarationRange) => (⟨map.ofPosition r.pos, map.ofPosition r.endPos⟩ :
    Syntax.Range)
  let inside := fun (a b : Syntax.Range) => b.start ≤ a.start && a.stop ≤ b.stop
  let some (own, others) ← (match r? with
    | some r => return some ((⟨⟨r.start⟩, ⟨r.stop⟩⟩ : Syntax.Range), #[])
    | none => do
      let some own := (← findDeclarationRanges? c).map (raw ·.range) | return none
      -- the definitions written inside this one (`where`, `let rec`) have pieces of their own
      let names := (← getEnv).constants.map₂.foldl (init := #[]) fun a n _ =>
        if n != c && c.isPrefixOf n then a.push n else a
      let mut others := #[]
      for n in names do
        if let some o := (← findDeclarationRanges? n).map (raw ·.range) then
          if inside o own && o != own then others := others.push o
      return some (own, others) : MetaM (Option (Syntax.Range × Array Syntax.Range))) | return #[]
  let keep := fun r => inside r own && !others.any (inside r ·)
  return trees.flatMap (nodesOf keep none)

/-- The text of the file, from the trees. -/
partial def fileMapOf? : Elab.InfoTree → Option FileMap
  | .context (.commandCtx c) _ => some c.fileMap
  | .context _ t => fileMapOf? t
  | .node _ cs => cs.toArray.findSome? fileMapOf?
  | .hole _ => none

/-- The text of the file, from the trees of its commands in their order. The engine keeps the
commands before an edit with their trees, which have the text as it was then. The last tree has the
newest text, and the texts agree up to the end of each command that was kept. -/
def fileMapIn? (trees : Array Elab.InfoTree) : Option FileMap := trees.findSomeRev? fileMapOf?

/-- Copies every definition that the solid `r` reaches, adds the copies to the environment and gives
the name of that of `r` with the pieces. -/
def copyAll (trees : Array Elab.InfoTree) (map : FileMap) (r : Record) :
    MetaM (Name × Array Piece) := do
  let first := r.decl ++ `_cadSource.copy
  let st : CopyState := { copies := ({} : NameMap Name).insert r.decl first, todo := [r.decl] }
  let all : StateRefT CopyState MetaM (Array DefinitionVal) := do
    let mut decls : Array DefinitionVal := #[]
    repeat
      let c :: rest := (← get).todo | break
      modify ({ · with todo := rest })
      let some v ← valueOf? c | throwError "no value for {c}"
      let v ← plain v
      let info ← getConstInfo c
      let nodes ← nodesFor trees map c (if c == r.decl then some r else none)
      let places ← match (placesOf v .root).run {} with
        | .ok (_, s) => pure s
        | .error e => throwError e
      let found := choose places (assign places 0 places.places.size nodes {})
      let seen ← (Copy.visit v .root).run { holder := c, map, found }
      decls := decls.push {
        name := ((← get).copies.find? c).get!, levelParams := info.levelParams, type := info.type
        value := ← instantiateMVars seen.expr, hints := .opaque, safety := .unsafe }
    return decls
  let (decls, st) ← withoutModifyingEnv (all.run st)
  let d := Declaration.mutualDefnDecl decls.toList
  addDecl d
  compileDecl d
  return (first, st.pieces)

/-- The links of the solid of the record `r`. -/
def linksOf (trees : Array Elab.InfoTree) (r : Record) : MetaM Answer := do
  let some map := fileMapIn? trees | throwError "the text of the file is not known"
  let env ← getEnv
  let opts ← getOptions
  let ok {α : Type} (x : Except String α) : MetaM α := ofExcept x
  let (copy, pieces) ← copyAll trees map r
  let plainOnes ← ok <| evalWith env opts r.decl r.result fun s =>
    s.toOption.bind fun s => (boundary? s).toOption.map fun b => (s, b)
  let some (s, b) := plainOnes | throwError "this solid has no boundary"
  entries.set #[]
  let noted? ← ok <| evalWith (← getEnv) opts copy r.result (·.toOption)
  let es ← entries.modifyGet fun es => (es, #[])
  let some noted := noted? | throwError "the noted copy of this solid is refused"
  if es.size ≥ maxEntries then throwError "this solid has too many parts to follow to the source"
  unless sameRecipe s noted do
    throwError "this solid looks at its own recipe, so its parts are not followed to the source"
  let all := spots noted
  let (parts, place) := arrange pieces
  if parts.size > maxParts then throwError "this solid has too many pieces of source"
  let find : StateM OriginState (Array Origin) := b.faceSides.toArray.mapM fun (i, out) => do
    let mine := (b.surfs[i]?).elim #[] (onSide all · out)
    let origins ← mine.mapM fun p => originOf es p.notes
    return origins.foldl Origin.join {}
  let (origins, _) := find.run {}
  let (faces, made) := (origins.map fun o =>
    let l := o.makers ++ o.around.filter (!o.makers.contains ·)
    ((l.map (place[·]!)).extract 0 maxPerFace, min maxPerFace o.makers.size)).unzip
  return (parts, faces, made)

/-- Which source text made each face of the solid `decl`: the pieces of text (`Part`), an outer one
before those in it; for each face, in the order of the scene, the places of the pieces that made its
surface, then of those that this value went through, the innermost first; and for each face how
many of these made it, `0` when all that is known is that it was made somewhere inside the first.
`trees` are the information trees of the commands of the file. The result is an `Answer`, its type
written out because the engine compares the type as it stands here. -/
def links (env : Environment) (opts : Options) (trees : Array (Option Elab.InfoTree))
    (decl : Name) : BaseIO (Except String
      (Array (String × Option Name × (Nat × Nat) × (Nat × Nat) × Option Nat) ×
        Array (Array Nat) × Array Nat)) := do
  match ← View.shapeOf env opts decl with
  | .error e => return .error e
  | .ok (env, r) =>
    if r.loft then return .error "the faces of a loft are not followed to the source"
    if r.bodies then
      return .error "the faces of a part of several bodies are told by their names, and are not \
        followed to the source"
    let act : CoreM Answer := (linksOf (trees.filterMap id) r).run'
    let ctx : Core.Context := {
      fileName := "<cad>", fileMap := default, options := opts, maxRecDepth := 10000
      maxHeartbeats := 0 }
    match ← (act.toIO ctx { env }).toBaseIO with
    | .ok (a, _) => return .ok a
    | .error e => return .error (toString e)

end CadView.Cad.Source
