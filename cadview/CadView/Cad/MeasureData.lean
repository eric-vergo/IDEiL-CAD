/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Report
import CadView.Scene.Format

/-!
# Data for one measurement in a separate process

Only the recipe, measurement options and ordered rational angles go to the measuring program.
Neither a declaration nor a path is part of the format. The two ends share one decoder. Each
tag selects a fixed constructor and arity. A list has one presence bit per element and a final
zero. Numbers have a unique representation. A read must consume all the bytes of its frame.

## Main definitions

* `CadView.Cad.Measure.Request`, `CadView.Cad.Measure.Reply`: inputs and results.
* `CadView.Cad.Measure.payload?`, `CadView.Cad.Measure.request?`: the canonical input bytes.
* `CadView.Cad.Measure.requestFrame?`, `CadView.Cad.Measure.replyOf?`: the two pipe messages.

## Tags

CAD, measurement, binary format
-/

namespace CadView.Cad.Measure

open LeanKernel

/-- Maximum number of bytes in one input frame, including the length. -/
def maxRequest : Nat := 4 * 1024 * 1024

/-- Maximum number of bytes in one output frame, including the length. -/
def maxReply : Nat := 1024 * 1024

/-- Maximum number of different closed angles to check in one command. -/
def maxAngles : Nat := 256

/-- The exact kernel revision whose constructors and results this format represents. -/
def kernelRevision : String := "8c6ec6daa749559b08993145fa9ea87685d36b44"

/-- Data shared by equal measurements in the same build. The host supplies a 32-byte identity
of the verified build. The identity is a key and cannot authenticate a program. -/
structure Request where
  /-- Identity from the trusted installation. -/
  build : ByteArray
  /-- Depth of the comparison with the volume bounds, or `noComparison`. -/
  depth : Nat
  /-- True for a term of type `Res Solid`, false for `Solid`. -/
  result : Bool
  /-- The full result. A plain solid is carried as a success. -/
  value : Res Solid
  /-- In order of the distinct eligible expressions, including equal values at different rows. -/
  angles : Array Rat := #[]

/-- Values that identify a single attempt. The cache excludes them. -/
structure Attempt where
  /-- Fresh sequence number for this process. -/
  id : UInt64
  /-- Document generation at launch. -/
  generation : UInt64
  /-- Absolute deadline in milliseconds on the monotonic clock of the host. -/
  deadline : UInt64
  deriving BEq

/-- A complete answer. The program reports no label. -/
structure Reply where
  /-- The outcome, including the full report on success. -/
  outcome : Outcome
  /-- One mark per angle, in input order. -/
  marks : Array Exactness

/-- Measure only the data in the request, with the same checks as the command. -/
def measure (r : Request) : Reply :=
  ⟨measureRes r.depth r.value, r.angles.map degreesExactness⟩

private def maxNodes : Nat := 65536
private def maxDepth : Nat := 256
private def maxIntegerBytes : Nat := 512

private structure Output where
  bytes : ByteArray := {}
  limit : Nat
  nodes : Nat := 0

private structure Input where
  bytes : ByteArray
  atByte : Nat := 0
  nodes : Nat := 0

private abbrev Put := StateT Output Option
private abbrev Get := StateT Input Option

private def emit (n : UInt8) : Put Unit := fun s => do
  guard (s.bytes.size < s.limit)
  return ((), { s with bytes := s.bytes.push n })

private def appendBytes (b : ByteArray) : Put Unit := fun s => do
  guard (s.bytes.size + b.size ≤ s.limit)
  return ((), { s with bytes := s.bytes ++ b })

private def takeByte : Get UInt8 := fun s => do
  let b ← s.bytes[s.atByte]?
  return (b, { s with atByte := s.atByte + 1 })

private def takeBytes (n : Nat) : Get ByteArray := fun s => do
  guard (s.atByte + n ≤ s.bytes.size)
  return (s.bytes.extract s.atByte (s.atByte + n), { s with atByte := s.atByte + n })

private def putNode : Put Unit := fun s => do
  guard (s.nodes < maxNodes)
  return ((), { s with nodes := s.nodes + 1 })

private def getNode : Get Unit := fun s => do
  guard (s.nodes < maxNodes)
  return ((), { s with nodes := s.nodes + 1 })

private def putFixed (width n : Nat) : Put Unit := do
  guard (n < 256 ^ width)
  for i in [:width] do emit (n >>> (8 * i)).toUInt8

private def getFixed (width : Nat) : Get Nat := do
  let mut n := 0
  for i in [:width] do n := n + ((← takeByte).toNat <<< (8 * i))
  return n

private def putNat (n : Nat) : Put Unit := do
  putNode
  let width := (n.log2 / 8) + 1
  guard (width ≤ maxIntegerBytes)
  putFixed 2 width
  putFixed width n

private def getNat : Get Nat := do
  getNode
  let width ← getFixed 2
  guard (0 < width && width ≤ maxIntegerBytes)
  let n ← getFixed width
  guard (width == (n.log2 / 8) + 1)
  return n

private def putBool (b : Bool) : Put Unit := emit (if b then 1 else 0)

private def getBool : Get Bool := do
  match ← takeByte with
  | 0 => return false
  | 1 => return true
  | _ => failure

private def putInt (n : Int) : Put Unit := do
  putBool (n < 0)
  putNat n.natAbs

private def getInt : Get Int := do
  let neg ← getBool
  let n ← getNat
  guard (!neg || n != 0)
  return if neg then -(n : Int) else n

private def putRat (q : Rat) : Put Unit := do
  putInt q.num
  putNat q.den
  guard (q.den != 0 && q.num.natAbs.gcd q.den == 1)

private def getRat : Get Rat := do
  let n ← getInt
  let d ← getNat
  guard (d != 0 && n.natAbs.gcd d == 1)
  return mkRat n d

private def putText (s : String) : Put Unit := do
  guard (s.utf8ByteSize < 65536 && s.all (Scene.textCharOk false))
  putFixed 2 s.utf8ByteSize
  appendBytes s.toUTF8

private def getText : Get String := do
  let some s := String.fromUTF8? (← takeBytes (← getFixed 2)) | failure
  guard (s.all (Scene.textCharOk false))
  return s

private def putOpt {α : Type} (put : α → Put Unit) (x : Option α) : Put Unit := do
  putBool x.isSome
  if let some v := x then put v

private def getOpt {α : Type} (read : Get α) : Get (Option α) := do
  if ← getBool then return some (← read)
  return none

private def putList {α : Type} (put : α → Put Unit) (xs : List α) : Put Unit := do
  for x in xs do
    putNode
    emit 1
    put x
  emit 0

private def getList {α : Type} (read : Get α) : Get (List α) := do
  let mut xs := []
  for _ in [:maxNodes + 1] do
    unless ← getBool do return xs.reverse
    getNode
    xs := (← read) :: xs
  failure

/- Iterative preorder for Boolean recipes and radicals. The stack contains one frame per
incomplete constructor. Each occurrence costs a node even if the proposal shares subtrees. -/
private inductive Step (α : Type) where
  | leaf (x : α)
  | next (finish : α → Step α)

private def putTree {α : Type} (put : Nat → α → Put (List α)) (depth : Nat) (x : α) :
    Put Unit := do
  let mut todo := [(depth, x)]
  for _ in [:maxNodes + 1] do
    let (d, y) :: rest := todo | return
    guard (d < maxDepth)
    putNode
    let children ← put d y
    todo := children.map (fun z => (d + 1, z)) ++ rest
  failure

private def getTree {α : Type} (read : Nat → Get (Step α)) (depth : Nat) : Get α := do
  let mut stack : List (α → Step α) := []
  let mut d := depth
  let mut step := none
  for _ in [:3 * maxNodes + 1] do
    match step with
    | none =>
      guard (d < maxDepth)
      getNode
      step := some (← read d)
    | some (.next f) =>
      stack := f :: stack
      d := d + 1
      step := none
    | some (.leaf x) =>
      let f :: fs := stack | return x
      stack := fs
      d := d - 1
      step := some (f x)
  failure

private def putSurd (d : Nat) : Surd → Put Unit :=
  putTree (fun _ s => do
    match s with
    | .flat ⟨ts⟩ =>
      emit 0
      putList (fun (n, q) => do putNat n; putRat q) ts
      return []
    | .ext a b r => emit 1; return [a, b, r]) d

private def getSurd (d : Nat) : Get Surd :=
  getTree (fun _ => do
    match ← takeByte with
    | 0 =>
      let terms ← getList (do return (← getNat, ← getRat))
      return .leaf (.flat ⟨terms⟩)
    | 1 => return .next fun a => .next fun b => .next fun r => .leaf (.ext a b r)
    | _ => failure) d

private def putPoint (d : Nat) (p : P3) : Put Unit := do
  let ⟨x, y, z⟩ := p
  putSurd d x
  putSurd d y
  putSurd d z

private def getPoint (d : Nat) : Get P3 := do
  return ⟨← getSurd d, ← getSurd d, ← getSurd d⟩

private def putPair (d : Nat) (p : Surd × Surd) : Put Unit := do
  putSurd d p.1
  putSurd d p.2

private def getPair (d : Nat) : Get (Surd × Surd) := do
  return (← getSurd d, ← getSurd d)

private def putConic (d : Nat) (c : Conic) : Put Unit := do
  let ⟨a, b, e, x, y, z⟩ := c
  for t in [a, b, e, x, y, z] do putSurd d t

private def getConic (d : Nat) : Get Conic := do
  return ⟨← getSurd d, ← getSurd d, ← getSurd d, ← getSurd d, ← getSurd d, ← getSurd d⟩

private def putSurf (d : Nat) (surf : Surf) : Put Unit := do
  putNode
  match surf with
  | .plane a b =>
    emit 0
    putPoint d a
    putSurd d b
  | .sphere a b =>
    emit 1
    putPoint d a
    putSurd d b
  | .cyl a b c =>
    emit 2
    putPoint d a
    putPoint d b
    putSurd d c
  | .cone a b c =>
    emit 3
    putPoint d a
    putPoint d b
    putSurd d c
  | .torus a b c x =>
    emit 4
    putPoint d a
    putPoint d b
    putSurd d c
    putSurd d x
  | .quad a b c x e =>
    emit 5
    putPoint d a
    putPoint d b
    putSurd d c
    putSurd d x
    putSurd d e
  | .tube a b c =>
    emit 6
    putPoint d a
    putPoint d b
    putPoint d c
  | .trough a b c =>
    emit 7
    putPoint d a
    putPoint d b
    putPoint d c
  | .wall a b c x =>
    emit 8
    putPoint d a
    putPoint d b
    putPoint d c
    putSurd d x
  | .horn a b c x =>
    emit 9
    putPoint d a
    putPoint d b
    putPoint d c
    putPoint d x
  | .egg a b c x =>
    emit 10
    putPoint d a
    putPoint d b
    putPoint d c
    putPoint d x
  | .husk a b c x e f =>
    emit 11
    putPoint d a
    putPoint d b
    putPoint d c
    putPoint d x
    putBool e
    putSurd d f
  | .plate a b c x =>
    emit 12
    putPoint d a
    putPoint d b
    putPoint d c
    putSurd d x
  | .eave a b c x =>
    emit 13
    putPoint d a
    putPoint d b
    putPoint d c
    putPoint d x
  | .bead a b c x e =>
    emit 14
    putPoint d a
    putPoint d b
    putPoint d c
    putPoint d x
    putBool e
  | .spun a b c =>
    emit 15
    putPoint d a
    putPoint d b
    putConic d c
  | .lathe a b c x e f =>
    emit 16
    putPoint d a
    putPoint d b
    putPair d c
    putPair d x
    putPair d e
    putSurd d f
  | .saddle a b c x =>
    emit 17
    putPoint d a
    putPoint d b
    putPoint d c
    putPoint d x

private def getSurf (d : Nat) : Get Surf := do
  getNode
  match ← takeByte with
  | 0 =>
    return .plane (← getPoint d) (← getSurd d)
  | 1 =>
    return .sphere (← getPoint d) (← getSurd d)
  | 2 =>
    return .cyl (← getPoint d) (← getPoint d) (← getSurd d)
  | 3 =>
    return .cone (← getPoint d) (← getPoint d) (← getSurd d)
  | 4 =>
    return .torus (← getPoint d) (← getPoint d) (← getSurd d) (← getSurd d)
  | 5 =>
    return .quad (← getPoint d) (← getPoint d) (← getSurd d) (← getSurd d)
      (← getSurd d)
  | 6 =>
    return .tube (← getPoint d) (← getPoint d) (← getPoint d)
  | 7 =>
    return .trough (← getPoint d) (← getPoint d) (← getPoint d)
  | 8 =>
    return .wall (← getPoint d) (← getPoint d) (← getPoint d) (← getSurd d)
  | 9 =>
    return .horn (← getPoint d) (← getPoint d) (← getPoint d) (← getPoint d)
  | 10 =>
    return .egg (← getPoint d) (← getPoint d) (← getPoint d) (← getPoint d)
  | 11 =>
    return .husk (← getPoint d) (← getPoint d) (← getPoint d) (← getPoint d)
      (← getBool) (← getSurd d)
  | 12 =>
    return .plate (← getPoint d) (← getPoint d) (← getPoint d) (← getSurd d)
  | 13 =>
    return .eave (← getPoint d) (← getPoint d) (← getPoint d) (← getPoint d)
  | 14 =>
    return .bead (← getPoint d) (← getPoint d) (← getPoint d) (← getPoint d)
      (← getBool)
  | 15 =>
    return .spun (← getPoint d) (← getPoint d) (← getConic d)
  | 16 =>
    return .lathe (← getPoint d) (← getPoint d) (← getPair d) (← getPair d)
      (← getPair d) (← getSurd d)
  | 17 =>
    return .saddle (← getPoint d) (← getPoint d) (← getPoint d) (← getPoint d)
  | _ => failure

private def putWeight (d : Nat) : Weight → Put Unit
  | .one => emit 0
  | .cos => emit 1
  | .square => emit 2
  | .over k => do emit 3; putSurd d k

private def getWeight (d : Nat) : Get Weight := do
  match ← takeByte with
  | 0 => return .one
  | 1 => return .cos
  | 2 => return .square
  | 3 => return .over (← getSurd d)
  | _ => failure

private def putSwing (d : Nat) (s : Swing) : Put Unit := do
  let ⟨w, p, q, r, lo, hi⟩ := s
  putWeight d w
  for t in [p, q, r, lo, hi] do putSurd d t

private def getSwing (d : Nat) : Get Swing := do
  return ⟨← getWeight d, ← getSurd d, ← getSurd d, ← getSurd d, ← getSurd d, ← getSurd d⟩

private def putVal (d : Nat) (v : Val) : Put Unit := do
  let ⟨ts⟩ := v
  for t in ts do
    putNode
    emit 1
    let (⟨pow, arcs, swings⟩, c) := t
    putNat pow
    putList (putSurd d) arcs
    putList (putSwing d) swings
    putSurd d c
  emit 0

private def getVal (d : Nat) : Get Val := do
  let ts ← getList do
    let m : Mono := ⟨← getNat, ← getList (getSurd d), ← getList (getSwing d)⟩
    return (m, ← getSurd d)
  return ⟨ts⟩

private def putKind : Refusal.Kind → Put Unit
  | .invalid => emit 0
  | .unsupported => emit 1
  | .tooClose => emit 2
  | .undecided => emit 3
  | .noRoot => emit 4
  | .digits => emit 5
  | .unclosed => emit 6
  | .unclassified => emit 7
  | .contradicted => emit 8

private def getKind : Get Refusal.Kind := do
  match ← takeByte with
  | 0 => return .invalid
  | 1 => return .unsupported
  | 2 => return .tooClose
  | 3 => return .undecided
  | 4 => return .noRoot
  | 5 => return .digits
  | 6 => return .unclosed
  | 7 => return .unclassified
  | 8 => return .contradicted
  | _ => failure

private def putOperand (d : Nat) : Refusal.Operand → Put Unit
  | .surf s => do emit 0; putSurf d s
  | .number n => do emit 1; putSurd d n
  | .point p => do emit 2; putPoint d p
  | .measure v => do emit 3; putVal d v

private def getOperand (d : Nat) : Get Refusal.Operand := do
  match ← takeByte with
  | 0 => return .surf (← getSurf d)
  | 1 => return .number (← getSurd d)
  | 2 => return .point (← getPoint d)
  | 3 => return .measure (← getVal d)
  | _ => failure

private def putRefusal (d : Nat) (r : Refusal) : Put Unit := do
  let ⟨k, why, ops, operation, feature⟩ := r
  putKind k
  putText why
  putList (putOperand d) ops
  putOpt putText operation
  putOpt putText feature

private def getRefusal (d : Nat) : Get Refusal := do
  return ⟨← getKind, ← getText, ← getList (getOperand d), ← getOpt getText,
    ← getOpt getText⟩

private def putBox (b : Box) : Put Unit := do
  let ⟨(x, y, z), (u, v, w)⟩ := b
  for t in [x, y, z, u, v, w] do putRat t

private def getBox : Get Box := do
  return ⟨(← getRat, ← getRat, ← getRat), (← getRat, ← getRat, ← getRat)⟩

private def putMark : Exactness → Put Unit
  | .exact => emit 0
  | .rounded => emit 1
  | .approximate => emit 2

private def getMark : Get Exactness := do
  match ← takeByte with
  | 0 => return .exact
  | 1 => return .rounded
  | 2 => return .approximate
  | _ => failure

private def putSolid : Solid → Put Unit :=
  putTree (fun d s => do
    match s with
    | .prim sides box =>
      emit 0
      putList (fun (a, flip) => do putSurf (d + 1) a; putBool flip) sides
      putOpt putBox box
      return []
    | .union a b => emit 1; return [a, b]
    | .inter a b => emit 2; return [a, b]
    | .diff a b => emit 3; return [a, b]
    | .refused why => emit 4; putRefusal (d + 1) why; return []
    | .note ⟨mark, tags, sides, named, remarks⟩ child =>
      emit 5
      putMark mark
      putList putText tags
      putList (fun (a, names) => do putSurf (d + 1) a; putList putText names) sides
      putBool named
      putList putText remarks
      return [child]) 0

private def getSolid : Get Solid :=
  getTree (fun d => do
    match ← takeByte with
    | 0 =>
      let sides ← getList (do return (← getSurf (d + 1), ← getBool))
      return .leaf (.prim sides (← getOpt getBox))
    | 1 => return .next fun a => .next fun b => .leaf (.union a b)
    | 2 => return .next fun a => .next fun b => .leaf (.inter a b)
    | 3 => return .next fun a => .next fun b => .leaf (.diff a b)
    | 4 => return .leaf (.refused (← getRefusal (d + 1)))
    | 5 =>
      let note : Note := ⟨← getMark, ← getList getText,
        ← getList (do return (← getSurf (d + 1), ← getList getText)), ← getBool,
        ← getList getText⟩
      return .next fun child => .leaf (.note note child)
    | _ => failure) 0

private def putSign : Inexact → Put Unit
  | .traced a b => do emit 0; putSurf 0 a; putSurf 0 b
  | .tips ss => do emit 1; putList (putSurf 0) ss
  | .tracer a b => do emit 2; putSurf 0 a; putSurf 0 b
  | .vertex ss => do emit 3; putList (putSurf 0) ss
  | .tube a b => do emit 4; putSurf 0 a; putSurf 0 b
  | .saddle a b => do emit 5; putSurf 0 a; putSurf 0 b

private def getSign : Get Inexact := do
  match ← takeByte with
  | 0 => return .traced (← getSurf 0) (← getSurf 0)
  | 1 => return .tips (← getList (getSurf 0))
  | 2 => return .tracer (← getSurf 0) (← getSurf 0)
  | 3 => return .vertex (← getList (getSurf 0))
  | 4 => return .tube (← getSurf 0) (← getSurf 0)
  | 5 => return .saddle (← getSurf 0) (← getSurf 0)
  | _ => failure

private def putBounds (b : Rat × Rat) : Put Unit := do
  putRat b.1
  putRat b.2

private def getBounds : Get (Rat × Rat) := do
  let lo ← getRat
  let hi ← getRat
  guard (lo ≤ hi)
  return (lo, hi)

private def putCheck : BoundsCheck → Put Unit
  | .within lo hi => do emit 0; putBounds (lo, hi)
  | .undecided lo hi => do emit 1; putBounds (lo, hi)
  | .noBounds => emit 2
  | .notCompared => emit 3

private def getCheck : Get BoundsCheck := do
  match ← takeByte with
  | 0 => return Function.uncurry BoundsCheck.within (← getBounds)
  | 1 => return Function.uncurry BoundsCheck.undecided (← getBounds)
  | 2 => return .noBounds
  | 3 => return .notCompared
  | _ => failure

private def putEnclosed (e : Enclosed) : Put Unit := do
  let ⟨v, ⟨lo, hi⟩, dec, form⟩ := e
  putVal 0 v
  putBounds (lo, hi)
  putOpt putText dec
  putText form

private def decimalOk (s : String) : Bool := Id.run do
  let t := if s.startsWith "-" then (s.drop 1).toString else s
  let [whole, frac] := t.splitOn "." | return false
  return !whole.isEmpty && (whole == "0" || !whole.startsWith "0") &&
    whole.all Char.isDigit && frac.length == places && frac.all Char.isDigit

-- The rational number that is the value, where the value is written as one.
private def plainValue? (v : Val) : Option Rat :=
  match v.terms with
  | [] => some 0
  | [(⟨0, [], []⟩, .flat ⟨[(1, q)]⟩)] => some q
  | _ => none

private def getEnclosed : Get Enclosed := do
  let v ← getVal 0
  let (lo, hi) ← getBounds
  let iv : Iv := ⟨lo, hi⟩
  let dec ← getOpt getText
  if let some s := dec then guard (decimalOk s)
  if let some s := iv.decimal? places then guard (dec == some s)
  let form ← getText
  guard (!form.isEmpty && form.all (fun c : Char =>
    c.isDigit || " +-·√π^hacosθ²∫[]():./d".contains c))
  if let some q := plainValue? v then guard (lo ≤ q && q ≤ hi)
  -- Write the closed form again and compare. The choice between an arc cosine and its hyperbolic
  -- form can require a kernel computation, which the parent must never do while it reads the pipe.
  if v.terms.all (·.1.arcs.isEmpty) then guard (form == closedForm v)
  return ⟨v, iv, dec, form⟩

private def putContradiction : Contradiction → Put Unit
  | .negative q v bounds => do
    emit (match q with | .volume => 0 | .area => 1)
    putEnclosed v
    putOpt putBounds bounds
  | .outside v lo hi => do
    emit 2
    putEnclosed v
    putBounds (lo, hi)

private def getContradiction : Get Contradiction := do
  match ← takeByte with
  | t@0 | t@1 =>
    let v ← getEnclosed
    guard (v.iv.lo < 0)
    return .negative (if t == 0 then .volume else .area) v (← getOpt getBounds)
  | 2 =>
    let v ← getEnclosed
    let (lo, hi) ← getBounds
    guard (v.iv.lo < lo || hi < v.iv.hi)
    return .outside v lo hi
  | _ => failure

-- The kernel's BEq for radicals is numerical. Compare constructor bytes, and never ask the
-- kernel to simplify a candidate to decide whether it agrees with its enclosure.
private def sameValues (v w : Val) (a b : Option Val) : Put Unit := fun s => do
  let write := fun x y => (do putVal 0 x; putOpt (putVal 0) y : Put Unit)
  let (_, l) ← (write v a).run { limit := maxReply }
  let (_, r) ← (write w b).run { limit := maxReply }
  guard (l.bytes == r.bytes)
  return ((), s)

private def putFaces : List (String × Int) → Put Unit :=
  putList fun (k, n) => do putText k; putInt n

private def putMeasured (m : Measured) (w : KernelWord) (check : BoundsCheck) : Put Unit := do
  let ⟨⟨vol, area, faces, edges, vertices, mark⟩, v, a⟩ := m
  let ⟨boundary, signs, exact⟩ := w
  putEnclosed v
  putOpt putEnclosed a
  putFaces faces
  putNat edges
  putNat vertices
  putMark mark
  putMark boundary
  guard (signs.size ≤ maxNodes)
  putList putSign signs.toList
  putBool exact
  putCheck check
  sameValues vol v.val area (a.map (·.val))

-- Names that the pinned kernel writes for faces, in the order of the surface tags.
private def faceKinds : List String :=
  ["plane", "sphere", "cylinder", "cone", "torus", "quadric", "elliptic cylinder",
    "parabolic cylinder", "cubic cylinder", "oblique cone", "ellipsoid",
    "parallel of an ellipse", "parallel of an elliptic plate", "slope round an ellipse",
    "round along an ellipse", "turned conic", "turned cubic", "saddle"]

private def getFaces : Get (List (String × Int)) := do
  let faces ← getList (do return (← getText, ← getInt))
  guard (faces.length ≤ faceKinds.length && (faces.map Prod.fst).eraseDups.length == faces.length)
  for (k, n) in faces do
    guard (n != 0 && faceKinds.contains k)
  return faces

private def getMeasured : Get Outcome := do
  let v ← getEnclosed
  let a ← getOpt getEnclosed
  let faces ← getFaces
  let edges ← getNat
  let vertices ← getNat
  let mark ← getMark
  let boundary ← getMark
  let signs := (← getList getSign).toArray
  let exact ← getBool
  guard (boundary == mark && exact == (boundary == .exact && !signs.any Inexact.certain))
  let check ← getCheck
  guard (0 ≤ v.iv.hi && a.all (fun x => 0 ≤ x.iv.hi))
  match check with
  | .noBounds | .notCompared => pure ()
  | .within lo hi | .undecided lo hi => guard (v.iv.lo ≤ hi && lo ≤ v.iv.hi)
  let r : Report := ⟨v.val, a.map (·.val), faces, edges, vertices, mark⟩
  return .measured ⟨r, v, a⟩ ⟨boundary, signs, exact⟩ check

private def putOutcome : Outcome → Put Unit
  | .refused why => do emit 0; putRefusal 0 why
  | .failed why => do emit 1; putRefusal 0 why
  | .contradicted c => do emit 2; putContradiction c
  | .measured m w check => do emit 3; putMeasured m w check
  | .counted c why => do
    emit 4
    putOpt putFaces c.faces
    putNat c.edges
    putNat c.vertices
    putRefusal 0 why

private def getOutcome : Get Outcome := do
  match ← takeByte with
  | 0 => return .refused (← getRefusal 0)
  | 1 => return .failed (← getRefusal 0)
  | 2 => return .contradicted (← getContradiction)
  | 3 => getMeasured
  | 4 =>
    let counts : Counts := ⟨← getOpt getFaces, ← getNat, ← getNat⟩
    return .counted counts (← getRefusal 0)
  | _ => failure

private def encode (limit : Nat) (write : Put Unit) : Option ByteArray := do
  let (_, s) ← write.run { limit }
  return s.bytes

private def decode {α : Type} (limit : Nat) (b : ByteArray) (read : Get α) : Option α := do
  guard (b.size ≤ limit)
  let (v, s) ← read.run { bytes := b }
  guard (s.atByte == b.size)
  return v

/-- Comparable bytes for every field of a report. Reject a report that cannot be read back. -/
def comparable? (o : Outcome) : Option ByteArray := do
  let b ← encode maxReply (putOutcome o)
  let _ ← decode maxReply b getOutcome
  return b

/-- Read only complete ordinary outcomes from the import cache. -/
def cachedOutcome? (b : ByteArray) : Option Outcome := decode maxReply b getOutcome

private def header := "CADM".toUTF8.push 5 ++ kernelRevision.toUTF8

private def depthOk (n : Nat) : Bool := n ≤ maxBoundsDepth || n == noComparison

private def putHeader (r : Request) : Put Unit := do
  guard (r.build.size == 32 && depthOk r.depth && r.angles.size ≤ maxAngles)
  appendBytes header
  appendBytes r.build
  emit r.depth.toUInt8
  putBool r.result
  putFixed 2 r.angles.size

private def getHeader : Get (ByteArray × Nat × Bool × Nat) := do
  guard ((← takeBytes header.size) == header)
  let build ← takeBytes 32
  let depth := (← takeByte).toNat
  let result ← getBool
  let count ← getFixed 2
  guard (depthOk depth && count ≤ maxAngles)
  return (build, depth, result, count)

private def putRecipe (result : Bool) (value : Res Solid) : Put Unit := do
  match value with
  | .ok s => emit 0; putSolid s
  | .error why => guard result; emit 1; putRefusal 0 why

private def getRecipe (result : Bool) : Get (Res Solid) := do
  match ← takeByte with
  | 0 => return .ok (← getSolid)
  | 1 => guard result; return .error (← getRefusal 0)
  | _ => failure

private def putRequest (r : Request) : Put Unit := do
  putHeader r
  for i in [:r.angles.size] do
    putFixed 2 i
    putRat r.angles[i]!
  putRecipe r.result r.value

private def getRequest : Get Request := do
  let (build, depth, result, count) ← getHeader
  let mut angles := #[]
  for i in [:count] do
    guard ((← getFixed 2) == i)
    angles := angles.push (← getRat)
  return ⟨build, depth, result, ← getRecipe result, angles⟩

/-- Size of the fixed attempt information that precedes each payload or reply. -/
def attemptSize : Nat := 3 * 8

private def envelopeBytes : Nat := 4 + attemptSize

/-- The cache key. One byte sequence describes one ordered set of inputs in a specific build. -/
def payload? (r : Request) : Option ByteArray :=
  encode (maxRequest - envelopeBytes) (putRequest r)

/-- The bytes of a recipe alone, `none` when it is too large. They are the proposal for a request
(`proposed?`). -/
def recipe? (result : Bool) (v : Res Solid) : Option ByteArray :=
  encode maxRequest (putRecipe result v)

/-- The ordinary outcome and a capped proposal. A refusal needs no proposal. -/
structure Candidate where
  /-- The ordinary computation that the command already requested. -/
  outcome : Outcome
  /-- Recipe bytes only, absent when a part was refused, when the report contradicts its bounds or
  when the recipe is too large. After a failure of the boundary they serve its bounds. -/
  recipe : Option ByteArray

/-- Whether leancad can look for bounds on the volume of `v`: no part of it is refused, and its
numbers are of leancad's form. -/
def canBound (v : Res Solid) : Bool := match v with
  | .ok s => s.no.isNone && (badNumber? s).isNone
  | .error _ => false

/-- The bytes of the recipe of `v` when leancad can look for bounds on its volume. -/
def boundable? (result : Bool) (v : Res Solid) : Option ByteArray := do
  guard (canBound v)
  recipe? result v

/-- The request bytes for the body `x` of a part, `none` when its recipe is too large, and for a
body that is no exact solid (`LeanKernel.Body.shown`). -/
def bodyRecipe? (x : Body) : Option ByteArray :=
  if x.shown.isSome then none else recipe? true (.ok x.solid)

/-- What leancad gives for the body `x`, with the boundary that is kept with it. -/
def captureBody (depth : Nat) (x : Body) : Outcome := measureWith depth x.solid x.boundary

/-- Callback for the ordinary evaluation. Compute both results from one value. -/
def capture (depth : Nat) (result : Bool) (v : Res Solid) : Candidate :=
  let outcome := measureRes depth v
  match outcome with
  | .measured .. => ⟨outcome, recipe? result v⟩
  | .failed .. | .counted .. =>
    ⟨outcome, if (v.toOption.bind badNumber?).isSome then none else recipe? result v⟩
  | .refused .. | .contradicted .. => ⟨outcome, none⟩

/-- The candidate `c` of the solid `s`, its volume compared with leancad's bounds at the depth
`depth` (`compareWithBounds`). A candidate without a report stays as it is. -/
def Candidate.compared (c : Candidate) (s : Solid) (depth : Nat) : Candidate :=
  match c.outcome with
  | .measured m w _ =>
    match compareWithBounds s m depth with
    | .ok check => { c with outcome := .measured m w check }
    | .error why => ⟨.contradicted why, none⟩
  | _ => c

/-- The solid with the bytes `recipe` (`recipe?`), `none` for the refusal of an operation. -/
def solidOf? (result : Bool) (recipe : ByteArray) : Option Solid := do
  (← decode maxRequest recipe (getRecipe result)).toOption

/-- The request for the recipe with the bytes `recipe` (`recipe?`). -/
def proposedFor? (build : ByteArray) (depth : Nat) (result : Bool) (recipe : ByteArray)
    (angles : Array Rat := #[]) : Option ByteArray := do
  let v ← decode maxRequest recipe (getRecipe result)
  payload? ⟨build, depth, result, v, angles⟩

/-- Add the current options and ordered angles to a bounded proposal before the kernel check. -/
def proposed? (build : ByteArray) (depth : Nat) (result : Bool) (c : Candidate)
    (angles : Array Rat) : Option ByteArray := do
  proposedFor? build depth result (← c.recipe) angles

/-- Read the complete bytes that will go to the measuring program. -/
def request? (bytes : ByteArray) : Option Request :=
  decode (maxRequest - envelopeBytes) bytes getRequest

private def frame? (limit : Nat) (a : Attempt) (bytes : ByteArray) : Option ByteArray :=
  encode limit do
    guard (bytes.size + envelopeBytes ≤ limit)
    putFixed 4 (bytes.size + envelopeBytes - 4)
    putFixed 8 a.id.toNat
    putFixed 8 a.generation.toNat
    putFixed 8 a.deadline.toNat
    appendBytes bytes

/-- Read a deadline as soon as the attempt information arrives, before the input body. -/
def readAttempt? (b : ByteArray) : Option Attempt :=
  decode attemptSize b do
    let id := (← getFixed 8).toUInt64
    let generation := (← getFixed 8).toUInt64
    let deadline := (← getFixed 8).toUInt64
    return ⟨id, generation, deadline⟩

private def unframe? (limit : Nat) (b : ByteArray) : Option (Attempt × ByteArray) :=
  decode limit b do
    let n ← getFixed 4
    guard (n + 4 == b.size && envelopeBytes ≤ b.size)
    let some a := readAttempt? (← takeBytes attemptSize) | failure
    return (a, ← takeBytes (b.size - envelopeBytes))

/-- Read the length before allocating the input body. -/
def bodySize? (bytes : ByteArray) : Option Nat := do
  let n ← decode 4 bytes (getFixed 4)
  guard (envelopeBytes ≤ n + 4 && n + 4 ≤ maxRequest)
  return n

/-- Add only the length and attempt to the exact bytes of the checked payload. -/
def requestFrame? (a : Attempt) (bytes : ByteArray) : Option ByteArray :=
  frame? maxRequest a bytes

/-- Read one request, including the deadline and identity of the attempt. -/
def readFrame? (bytes : ByteArray) : Option (Attempt × Request) := do
  let (a, b) ← unframe? maxRequest bytes
  return (a, ← request? b)

/-- Write the complete response with explicitly numbered angle rows. -/
def replyFrame? (a : Attempt) (r : Request) (reply : Reply) : Option ByteArray := do
  let b ← encode (maxReply - envelopeBytes) do
    putHeader r
    guard (reply.marks.size == r.angles.size)
    for i in [:reply.marks.size] do
      putFixed 2 i
      putRat r.angles[i]!
      putMark reply.marks[i]!
    putOutcome reply.outcome
  frame? maxReply a b

/-- Check the response for this attempt and these inputs. The host must also require a
dedicated pipe, EOF, successful exit and a live grant for this request. -/
def replyOf? (a : Attempt) (r : Request) (bytes : ByteArray) : Option Reply := do
  let (attempt, b) ← unframe? maxReply bytes
  guard (attempt == a)
  decode maxReply b do
    let (build, depth, result, count) ← getHeader
    guard (build == r.build && depth == r.depth && result == r.result && count == r.angles.size)
    let mut marks := #[]
    for i in [:count] do
      guard ((← getFixed 2) == i && (← getRat) == r.angles[i]!)
      marks := marks.push (← getMark)
    return ⟨← getOutcome, marks⟩

/-! ### Bounds on the volume

A request for bounds is the request for a report with four bytes before it. The deadline of its
attempt is the limit of the work: the program gives the bounds that it has found by then. -/

/-- Tight bounds on a volume, or the reason why there are none. -/
abbrev BoundsAnswer := Except String VolumeBounds

/-- What the bounds may cost: as close together as `LeanKernel.Tight.Ask` wants them, with no limit
of cells, since the caller stops by the clock, and with its limit of memory. -/
def boundsAsk : Tight.Ask := { cells := 100000000 }

/-- Bounds on the volume of the recipe `v`, by the work done until `stop` says so. A number that
leancad's exact arithmetic does not cover gives none. -/
def boundsUntil {m : Type → Type} [Monad m] (v : Res Solid) (stop : m Bool) : m BoundsAnswer := do
  let .ok s := v | return .error "leancad refused the solid"
  if let some why := badNumber? s then return .error why.why
  match ← s.volumeWithinUntil stop boundsAsk with
  | .ok a => return .ok { a with about := .recipe, mark := s.exactness }
  | .error why => return .error why.why

private def boundsMark : ByteArray := "CADB".toUTF8

/-- The frame that asks for bounds on the volume of the recipe in the payload `bytes`. -/
def boundsFrame? (a : Attempt) (bytes : ByteArray) : Option ByteArray :=
  frame? maxRequest a (boundsMark ++ bytes)

/-- The request in the body of a frame that asks for bounds, `none` for any other body. -/
def boundsRequest? (body : ByteArray) : Option Request := do
  guard (body.extract 0 boundsMark.size == boundsMark)
  request? (body.extract boundsMark.size body.size)

-- Bounds that are too long for the format go outward to it, so that they hold still.
private def putAnswer (a : Tight.Answer) : Put Unit := fun s =>
  let put (lo hi : Rat) : Put Unit := do
    putBounds (lo, hi)
    putBool a.reached
    putNat a.cells
  ((put a.lo a.hi).run s).orElse fun _ =>
    let (lo, hi) := outward 512 a.lo a.hi
    (put lo hi).run s

private def getAnswer : Get Tight.Answer := do
  let (lo, hi) ← getBounds
  return ⟨lo, hi, ← getBool, ← getNat⟩

/-- Write the answer to the request `r` for bounds. -/
def boundsReplyFrame? (a : Attempt) (r : Request) (answer : BoundsAnswer) : Option ByteArray := do
  let b ← encode (maxReply - envelopeBytes) do
    appendBytes boundsMark
    putHeader r
    match answer with
    | .ok x => emit 1; putAnswer x.toAnswer
    | .error why => emit 0; putText why
  frame? maxReply a b

/-- Check the answer to the request `r` for bounds of this attempt (as `replyOf?`). -/
def boundsReplyOf? (a : Attempt) (r : Request) (bytes : ByteArray) : Option BoundsAnswer := do
  let (attempt, b) ← unframe? maxReply bytes
  guard (attempt == a)
  decode maxReply b do
    guard ((← takeBytes boundsMark.size) == boundsMark)
    let (build, depth, result, count) ← getHeader
    guard (build == r.build && depth == r.depth && result == r.result && count == r.angles.size)
    match ← takeByte with
    | 1 =>
      let .ok s := r.value | failure
      return .ok { (← getAnswer) with about := .recipe, mark := s.exactness }
    | 0 => return .error (← getText)
    | _ => failure

/-! ### Lofts

leancad gives bounds on the volume of a loft, and no exact value. So the only question about a loft
is that for its bounds, with the arguments of its call of `LeanKernel.Loft.through` as the
recipe. -/

/-- The arguments of a call of `LeanKernel.Loft.through`. -/
structure LoftRecipe where
  /-- The outlines, from the lowest up. -/
  outlines : List Loft.Outline
  /-- The kind of its skin. -/
  skin : Loft.Skin
  /-- Which points of the outlines belong together. -/
  matching : Loft.Matching
  /-- How the skin leaves the lowest outline. -/
  below : Loft.End
  /-- How the skin leaves the highest outline. -/
  above : Loft.End

/-- The loft of a recipe, or why leancad refuses it. -/
def LoftRecipe.loft (r : LoftRecipe) : Res Loft :=
  Loft.through r.outlines r.skin r.matching r.below r.above

/-- What the bounds on the volume of the loft of a recipe rest on. -/
def LoftRecipe.standing (r : LoftRecipe) : Loft.Standing :=
  Loft.standing r.outlines r.matching r.below r.above

/-- The words before the reason why leancad refuses a loft. -/
def loftRefused : String := "leancad refused this loft: "

/-- The bounds on the volume of a loft, or the reason why there is no loft. -/
def loftBounds (v : Res Loft) : BoundsAnswer := match v with
  | .ok t => .ok { t.bounds with about := .loft }
  | .error why => .error (loftRefused ++ why.why)

/-- The words with which leancad refuses the recipe of a loft or another such shape with solids:
with the name of the feature that it was refused in, if it is of one. -/
def builtRefused (why : Refusal) : String := match why.feature with
  | some f => s!"leancad refused the feature {f}: {why.why}"
  | none => s!"leancad refused this shape: {why.why}"

/-- The words with which the answer about a recipe in floating point begins (`approximateText`). It
has no bounds, so it takes the place of a reason why there are none. Every reason that holds words
of the file begins with those of a refusal (`builtRefused`), so none can be taken for it. -/
def approximateWords : String := "volume about "

/-- As `approximateWords`, where the recipe in floating point has no volume that may be shown. -/
def noVolumeWords : String := "approximate, no volume: "

/-- What `#cad` says of the volume of `v`, a recipe with a thread, a pipe or a smooth outline: the
approximate volume with that word, or why it is not told. It has no other label. -/
def approximateText (v : Loft.Built) : String :=
  let what := match v.approximations with
    | (t, _) :: _ => t.told
    | [] => "a shape in floating point"
  match v.approximateVolume with
  | .error why => s!"{noVolumeWords}this holds {what}, which is computed in floating point, and \
      {why.why}"
  | .ok a =>
    let digits := if a.value ≥ 100 then 1 else if a.value ≥ 1 then 3 else 6
    let said (x : Float) : String := Iv.decimalOf (floatRat x) digits
    s!"{approximateWords}{said a.value}, approximate\nApproximate: this holds {what}, which is \
      computed in floating point. The volume is shown because a second computation agrees within \
      {Iv.decimalOf (a.within * 100) 1} %: {a.how} {said a.check}. That is no bound on the volume, \
      and no exact value is known."

/-- The bounds on the volume of a loft with solids, or the reason why there are none. For a recipe
with a thread, a pipe or a smooth outline that is its approximate volume (`approximateText`). -/
def builtBounds (v : Loft.Built) : BoundsAnswer :=
  if let some why := v.no then .error (builtRefused why) else
  if !v.approximations.isEmpty then .error (approximateText v) else
  match v.volumeWithin with
  | .ok a => .ok { a with about := .loft, mark := v.mark }
  | .error why => .error why.why

/-- What `#cad` says in the line of a body with the recipe `v`: the first line of
`approximateText`. -/
def approximateLine (v : Loft.Built) : String := ((approximateText v).splitOn "\n").headD ""

private def loftMark : ByteArray := "CADL".toUTF8

private def putLeg : Solid.Leg → Put Unit
  | .to p => do emit 0; putPair 0 p
  | .arc c ccw p => do emit 1; putPair 0 c; putBool ccw; putPair 0 p
  | .bend c w p => do emit 2; putPair 0 c; putSurd 0 w; putPair 0 p

private def getLeg : Get Solid.Leg := do
  match ← takeByte with
  | 0 => return .to (← getPair 0)
  | 1 => return .arc (← getPair 0) (← getBool) (← getPair 0)
  | 2 => return .bend (← getPair 0) (← getSurd 0) (← getPair 0)
  | _ => failure

private def putMatching : Loft.Matching → Put Unit
  | .leastTwist => emit 0
  | .byDirection => emit 1
  | .inOrder => emit 2
  | .starting l => do emit 3; putList putNat l
  | .byHand l => do emit 4; putList (putList putRat) l

private def getMatching : Get Loft.Matching := do
  match ← takeByte with
  | 0 => return .leastTwist
  | 1 => return .byDirection
  | 2 => return .inOrder
  | 3 => return .starting (← getList getNat)
  | 4 => return .byHand (← getList (getList getRat))
  | _ => failure

private def putEnd : Loft.End → Put Unit
  | .free => emit 0
  | .square h => do emit 1; putRat h
  | .leaning a h => do emit 2; putRat a; putRat h

private def getEnd : Get Loft.End := do
  match ← takeByte with
  | 0 => return .free
  | 1 => return .square (← getRat)
  | 2 => return .leaning (← getRat) (← getRat)
  | _ => failure

private def putTilt : Option Loft.Tilt → Put Unit
  | none => emit 0
  | some t => do emit 1; putRat t.degrees; putPair 0 t.axis; putPair 0 t.about

private def getTilt : Get (Option Loft.Tilt) := do
  match ← takeByte with
  | 0 => return none
  | 1 => return some ⟨← getRat, ← getPair 0, ← getPair 0⟩
  | _ => failure

private def putLoft (r : LoftRecipe) : Put Unit := do
  putList (fun (s : Loft.Outline) => do
    putPair 0 s.start; putList putLeg s.legs; putRat s.height; putTilt s.tilt; putMark s.mark)
    r.outlines
  putBool (r.skin == .straight)
  putMatching r.matching
  putEnd r.below
  putEnd r.above

private def getLoft : Get LoftRecipe := do
  let outlines ← getList do
    return ⟨← getPair 0, ← getList getLeg, ← getRat, ← getTilt, ← getMark⟩
  return ⟨outlines, if ← getBool then .straight else .smooth, ← getMatching, ← getEnd, ← getEnd⟩

/-- A loft and the identity of the verified build that is asked about it. -/
structure LoftRequest where
  /-- Identity from the trusted installation. -/
  build : ByteArray
  /-- The loft. -/
  recipe : LoftRecipe

/-- The bytes of a request about a loft: its key in the memo, and what Lean's kernel checks. -/
def loftPayload? (r : LoftRequest) : Option ByteArray := do
  guard (r.build.size == 32)
  encode (maxRequest - envelopeBytes) do
    appendBytes loftMark
    appendBytes r.build
    putLoft r.recipe

/-- The request in the bytes of `loftPayload?`, `none` for any other bytes. -/
def loftRequest? (bytes : ByteArray) : Option LoftRequest :=
  decode (maxRequest - envelopeBytes) bytes do
    guard ((← takeBytes loftMark.size) == loftMark)
    return ⟨← takeBytes 32, ← getLoft⟩

/-- The frame that asks about the loft in the payload `bytes`. -/
def loftFrame? (a : Attempt) (bytes : ByteArray) : Option ByteArray :=
  frame? maxRequest a bytes

/-- Write the answer to the request `r` about a loft. -/
def loftReplyFrame? (a : Attempt) (r : LoftRequest) (answer : BoundsAnswer) :
    Option ByteArray := do
  let b ← encode (maxReply - envelopeBytes) do
    appendBytes loftMark
    appendBytes r.build
    match answer with
    | .ok x => emit 1; putAnswer x.toAnswer
    | .error why => emit 0; putText why
  frame? maxReply a b

/-- Check the answer to the request `r` about a loft of this attempt (as `replyOf?`). This is the
only place that gives bounds the word of a theorem on lofts (`About.stated`), from the recipe of
`r`. -/
def loftReplyOf? (a : Attempt) (r : LoftRequest) (bytes : ByteArray) : Option BoundsAnswer := do
  let (attempt, b) ← unframe? maxReply bytes
  guard (attempt == a)
  decode maxReply b do
    guard ((← takeBytes loftMark.size) == loftMark)
    guard ((← takeBytes 32) == r.build)
    match ← takeByte with
    | 1 => return .ok { (← getAnswer) with about := .stated r.recipe.standing }
    | 0 => return .error (← getText)
    | _ => failure

end CadView.Cad.Measure
