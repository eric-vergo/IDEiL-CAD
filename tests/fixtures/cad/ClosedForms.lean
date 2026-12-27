/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), Codex (OpenAI)
-/
import CadView

/-!
# Closed forms read back

`lean --run ClosedForms.lean [--ordinary] FILE…` reads closed forms as one reads a formula, by the signs, the
dots, the brackets and the usual order of the operations. It knows nothing of the code that wrote
them. What a text stands for is compared with the value that it was written for:

* for each value of a family made here, the text of `CadView.Cad.closedForm` with leancad's
  enclosure of the value. The family has every kind of coefficient, with every sign, before every
  kind of factor (powers of `π`, arc cosines, logarithms and integrals), alone and as the first, the
  last and a middle term;
* for the volume and the area of round parts whose numbers are all rational, the same;
* for each coefficient of the family, leancad's own text, since leancad's sentences hold such
  numbers;
* for each value that a message of `#cad` calls exact in the files, its text with the decimal beside
  it, and, where the decimal says so, that the value is not zero.

Four texts that are wrong for their value must be told from it.
-/

open CadView.Cad LeanKernel Solid

/-! ### Reading a formula -/

/-- The bits that the values of the family and of the texts are computed to. -/
def readBits : Nat := 48

/-- What is left to read, what was found, and the functions computed so far. -/
structure Reading where
  /-- The characters left. -/
  rest : List Char
  /-- Whether a sum had a term 0 beside another one, or a term -0. -/
  zero : Bool := false
  /-- The arc cosines, logarithms and integrals computed so far, by their text. -/
  known : Std.HashMap String Iv := {}

/-- A step of reading a formula, which fails with a reason. -/
abbrev Reader := StateT Reading (Except String)

/-- Read `s` if it comes next. -/
def next (s : String) : Reader Bool := do
  let r ← get
  unless s.toList.isPrefixOf r.rest do return false
  set { r with rest := r.rest.drop s.length }
  return true

/-- Read `s`, which must come next. -/
def must (s : String) : Reader Unit := do
  unless ← next s do throw s!"{s} is missing before {String.ofList ((← get).rest.take 30)}"

/-- Read a natural number. -/
def natural : Reader Nat := do
  let r ← get
  let (ds, rest) := r.rest.span Char.isDigit
  if ds.isEmpty then throw s!"no number before {String.ofList (rest.take 30)}"
  set { r with rest }
  return ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- The value `f` of a function whose text began at `start` and ends here, computed once for each
text. -/
def once (start : List Char) (f : Unit → Iv) : Reader Iv := do
  let r ← get
  let text := String.ofList (start.take (start.length - r.rest.length))
  if let some x := r.known[text]? then return x
  let x := f ()
  set { r with known := r.known.insert text x }
  return x

/-- The product of two enclosures. -/
def times (x y : Iv) : Iv := x.mul y readBits

/-- The square root of an enclosure. -/
def rootOf (x : Iv) : Reader Iv :=
  match x.sqrt? readBits with
  | some y => return y
  | none => throw "the root of a negative number"

/-- The rational number in the middle of an enclosure. -/
def middle (x : Iv) : Surd := Surd.ofRat ((x.lo + x.hi) / 2)

mutual

/-- Read a sum: terms with signs between them. -/
partial def sum : Reader Iv := do
  let (first, zero) ← term
  let mut x := first
  let mut zeros := zero
  let mut more := false
  repeat
    if ← next " + " then
      let (y, zero) ← term
      x := x + y; zeros := zeros || zero; more := true
    else if ← next " - " then
      let (y, zero) ← term
      x := x - y; zeros := zeros || zero; more := true
    else break
  if zeros && more then modify ({ · with zero := true })
  return x

/-- Read a term of a sum, which can have a minus sign, and say whether it is the number 0. -/
partial def term : Reader (Iv × Bool) := do
  let minus ← next "-"
  let before := (← get).rest
  let x ← product
  let read := before.take (before.length - (← get).rest.length)
  let zero := read == ['0']
  if zero && minus then modify ({ · with zero := true })
  return (if minus then -x else x, zero)

/-- Read a product: factors with dots between them. -/
partial def product : Reader Iv := do
  let mut x ← factor
  repeat
    unless ← next "·" do break
    x := times x (← factor)
  return x

/-- Read a factor. -/
partial def factor : Reader Iv := do
  let start := (← get).rest
  if ← next "∫[cos θ: " then integral start
  else if ← next "acosh(" then
    let x ← sum
    must ")"
    unless 1 < x.lo do throw "acosh of a number that is not above 1"
    once start fun _ => x.acosh readBits
  else if ← next "acos(" then
    let x ← sum
    must ")"
    unless 0 < x.lo && x.hi < 1 do throw "acos of a number that is not between 0 and 1"
    once start fun _ => x.acos readBits
  else if ← next "√(" then
    let x ← sum
    must ")"
    rootOf x
  else if ← next "√" then rootOf (Iv.ofRat (← natural))
  else if ← next "(" then
    let x ← sum
    must ")"
    return x
  else if ← next "π^" then
    return (List.range (← natural)).foldl (fun x _ => times x (Iv.piTo readBits)) (Iv.ofRat 1)
  else if ← next "π" then return Iv.piTo readBits
  else
    let n ← natural
    if ← next "/" then return Iv.ofRat (n / (← natural)) else return Iv.ofRat n

/-- Read the rest of an integral that began at `start`, after its first words. Its numbers are
replaced by rational ones beside them, and the enclosure is made wider for that. -/
partial def integral (start : List Char) : Reader Iv := do
  let lo ← sum
  must ".."
  let hi ← sum
  must "] "
  let weight ← if ← next "cos θ·" then pure Weight.cos
    else if ← next "cos²θ·" then pure Weight.square
    else if ← next "1/(cos θ + " then
      let k ← sum
      must ")·"
      pure (Weight.over (middle k))
    else pure Weight.one
  must "√(("
  let p ← sum
  must ")cos²θ + ("
  let q ← sum
  must ")cos θ + "
  let r ← sum
  must ")dθ"
  once start fun _ =>
    Swing.enclose ⟨weight, middle p, middle q, middle r, middle lo, middle hi⟩ readBits +
      ⟨-1 / 2 ^ 40, 1 / 2 ^ 40⟩

end

/-- What the closed form `s` stands for, and what the reader found. `known` holds the functions
computed before. -/
def readForm (s : String) (known : Std.HashMap String Iv := {}) :
    Except String (Iv × Reading) := do
  let (x, r) ← sum.run { rest := s.toList, known }
  unless r.rest.isEmpty do throw s!"left over: {String.ofList (r.rest.take 30)}"
  return (x, r)

/-- Whether two enclosures are narrow and can hold the same number. -/
def agree (x y : Iv) : Bool :=
  let narrow := fun (z : Iv) => z.hi - z.lo < 1 / 2 ^ 24
  narrow x && narrow y && (x - y).hasZero

/-! ### The family of values -/

/-- The number `q √n`. -/
def oneRoot (n : Nat) (q : Rat) : Surd := .flat ⟨[(n, q)]⟩

/-- The sum of `q √n` over the pairs `(n, q)`. -/
def roots (l : List (Nat × Rat)) : Surd := .flat ⟨l⟩

/-- Coefficients without a nested root, of one term and of more, with every sign. -/
def plain : List Surd :=
  ([1, -1, 1 / 2, -1 / 2, 7 / 3, -5] : List Rat).flatMap (fun q => [1, 2, 15].map (oneRoot · q)) ++
    [roots [(1, 1), (2, 1)], roots [(1, -1), (2, 1)], roots [(1, 1), (2, -1)],
      roots [(1, -1), (2, -1)], roots [(2, 1 / 2), (5, -1 / 3)],
      roots [(1, 3), (2, -1 / 2), (5, 1)]]

/-- Positive numbers to take the root of: `2 + √2`, `2 - √2`, `-1 + √2` and `√29`. -/
def radicands : List Surd :=
  [roots [(1, 2), (2, 1)], roots [(1, 2), (2, -1)], roots [(1, -1), (2, 1)], oneRoot 29 1]

/-- Numbers `a + b√r` where `a` and `b` have no nested root, also with `a = 0`. -/
def nested : List Surd := Id.run do
  let mut out := #[]
  for r in radicands do
    for b in [oneRoot 1 1, oneRoot 1 (-1), oneRoot 1 (1 / 2), oneRoot 1 (-1 / 2), oneRoot 2 1,
        oneRoot 2 (-1 / 4), roots [(1, 1), (2, 1)], roots [(1, -1), (2, 1)]] do
      for a in [roots [], oneRoot 1 27, oneRoot 1 (-1 / 2), oneRoot 2 (-1),
          roots [(1, -1), (2, 1)]] do
        out := out.push (.ext a b r)
  return out.toList

/-- Numbers with a root inside `b`, `a` or `r`. -/
def deeper : List Surd := Id.run do
  let inner := roots [(1, 2), (2, -1)]
  let outer := roots [(1, 2), (2, 1)]
  let some (b, c, d) := do
    let l := nested.toArray
    return (← l[0]?, ← l[5]?, ← l[7]?) | return []
  let mut out := #[]
  for x in [Surd.ext (roots []) (oneRoot 2 (1 / 4)) inner, .ext (roots []) (oneRoot 2 (-1 / 4)) inner,
      .ext (oneRoot 1 (-1)) (oneRoot 1 (1 / 2)) inner, .ext (oneRoot 1 1) (oneRoot 1 (-1 / 2)) inner,
      b, c, d] do
    for a in [roots [], oneRoot 1 (-1), x] do
      out := out.push (.ext a x outer)
    out := out.push (.ext x (oneRoot 1 (-1)) outer)
    out := out.push (.ext (roots []) (oneRoot 1 (-1 / 3)) (.ext (oneRoot 1 4) (oneRoot 1 (-1)) outer))
  return out.toList

/-- An integral whose numbers are rational, with the factor `w`. -/
def swing (w : Weight) : Swing :=
  ⟨w, 0, oneRoot 1 (-1), oneRoot 1 (-1 / 4), oneRoot 1 (-1), oneRoot 1 (-1 / 4)⟩

/-- What a coefficient multiplies: powers of `π`, arc cosines, logarithms (inverse hyperbolic
cosines), integrals with each factor, one integral whose numbers are roots, and products. -/
def factors : List Mono :=
  let low := roots [(1, 1 / 4), (5, 1 / 4)]
  let high : Surd := .ext (roots []) (oneRoot 1 1) (roots [(1, 2), (2, 1)])
  let near : Surd := .ext (roots []) (oneRoot 1 1) (roots [(1, 2), (2, -1)])
  let bent : Swing :=
    ⟨.one, oneRoot 2 1, near, roots [(1, 3), (2, -1)], oneRoot 2 (-1 / 2), oneRoot 2 (1 / 2)⟩
  [⟨0, [], []⟩, ⟨1, [], []⟩, ⟨2, [], []⟩, ⟨0, [oneRoot 1 (1 / 3)], []⟩, ⟨0, [low], []⟩,
    ⟨0, [oneRoot 1 3], []⟩, ⟨0, [high], []⟩, ⟨1, [oneRoot 1 (1 / 3)], []⟩, ⟨0, [low, high], []⟩,
    ⟨0, [], [swing .one]⟩, ⟨0, [], [swing .cos]⟩, ⟨0, [], [swing .square]⟩,
    ⟨0, [], [swing (.over (oneRoot 1 (5 / 4)))]⟩, ⟨0, [], [bent]⟩, ⟨1, [low], [bent]⟩]

/-- What a coefficient multiplies, with leancad's enclosure of it. -/
abbrev Known := Mono × Iv

/-- `m` with leancad's enclosure. -/
def Known.of (m : Mono) : Known := (m, Val.encloseTo readBits ⟨[(m, 1)]⟩)

/-- The closed form of `v` must stand for the number in `iv` and have no term 0. The functions that
were read are kept in `known`. -/
def checkValue (known : IO.Ref (Std.HashMap String Iv)) (v : Val) (iv : Iv) : IO Unit := do
  let form := closedForm v
  match readForm form (← known.get) with
  | .error e => throw (IO.userError s!"{form}: {e}")
  | .ok (x, r) =>
    known.set r.known
    if r.zero then throw (IO.userError s!"{form}: a term 0")
    unless agree x iv do
      throw (IO.userError s!"{form} stands for {x.decimal? 6}, and the value is {iv.decimal? 6}")

/-- Check the family, and return the number of its values: each coefficient `c` times each factor
`m` alone, as the first term, as the last one and between two others. -/
def checkFamily (known : IO.Ref (Std.HashMap String Iv)) : IO Nat := do
  let all := plain ++ nested ++ deeper
  let unit := Known.of ⟨0, [], []⟩
  let far := Known.of ⟨3, [], []⟩
  let mut n := 0
  for (m, k) in (factors.map Known.of).zipIdx do
    let near := if k == 0 then Known.of ⟨4, [], []⟩ else unit
    for (c, i) in all.zipIdx do
      let other := all.getD ((7 * i + 3) % all.length) 1
      for terms in [[(m, c)], [(m, c), (far, other)], [(near, 27), (m, c)],
          [(near, other), (m, c), (far, oneRoot 1 (-1 / 7))]] do
        let iv := terms.foldl (fun x (f, c) => x + times (Iv.ofSurd c readBits) f.2) (Iv.ofRat 0)
        checkValue known ⟨terms.map fun (f, c) => (f.1, c)⟩ iv
        n := n + 1
  checkValue known 0 (Iv.ofRat 0)
  for c in all do
    match readForm (toString c) with
    | .error e => throw (IO.userError s!"leancad's {c}: {e}")
    | .ok (x, _) =>
      unless agree x (Iv.ofSurd c readBits) do
        throw (IO.userError s!"leancad's {c} stands for {x.decimal? 6}")
  return n + 1

/-- Round parts whose numbers are all rational. Their values have logarithms, arc cosines and
integrals, with nested roots before some of them. -/
def roundParts : List Solid :=
  [frustum (vec 0 0 0) (vec 0 0 2) 2 1 ∩ halfSpace (vec 1 0 0) (1 / 2),
    frustum (vec 0 0 0) (vec 0 0 2) 1 0 ∩ halfSpace (vec 1 1 0) (1 / 2),
    frustum (vec 0 0 0) (vec 0 0 3) 2 (1 / 2) \
      cylinder (vec (1 / 2) (1 / 4) (-1)) (vec (1 / 2) (1 / 4) 4) (1 / 8),
    cylinder (vec 1 (1 / 2) (-1)) (vec 1 (1 / 2) 1) (1 / 2) ∩
      frustum (vec 0 0 (-2)) (vec 0 0 2) 2 (1 / 2)]

/-- Check the volume and the area of each round part, and return the number of the values. -/
def checkParts (known : IO.Ref (Std.HashMap String Iv)) : IO Nat := do
  let mut n := 0
  for s in roundParts do
    let r ← IO.ofExcept (s.report.mapError (·.why))
    for v in r.volume :: r.area.toList do
      checkValue known v (v.encloseTo readBits)
      n := n + 1
  return n

/-- Texts that are wrong for their value: a sign taken out of a nested coefficient, whose text then
starts with 0, and brackets left out. Each value is made as leancad makes it. -/
def checkWrong : IO Unit := do
  let around := roots [(1, 2), (2, 1)]
  let below : Surd := .ext (roots []) (oneRoot 1 (-1 / 2)) around
  let sum := roots [(1, 1), (2, -1)]
  for (s, v) in [("27 - 0 + (1/2)·√(2 + √2)·π", (⟨[(⟨0, [], []⟩, 27), (⟨1, [], []⟩, below)]⟩ : Val)),
      ("-0 + (1/2)·√(2 + √2)", ⟨[(⟨0, [], []⟩, below)]⟩), ("1 - √2·π", ⟨[(⟨1, [], []⟩, sum)]⟩),
      ("(1/2)·√2 + √2·π", ⟨[(⟨1, [], []⟩, -below)]⟩)] do
    let .ok (x, _) := readForm s | throw (IO.userError s!"{s} is not read")
    if agree x (v.encloseTo readBits) then
      throw (IO.userError s!"{s} is not told from {closedForm v}")
  for s in ["27 - 0 + √2", "-0 + √2", "0 + √2", "π + (0 + √2)·√3", "√2 - 0"] do
    unless (readForm s).toOption.any (·.2.zero) do
      throw (IO.userError s!"the 0 in {s} is not seen")
  for s in ["", "1·", "(1 + √2", "1 +√2", "√", "2 π", "acos(2)", "acosh(1/2)", "√(1 - √2)"] do
    if let .ok _ := readForm s then throw (IO.userError s!"{s} is read as a formula")

/-! ### The messages -/

/-- The number that a decimal of `#cad` stands for. -/
def readDecimal? (s : String) : Option Rat := do
  let minus := s.startsWith "-"
  let [whole, digits] := (if minus then (s.drop 1).toString else s).splitOn "." | none
  let q : Rat := (← (whole ++ digits).toNat?) / 10 ^ digits.length
  return if minus then -q else q

/-- Read a volume, an area or a named body. Preserve which sign was printed. -/
def exactValue? (line : String) : Option (String × String × Bool) := do
  let [left, right] := line.splitOn ", exact, not proved" | none
  let left := ((left.splitOn " info: ").getLast?).getD left
  let form ← (left.dropPrefix? "volume ").orElse fun _ =>
    (left.dropPrefix? "area ").orElse fun _ => do
      guard (left.startsWith "  ")
      let [_, form] := left.splitOn ": " | none
      return form.toSlice
  if let some after := right.dropPrefix? " (≈ " then
    let decimal :: _ :: _ := after.toString.splitOn ")" | none
    return (form.toString, decimal, false)
  let [form, decimal] := form.toString.splitOn " = " | none
  return (form, decimal, true)

/-- Expected decimal pairs per golden file, including bodies. The ordinary selection of Weaker
leaves out the cases with replacement code. Each engine's copy must pass independently. -/
def expectedCount? (ordinary : Bool) (file : String) : Option Nat := do
  let name ← (System.FilePath.mk file).fileName
  let fixture := ((name.dropPrefix "cad-").toString.splitOn "-").headD ""
  let key := (fixture.splitOn ".").headD ""
  [("Labels", 16), ("Bodies", 3), ("Memo", 4), ("Patterns", 4), ("VolumeBounds", 36),
   ("ErasedProofs", 1), ("KernelRecheck", 3), ("ProofsAndTypes", 2),
   ("Weaker", if ordinary then 17 else 22)].lookup key

/-- Check the closed forms in the messages of the file, and return their number and the texts. -/
def checkMessages (ordinary : Bool) (known : IO.Ref (Std.HashMap String Iv)) (file : String)
    (seen : Std.HashSet (String × String × Bool)) : IO (Nat × Std.HashSet (String × String × Bool)) := do
  let mut n := 0
  let mut seen := seen
  for message in (← IO.FS.readFile file).splitOn "\n" do
    for line in message.splitOn "⏎" do
      let some (form, decimal, equal) := exactValue? line | continue
      n := n + 1
      if seen.contains (form, decimal, equal) then continue
      seen := seen.insert (form, decimal, equal)
      -- a decimal of zeros can say that the value is not zero; the closed form then has to show it
      let bare := (decimal.dropSuffix? ", not zero").map (·.toString)
      let some q := readDecimal? (bare.getD decimal)
        | throw (IO.userError s!"{file}: {decimal} is no decimal")
      match readForm form (← known.get) with
      | .error e => throw (IO.userError s!"{file}: {form}: {e}")
      | .ok (x, r) =>
        known.set r.known
        if equal && (x.lo != q || x.hi != q) then
          throw (IO.userError s!"{file}: equality with {decimal} is not established for {form}")
        if r.zero then throw (IO.userError s!"{file}: {form}: a term 0")
        if bare.isSome && !(0 < x.lo || x.hi < 0) then
          throw (IO.userError s!"{file}: {form} is said not to be zero, and it is read as \
            {x.decimal? 45}")
        let unit : Rat := 1 / 10 ^ CadView.Cad.places
        unless x.hi - x.lo < unit && x.lo - unit ≤ q && q ≤ x.hi + unit do
          throw (IO.userError s!"{file}: {form} stands for {x.decimal? 9}, not {decimal}")
  if let some expected := expectedCount? ordinary file then
    unless n == expected do
      throw (IO.userError s!"{file}: expected {expected} decimal pairs, read {n}")
  return (n, seen)

/-- Check the wrong texts, the family, the round parts and the messages in the files. -/
def main (files : List String) : IO UInt32 := do
  let ordinary := files.head? == some "--ordinary"
  let files := if ordinary then files.drop 1 else files
  checkWrong
  let known ← IO.mkRef {}
  let made := (← checkFamily known) + (← checkParts known)
  let mut read := 0
  let mut seen := {}
  for file in files do
    let (n, next) ← checkMessages ordinary known file seen
    read := read + n
    seen := next
  if read == 0 then throw (IO.userError "no closed form in the messages")
  IO.println s!"CAD closed forms passed: {made} values made here, {read} in messages ({seen.size} \
    different)"
  return 0
