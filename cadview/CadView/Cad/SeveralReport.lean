/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Report

/-!
# What `#cad` says of a part of several bodies

A part of type `LeanKernel.Bodies` is reported in one message: a first line that adds up its bodies,
and a line for each of them with its name, its volume and the label of that volume. This file has
the words. The label of a body is decided where that of a single solid is, by the same functions
(`valueText`, `boundsWords`, `Enclosed.beside`), so no body has a stronger one than it would have
alone. The label of the sum is the weakest among those of the bodies: `total` calls it exact only
when every body is, and its bounds confirmed only when all of theirs are. A part with a body that
has no number has no sum.

## Main definitions

* `CadView.Cad.BodyRow`: what is known of one body.
* `CadView.Cad.total`: the bodies added up.
* `CadView.Cad.nameText`: the name of a body in a message, on one line.
* `CadView.Cad.bodiesText`: the message.

## Tags

CAD, body, volume, label
-/

namespace CadView.Cad

open LeanKernel

/-- What the command knows of one body. -/
structure BodyRow where
  /-- Its name. -/
  name : String
  /-- leancad's volume with its label, where it may be shown (`Enclosed.beside`). -/
  value? : Option (Scene.Label × Enclosed) := none
  /-- The bounds on its volume. -/
  bounds : Bounds := .off
  /-- Why it has no volume, in words, or that it is still being measured. -/
  why : String := ""
  /-- True while it is being measured. -/
  waiting : Bool := false
  /-- True for a body in floating point. It has no value that may be added to others; `why` holds
  its approximate volume, with that word. -/
  inFloats : Bool := false
  deriving Inhabited

/-- True if the body has a number to show. -/
def BodyRow.hasNumber (r : BodyRow) : Bool := r.value?.isSome || r.bounds matches .found ..

/-- The volume of a body in one line, with the label of each number. As in the message for a single
solid (`volumeText`), confirmed bounds stand alone where the value is only approximate, and bounds
that nothing confirms never take the place of a value. With `brief`, bounds that nothing confirms
are without the words on numbers that can be rounded, which the first line and the meanings have. -/
def BodyRow.volume (r : BodyRow) (brief : Bool := false) : String :=
  let boundsWords (a : VolumeBounds) (confirmed : Bool) :=
    boundsWords (if brief && !confirmed then { a with unsure := false } else a) confirmed
  match r.value?, r.bounds with
  | some (l, v), .found a confirmed =>
    let within := s!"{boundsNumbers a}, {boundsWords a confirmed}"
    if confirmed && l == .approximate then within else s!"{valueText l v} ({within})"
  | some (l, v), .running => s!"{valueText l v} (bounds on it are being computed)"
  | some (l, v), _ => valueText l v
  | none, .found a confirmed =>
    s!"{boundsNumbers a}, {boundsWords a confirmed}{if r.why.isEmpty then "" else s!" ({r.why})"}"
  | none, _ => if r.why.isEmpty then "no volume" else r.why

/-- The bounds of all of `rows` added up: confirmed only when all are, for a recipe marked as the
worst of them is, and `none` when a body has none. -/
def totalBounds (rows : Array BodyRow) : Option (VolumeBounds × Bool) := do
  let first :: rest := rows.toList | none
  let of (r : BodyRow) : Option (VolumeBounds × Bool) := match r.bounds with
    | .found a c => some (a, c)
    | _ => none
  rest.foldlM (init := ← of first) fun (a, c) r => do
    let (b, d) ← of r
    guard (a.about == b.about)
    return ({ lo := a.lo + b.lo, hi := a.hi + b.hi, reached := a.reached && b.reached,
              cells := a.cells + b.cells, about := a.about, mark := a.mark.min b.mark,
              unsure := a.unsure || b.unsure, checking := a.checking || b.checking }, c && d)

/-- The longest closed form of a sum that a message shows. -/
def longestForm : Nat := 120

/-- The volumes of all of `rows` added up, `none` when a body has none. The sum is exact only when
every one of them is and its closed form is short enough to be shown; else it is approximate, and
only its enclosure is added up. -/
def totalValue (rows : Array BodyRow) : Option (Scene.Label × Enclosed) := do
  let vs ← rows.mapM (·.value?)
  guard !vs.isEmpty
  let iv : Iv := ⟨vs.foldl (· + ·.2.iv.lo) 0, vs.foldl (· + ·.2.iv.hi) 0⟩
  if vs.all (·.1 == .exact) then
    let v := Enclosed.of (vs.foldl (· + ·.2.val) 0)
    if v.form.length ≤ longestForm then return (.exact, v)
  return (.approximate, { val := 0, iv, decimal := iv.decimal? places, form := "" })

/-- The bodies added up, as a row without a name. It has a number only when every body has. -/
def total (rows : Array BodyRow) : BodyRow :=
  let running := rows.any (·.bounds matches .running)
  { name := ""
    value? := totalValue rows
    bounds := match totalBounds rows with
      | some (a, c) => .found a c
      | none => if running then .running else .off
    waiting := rows.any (·.waiting) }

/-- The first line of the message: how many bodies there are, and their volumes added up. -/
def totalText (rows : Array BodyRow) : String :=
  let n := count rows.size "body" "bodies"
  let t := total rows
  if t.hasNumber then s!"{n}, volume {t.volume}" else
  let waiting := (rows.filter fun r => r.waiting && !r.hasNumber).size
  let without := (rows.filter fun r => !r.waiting && !r.hasNumber && !r.inFloats).size
  let floats := (rows.filter (·.inFloats)).size
  let told := (if waiting == 0 then [] else [s!"{waiting} still being measured"]) ++
    (if without == 0 then [] else [s!"{without} without a volume"]) ++
    (if floats == 0 then [] else [s!"{floats} in floating point, so the volumes are not added up"])
  if told.isEmpty then s!"{n}, no volume for all of them together"
  else s!"{n}, {", ".intercalate told}"

/-- What the labels in the message mean, each said once. -/
def bodiesMeaning (rows : Array BodyRow) : String := Id.run do
  let mut out := ""
  if rows.any fun r => r.value?.any (·.1 == .exact) then
    out := out ++ s!"\nExact, not proved: closed forms from leancad's exact arithmetic, each with \
      a decimal rounded to {places} places. No proof checks them."
  if rows.any fun r => r.value?.any (·.1 == .approximate) then
    out := out ++ "\nApproximate: the warnings say why."
  if rows.any (·.bounds matches .found _ true) then
    out := out ++ "\nGuaranteed: Lean has checked a proof that the volume of the recipe of that \
      body, as it is written down, lies in the printed interval. The first line adds up the \
      intervals of the bodies."
  let mut marks : Array String := #[]
  for r in rows do
    if let .found a _ := r.bounds then
      let m := markMeaning a
      unless m.isEmpty || marks.contains m do marks := marks.push m
  if rows.any (·.inFloats) then
    out := out ++ "\nThe volume of a body in floating point is approximate: it is shown when two \
      computations of it agree within one percent. That is no bound on it."
  return marks.foldl (· ++ ·) out

/-- True for a character that has no picture of its own: a line break, another control character, a
separator of lines or paragraphs, or a mark that turns the direction of the text. -/
private def unseen (c : Char) : Bool :=
  c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat < 0xa0) ||
    [0x61c, 0x200e, 0x200f].contains c.toNat ||
    (0x2028 ≤ c.toNat && c.toNat ≤ 0x202e) || (0x2066 ≤ c.toNat && c.toNat ≤ 0x2069)

/-- The name of a body in a message, always on one line. A name is any text that a file gives. One
that could be taken for words of the message (with a colon, a comma, a quote or a character that is
not seen), or that is empty, stands in quotes, and what is not seen in it is written as a number. -/
def nameText (name : String) : String :=
  let special (c : Char) := unseen c || c == ':' || c == ',' || c == '"' || c == '\\'
  if !name.isEmpty && !name.any special then name else
  let put (c : Char) : String :=
    if unseen c then s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
    else if c == '"' || c == '\\' then s!"\\{c}" else c.toString
  s!"\"{name.foldl (fun t c => t ++ put c) ""}\""

/-- The message for a part with the bodies `rows`: the bodies added up, then a line for each in
order, then what the labels mean. -/
def bodiesText (rows : Array BodyRow) (compilation := false) : String :=
  let lines := rows.map fun r => s!"\n  {nameText r.name}: {r.volume (brief := true)}"
  s!"{totalText rows}{atBuildText compilation}{lines.foldl (· ++ ·) ""}{bodiesMeaning rows}\
    {replayText compilation}"

/-- How many names a sentence about several bodies lists. -/
def namesShown : Nat := 6

/-- The names of bodies for a sentence: the first of them, and how many more there are. `all` is the
number of bodies of the part. -/
def bodiesWords (names : Array String) (all : Nat) : String :=
  if names.size == all && all > 1 then s!"all {all} bodies" else
  let shown := ", ".intercalate ((names.extract 0 namesShown).map nameText).toList
  if names.size ≤ namesShown then shown else s!"{shown} and {names.size - namesShown} more"

/-- Sentences with the bodies that each is about, said once each, in the order in which they first
come. -/
def gathered (told : Array (String × String)) : Array (String × Array String) := Id.run do
  let mut out : Array (String × Array String) := #[]
  for (sentence, name) in told do
    match out.findIdx? (·.1 == sentence) with
    | some i =>
      out := out.modify i fun (s, ns) => (s, if ns.contains name then ns else ns.push name)
    | none => out := out.push (sentence, #[name])
  return out

end CadView.Cad
