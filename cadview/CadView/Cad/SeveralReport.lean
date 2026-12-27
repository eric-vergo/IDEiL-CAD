/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Report

/-!
# What `#cad` says of a part of several bodies

A part of type `LeanKernel.Bodies` is reported in one message: a first line that adds up its bodies,
and a line for each of them with its name, its volume and the label of that volume. This file has
the words. The label of a body is decided where that of a single solid is, by the same functions
(`valueText`, `boundsWords`, `Enclosed.beside`), so no body has a stronger one than it would have
alone. The label of the sum is the weakest among those of the bodies: `total` calls it exact only
when every body is, and its bounds confirmed only when all of theirs are. Its bounds are never
called guaranteed (`BodyRow.added`): Lean checks the interval of each body, and that the bodies are
apart is leancad's word. A part with a body that has no number has no sum.

The bodies are added up only where all of them are shown to be apart (`Meets`): of two that overlap,
some volume would count twice. This is told of the finished recipes, so it does not matter which
features made the bodies. The numbers of the single bodies stay.

## Main definitions

* `CadView.Cad.BodyRow`: what is known of one body.
* `CadView.Cad.Meets`: what is known of whether bodies overlap.
* `CadView.Cad.total`: the bodies added up (`totalWith` with `totalValue`).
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
  /-- True for the volumes of several bodies added up (`total`). That holds only where the bodies
  are apart, which no proof shows, so its bounds are never called guaranteed. -/
  added : Bool := false
  deriving Inhabited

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

/-- What is known of whether bodies of a part overlap. -/
inductive Meets where
  /-- All of them are shown to be apart. The bodies whose distance tells it are marked so, `exact`
  where it is told by the recipes alone. -/
  | apart (mark : Exactness := .exact)
  /-- These pairs are not shown to be apart. -/
  | told (pairs : Array Overlap)
  /-- It is being looked at. -/
  | running
  /-- It was not told in time. -/
  | late
  deriving BEq, Repr, Inhabited

/-- What the pairs `l` of a part say. -/
def Meets.of (l : List Overlap) (mark : Exactness) : Meets :=
  if l.isEmpty then .apart mark else .told l.toArray

/-- True if the body has a number to show. -/
def BodyRow.hasNumber (r : BodyRow) : Bool := r.value?.isSome || r.bounds matches .found ..

/-- True if the bounds `a` tell something beside a value: they are not wider than a tenth of the
volume in their middle. -/
def telling (a : VolumeBounds) : Bool :=
  (a.hi - a.lo) * 20 ≤ a.lo + a.hi

/-- The row without bounds that say nothing beside its value (`telling`). A row without a value
keeps them. -/
def BodyRow.told (r : BodyRow) : BodyRow :=
  match r.value?, r.bounds with
  | some _, .found a _ => if telling a then r else { r with bounds := .off }
  | _, _ => r

/-- What supplies the label of the interval. A sum lacks a proof of disjointness even if
every individual interval has a proof. -/
def BodyRow.forDisplay (r : BodyRow) (a : VolumeBounds) : VolumeBounds :=
  if r.added then { a with about := .loft } else a

/-- Even when confirmed, the interval of a sum gets only the computed label. -/
theorem boundsLabel_added {r : BodyRow} (h : r.added = true) (a : VolumeBounds) :
    boundsLabel (r.forDisplay a).about = "computed bounds, not proved" := by
  rw [BodyRow.forDisplay, ite_eq_left h]
  rfl

/-- The volume of a body in one line, with the label of each number. As in the message for a single
solid (`volumeText`), confirmed bounds stand alone where the value is only approximate, and bounds
that nothing confirms never take the place of a value. Bounds that are added up are computed bounds
and not proved, also where those of each body are confirmed (`BodyRow.added`). With `brief`, bounds
that nothing confirms are without the words on numbers that can be rounded, which the first line and
the meanings have. -/
def BodyRow.volume (r : BodyRow) (brief : Bool := false) : String :=
  let boundsWords (a : VolumeBounds) (confirmed : Bool) :=
    let a := if brief && !confirmed then { a with unsure := false } else a
    boundsWords (r.forDisplay a) confirmed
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

/-- The bodies added up, as a row without a name, where `value` adds up their volumes. It has a
number only when all of the bodies are shown to be apart, and it is no more exact than what shows
that. -/
def totalWith (value : Array BodyRow → Option (Scene.Label × Enclosed)) (rows : Array BodyRow)
    (meets : Meets) : BodyRow :=
  let waiting := rows.any (·.waiting)
  match meets with
  | .apart mark =>
    let running := rows.any (·.bounds matches .running)
    { name := ""
      value? := (value rows).map fun (l, v) => (if mark == .exact then l else .approximate, v)
      bounds := match totalBounds rows with
        | some (a, c) => .found { a with mark := a.mark.min mark } c
        | none => if running then .running else .off
      waiting, added := rows.size > 1 }
  | _ => { name := "", waiting }

/-- The bodies added up (`totalWith`), with the sum of their volumes (`totalValue`), so it has a
number only when every body has. -/
def total (rows : Array BodyRow) (meets : Meets) : BodyRow := totalWith totalValue rows meets

/-- A total with bounds on several bodies always carries the flag for a sum. -/
theorem total_added {rows : Array BodyRow} {meets : Meets} {a : VolumeBounds} {c : Bool}
    (h : 1 < rows.size) (hb : (total rows meets).bounds = .found a c) :
    (total rows meets).added = true := by
  cases meets <;> simp [total, totalWith, h] at hb ⊢

/-- The pairs `l` of bodies as they stand in a sentence: `a and b`, or how many they are. -/
private def pairsText (l : Array Overlap) : String :=
  match l with
  | #[o] => s!"{nameText o.one} and {nameText o.other}"
  | _ => s!"{l.size} pairs of them"

/-- What is said of the pairs `l` that overlap: no more than that it seems so where the recipes of
one are not exact. -/
private def overlapWord (l : Array Overlap) : String :=
  if l.all (·.mark == .exact) then "overlap" else "seem to overlap"

/-- Why the volumes of the bodies are not added up, after the first words of the message. -/
def Meets.why : Meets → String
  | .apart _ => ""
  | .told l =>
    let sure := l.filter (·.sure)
    if sure.isEmpty then s!": {pairsText l} may overlap"
    else s!": {pairsText sure} {overlapWord sure}"
  | .running => ": whether bodies overlap is being looked at"
  | .late => ": whether bodies overlap was not told in time"

/-- The first line of the message, where `value` adds up the volumes: how many bodies there are, and
their volumes added up, or why they are not. -/
def totalTextWith (value : Array BodyRow → Option (Scene.Label × Enclosed)) (rows : Array BodyRow)
    (meets : Meets) : String :=
  let n := count rows.size "body" "bodies"
  let t := (totalWith value rows meets).told
  if t.hasNumber then s!"{n}, volume {t.volume}" else
  let waiting := (rows.filter fun r => r.waiting && !r.hasNumber).size
  let without := (rows.filter fun r => !r.waiting && !r.hasNumber && !r.inFloats).size
  let floats := (rows.filter (·.inFloats)).size
  let told := (if waiting == 0 then [] else [s!"{waiting} still being measured"]) ++
    (if without == 0 then [] else [s!"{without} without a volume"]) ++
    (if floats == 0 then [] else [s!"{floats} in floating point, so the volumes are not added up"])
  if told.isEmpty then s!"{n}, no volume for all of them together{meets.why}"
  else s!"{n}, {", ".intercalate told}"

/-- The first line of the message (`totalTextWith`), with the sum of the volumes (`totalValue`). -/
def totalText (rows : Array BodyRow) (meets : Meets) : String := totalTextWith totalValue rows meets

/-- Collect each name once even when the quick check leaves many pairs unexamined. -/
private def addUndecided (limited : Bool) (names : Std.HashSet String) (o : Overlap) :
    Std.HashSet String :=
  if limited || !o.sure then (names.insert o.one).insert o.other else names

/-- The names of both bodies in each undecided pair. -/
def undecidedBodies (pairs : List Overlap) (limited := false) : Std.HashSet String :=
  pairs.foldl (addUndecided limited) {}

/-- The report and the worker include exactly the names involved in an undecided pair. -/
theorem undecidedBodies_contains (pairs : List Overlap) (limited : Bool) (name : String) :
    (undecidedBodies pairs limited).contains name ↔
      ∃ o ∈ pairs, (limited = true ∨ o.sure = false) ∧ (name = o.one ∨ name = o.other) := by
  have collect (ns : Std.HashSet String) :
      (pairs.foldl (addUndecided limited) ns).contains name ↔ ns.contains name ∨
        ∃ o ∈ pairs, (limited = true ∨ o.sure = false) ∧ (name = o.one ∨ name = o.other) := by
    induction pairs generalizing ns with
    | nil => simp
    | cons o os ih =>
      rw [List.foldl_cons, ih]
      simp only [addUndecided, List.mem_cons]
      split <;> simp <;> grind
  simpa [undecidedBodies] using collect {}

/-- The bodies still awaiting an overlap result. A running or late check covers only solid
recipes. For a completed check, list all bodies in undecided pairs if the first line does not
already give the pair. -/
def overlapNotice (rows : Array BodyRow) (meets : Meets) : String :=
  let supported := rows.filter (!·.inFloats)
  let names (rs : Array BodyRow) := ", ".intercalate (rs.map fun r => nameText r.name).toList
  match meets with
  | .apart _ => ""
  | .running | .late =>
    if supported.size < 2 then ""
    else if meets == .running then s!"\nOverlap is being checked for {names supported}."
    else s!"\nThe overlap check did not finish in time for {names supported}."
  | .told pairs =>
    if pairs.size == 1 && rows.all (fun r => r.hasNumber && !r.inFloats) then "" else
    let pending := undecidedBodies pairs.toList
    let undecided := supported.filter fun r => pending.contains r.name
    if undecided.isEmpty then ""
    else s!"\nOverlap remains undecided for {names undecided}."

/-- A timeout names every solid recipe in order, even when other bodies were excluded. -/
theorem overlapNotice_late {rows : Array BodyRow} (h : 2 ≤ (rows.filter (!·.inFloats)).size) :
    overlapNotice rows .late =
      "\nThe overlap check did not finish in time for " ++
        ", ".intercalate ((rows.filter (!·.inFloats)).map fun r => nameText r.name).toList ++
        "." := by
  unfold overlapNotice
  simp only [ite_eq_right (Nat.not_lt.mpr h)]
  rfl

/-- What the labels in the message mean, each said once. -/
def bodiesMeaning (rows : Array BodyRow) (meets : Meets) : String := Id.run do
  let sum := (total rows meets).told
  let rows := rows.map (·.told)
  let mut out := ""
  if rows.any fun r => r.value?.any (·.1 == .exact) then
    out := out ++ s!"\nExact, not proved: closed forms from leancad's exact arithmetic, each with \
      a decimal rounded to {places} places. No proof checks them."
  if rows.any fun r => r.value?.any (·.1 == .approximate) then
    out := out ++ "\nApproximate: the warnings say why."
  if rows.any (·.bounds matches .found _ true) then
    out := out ++ "\nGuaranteed: Lean has checked a proof that the volume of the recipe of that \
      body, as it is written down, lies in the printed interval."
    if sum.bounds matches .found .. then
      out := out ++ " The first line adds up the intervals of the bodies."
    if sum.added && sum.bounds matches .found _ true then
      out := out ++ " Its sum is not proved: that no two bodies overlap is leancad's result, which \
        Lean does not check."
  if let .apart mark := meets then
    if mark != .exact && (total rows meets).hasNumber then
      out := out ++ s!"\nNo overlap of the bodies was found, with numbers marked {mark}. That is \
        no proof that there is none."
  let mut marks : Array String := #[]
  for r in rows do
    if let .found a _ := r.bounds then
      let m := markMeaning a
      unless m.isEmpty || marks.contains m do marks := marks.push m
  let skipped := (rows.filter (·.inFloats)).map fun r => nameText r.name
  unless skipped.isEmpty do
    if rows.size > 1 then
      out := out ++ s!"\nOverlap was not checked for {", ".intercalate skipped.toList}."
    out := out ++ "\nThe volume of a body in floating point is approximate: it is shown when two \
      computations of it agree within one percent. That is no bound on it."
  return marks.foldl (· ++ ·) (out ++ overlapNotice rows meets)

/-- The message for a part with the bodies `rows`: the bodies added up, then a line for each in
order, then what the labels mean. Bounds that say nothing beside a value are left out
(`BodyRow.told`). -/
def bodiesText (rows : Array BodyRow) (meets : Meets) (compilation := false) : String :=
  let lines := rows.map fun r => s!"\n  {nameText r.name}: {r.told.volume (brief := true)}"
  s!"{totalText rows meets}{atBuildText compilation}{lines.foldl (· ++ ·) ""}\
    {bodiesMeaning rows meets}{replayText compilation}"

/-- How many names a sentence about several bodies lists. -/
def namesShown : Nat := 6

/-- The names of bodies for a sentence: the first of them, and how many more there are. `all` is the
number of bodies of the part. -/
def bodiesWords (names : Array String) (all : Nat) : String :=
  if names.size == all && all > 1 then s!"all {all} bodies" else
  let shown := ", ".intercalate ((names.extract 0 namesShown).map nameText).toList
  if names.size ≤ namesShown then shown else s!"{shown} and {names.size - namesShown} more"

/-- The pairs `l` of bodies for a sentence: the first of them, and how many more there are. -/
private def pairsWords (l : Array Overlap) : String :=
  let pair (o : Overlap) := s!"{nameText o.one} and {nameText o.other}"
  let shown := "; ".intercalate ((l.extract 0 namesShown).map pair).toList
  if l.size ≤ namesShown then shown else s!"{shown}; and {l.size - namesShown} more pairs"

/-- The warning about bodies that overlap, when there are any. -/
def Meets.warning? : Meets → Option String
  | .told l =>
    let sure := l.filter (·.sure)
    if sure.isEmpty then none
    else some s!"{pairsWords sure} {overlapWord sure}, so the volumes of the bodies are not added \
      up. Each body has its own volume, and stands whole in a file of the part."
  | _ => none

/-- The words about bodies of which it is not known whether they overlap, when there are any. -/
def Meets.open? : Meets → Option String
  | .told l =>
    let rest := l.filter (!·.sure)
    if rest.isEmpty then none
    else some s!"leancad does not tell whether these overlap, so the volumes of the bodies are not \
      added up: {pairsWords rest}."
  | _ => none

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
