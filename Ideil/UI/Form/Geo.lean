/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.State.Record
import Ideil.UI.VM.Types

/-!
# The geometry of a form

A form has a head (its title), fields that scroll when their place is too low, and a foot (the lines
that OK would write, the state line, the buttons). `sheet` places everything once for a width, in
points of the form's own: the fields from the top of the first one, the foot from its own top. The
painter and the pointer both read that sheet.

The host of a form gives it a `Form.Place`. Nothing here knows which host it is.

## Main definitions

* `Ideil.UI.Form.Place`: where a host puts a form.
* `Ideil.UI.PxForm.Target`: what the pointer can meet in a form.
* `Ideil.UI.PxForm.sheet`, `Ideil.UI.PxForm.height`: the layout, and the height that a form wants.
* `Ideil.UI.PxForm.hits`: the targets in window points.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

/-- Where a host puts a form, in window points. -/
structure Form.Place where
  /-- The left edge; it may lie outside the clip. -/
  x : Int
  /-- The top edge; it may lie outside the clip. -/
  y : Int
  /-- The width. -/
  w : Nat
  /-- The height. The fields scroll when it is less than `PxForm.height`. -/
  h : Nat
  /-- The part of the window in which the form shows. -/
  clip : PxRect
deriving Repr, BEq, Inhabited

namespace PxForm

open Ideil.UI.VM

/-- What the pointer can meet in a form. Fields and parts are places in the form's arrays. -/
inductive Target
  /-- The form itself, where nothing else is. -/
  | sheet
  /-- A text field: the field and its part. -/
  | text (i k : Nat)
  /-- The button that takes a step from a number. -/
  | less (i : Nat)
  /-- The button that adds a step to a number. -/
  | more (i : Nat)
  /-- A check box with its label. -/
  | check (i : Nat)
  /-- A choice. -/
  | choice (i : Nat)
  /-- An option in the open list of a choice. -/
  | option (i k : Nat)
  /-- The box of a pick field. -/
  | box (i : Nat)
  /-- The × of a thing picked. -/
  | drop (i k : Nat)
  /-- The button that takes out everything picked. -/
  | clear (i : Nat)
  /-- A thing offered under a pick field. -/
  | offer (i k : Nat)
  /-- The button that answers a refusal (`Form.fixNow?`). -/
  | fix
  /-- The × of the form. -/
  | close
  /-- The Cancel button. -/
  | cancel
  /-- The Apply button. -/
  | apply
  /-- The OK button. -/
  | ok
deriving Repr, BEq, Inhabited

/-- The name of a target of `f` in a script (`PxTargets.targets`). -/
def Target.name (f : Form) : Target → String
  | .sheet => "form"
  | .text i k =>
    let id := idOf i
    match f.entries[i]? with
    | some (.vector _) => s!"form.field:{id}.{k}"
    | _ => s!"form.field:{id}"
  | .less i => s!"form.less:{idOf i}"
  | .more i => s!"form.more:{idOf i}"
  | .check i => s!"form.check:{idOf i}"
  | .choice i => s!"form.choice:{idOf i}"
  | .option i k =>
    let o := match f.kindAt? i with
      | some (.choice os) => ((os[k]?).map Prod.fst).getD ""
      | _ => ""
    s!"form.option:{idOf i}.{o}"
  | .box i => s!"form.pick:{idOf i}"
  | .drop i k => s!"form.drop:{idOf i}.{k}"
  | .clear i => s!"form.clear:{idOf i}"
  | .offer i k => s!"form.offer:{idOf i}.{k}"
  | .fix => "form.fix"
  | .close => "form.close"
  | .cancel => "form.cancel"
  | .apply => "form.apply"
  | .ok => "form.ok"
where
  /-- The id of the field `i`. -/
  idOf (i : Nat) : String := (f.spec.fields[i]?.map (·.id)).getD ""

/-- How a line of text is shown. -/
inductive Tone
  /-- The text of the interface. -/
  | plain
  /-- Labels and notes. -/
  | dim
  /-- What is wrong. -/
  | bad
deriving Repr, BEq, Inhabited

/-- A line of text of a form that no target holds. -/
structure Line where
  /-- The left edge. -/
  x : Nat
  /-- The top of its line box. -/
  y : Nat
  /-- The text. -/
  text : String
  /-- Its size. -/
  size : Nat := 11
  /-- How it is shown. -/
  tone : Tone := .dim
deriving Repr, BEq, Inhabited

/-- The line of a thing picked in the box of its field. -/
structure Chip where
  /-- The place of the field. -/
  field : Nat
  /-- The place of the thing in it. -/
  place : Nat
  /-- Its box. -/
  box : PxRect
  /-- Its words, broken into lines. -/
  lines : Array String
deriving Repr, BEq, Inhabited

/-- Everything of a form at one width. -/
structure Sheet where
  /-- The width. -/
  w : Nat
  /-- The height of the fields. -/
  bodyH : Nat
  /-- The targets among the fields, from the top of the first. -/
  body : Hits Target
  /-- The lines among the fields. -/
  bodyLines : Array Line
  /-- The things picked. -/
  chips : Array Chip := #[]
  /-- The height of the foot. -/
  footH : Nat
  /-- The buttons, from the top of the foot. -/
  foot : Hits Target
  /-- The lines of the foot: the state line. -/
  footLines : Array Line
  /-- The box of the lines that OK would write, when there are some. -/
  code? : Option PxRect
  /-- Those lines. -/
  codeLines : Array Line
deriving Inhabited

/-! ## Sizes, in points -/

/-- The height of the title. -/
def headH : Nat := 32
/-- The space at the left and right of everything. -/
def pad : Nat := 12
/-- The width of the labels. -/
def labelW : Nat := 72
/-- The left edge of the values. -/
def valueX : Nat := pad + labelW + 8
/-- The height of a text field, a choice and a button. -/
def rowH : Nat := 26
/-- The space between two fields. -/
def gap : Nat := 9
/-- The width of the buttons beside a number. -/
def stepW : Nat := 26
/-- The space between the frame of a text field and its text. -/
def inset : Nat := 7
/-- The height of a thing picked whose words are one line. -/
def chipH : Nat := 22
/-- The height of each further line of its words. -/
def chipLine : Nat := 15
/-- The most lines of the words of a thing picked. -/
def chipLines : Nat := 3
/-- The height of an option in an open list. -/
def optionH : Nat := 24
/-- The width that a form has by itself. -/
def width : Nat := 300
/-- The most lines of the text that OK would write. -/
def codeMax : Nat := 4

/-- `t` as lines of at most `w` points. They break between words; a word wider than `w` ends with
an ellipsis. -/
def wrap (m : UiMetrics) (size w : Nat) (t : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  for word in t.splitOn " " do
    let next := if cur.isEmpty then word else cur ++ " " ++ word
    if m.widthPt size 400 next ≤ w || cur.isEmpty then cur := next
    else
      out := out.push cur
      cur := word
  return (out.push cur).map (m.ellipsize size 400 · w)

/-- The lines `ts` one under the other from (`x`, `y`), and the place under them. -/
private def stack (m : UiMetrics) (ts : Array String) (x y size : Nat) (tone : Tone) :
    Array Line × Nat :=
  let h := m.lineBox size
  (ts.mapIdx fun i text => { x, y := y + i * h, text, size, tone }, y + ts.size * h)

/-- The layout of `f` at the width `w`. -/
def sheet (s : State) (f : Form) (w : Nat) : Sheet := Id.run do
  let m := s.uiMetrics
  let right := w - min w pad
  let valueW := right - min right valueX
  let line := m.lineBox 11
  let vs := f.values
  let troubles := f.troubles
  let mut hits : Hits Target := #[]
  let mut lines : Array Line := #[]
  let mut chips : Array Chip := #[]
  let mut y := pad
  for i in [0:f.spec.fields.size] do
    let some d := f.spec.fields[i]? | continue
    let some e := f.entries[i]? | continue
    if !d.shown vs then continue
    let top := y
    let isCheck := d.kind matches .check
    -- the label, with the count of a pick field under it
    let mut labelEnd := top
    if !isCheck then
      let (ls, y1) := stack m (wrap m 12 labelW d.label) pad (top + (rowH - min rowH
        (m.lineBox 12)) / 2) 12 .dim
      lines := lines ++ ls
      labelEnd := y1
      if let (.pick what .., .picks ps) := (d.kind, e) then
        let n := if ps.isEmpty then "none" else what.count (Form.Picked.total ps)
        let (ls, y2) := stack m #[n] pad y1 11 .dim
        lines := lines ++ ls
        labelEnd := y2
    -- the value
    match d.kind, e with
    | .number _, _ =>
      let tw := valueW - min valueW (2 * (stepW + 4))
      hits := hits ++ #[(.text i 0, ⟨valueX, y, tw, rowH⟩),
        (.less i, ⟨valueX + tw + 4, y, stepW, rowH⟩),
        (.more i, ⟨valueX + tw + stepW + 8, y, stepW, rowH⟩)]
      y := y + rowH
    | .vector .., .vector ts =>
      let n := max 1 ts.size
      let tw := (valueW - min valueW (4 * (n - 1))) / n
      for k in [0:ts.size] do
        hits := hits.push (.text i k, ⟨valueX + k * (tw + 4), y, tw, rowH⟩)
      y := y + rowH
    | .name, _ | .line, _ | .term, _ =>
      hits := hits.push (.text i 0, ⟨valueX, y, valueW, rowH⟩)
      y := y + rowH
    | .choice _, _ =>
      hits := hits.push (.choice i, ⟨valueX, y, valueW, rowH⟩)
      y := y + rowH
    | .check, _ =>
      hits := hits.push (.check i, ⟨valueX, y, valueW, rowH⟩)
      y := y + rowH
    | .pick _ _ _ offers, .picks ps =>
      let mut cy := y + 3
      let mut drops : Hits Target := #[]
      for h : k in [0:ps.size] do
        let words := (wrap m 12 (valueW - min valueW (inset + 28)) ps[k].label).extract 0 chipLines
        let ch := chipH + (words.size - 1) * chipLine
        chips := chips.push
          { field := i, place := k, box := ⟨valueX, cy, valueW, ch⟩, lines := words }
        drops := drops.push (.drop i k, ⟨valueX + valueW - min valueW 24, cy, 20, chipH⟩)
        cy := cy + ch
      let h := max rowH (cy + 3 - y)
      hits := hits.push (.box i, ⟨valueX, y, valueW, h⟩) ++ drops
      y := y + h
      let mut x := valueX
      let mut under := false
      for k in [0:offers.size] do
        let bw := m.widthPt 11 400 ((offers[k]?.map (·.label)).getD "") + 14
        if x + bw > right && x > valueX then
          x := valueX
          y := y + 24
        hits := hits.push (.offer i k, ⟨x, y + 4, bw, 20⟩)
        x := x + bw + 4
        under := true
      if ps.size ≥ 2 then
        let bw := m.widthPt 11 400 "Clear" + 14
        if x + bw > right && x > valueX then
          x := valueX
          y := y + 24
        hits := hits.push (.clear i, ⟨right - min right bw, y + 4, bw, 20⟩)
        under := true
      if under then y := y + 24
    | _, _ => pure ()
    -- what follows from the value, the limit, and what is wrong
    let told := " ".intercalate ([d.tells f.values, d.seen].filter (!·.isEmpty))
    if !told.isEmpty then
      let (ls, y1) := stack m (wrap m 11 valueW told) valueX (y + 3) 11 .plain
      lines := lines ++ ls
      y := y1
    let trouble? := troubles.find? fun t => t.field == i && !t.missing
    if !d.note.isEmpty && !trouble?.any (·.say == d.note) then
      let (ls, y1) := stack m (wrap m 11 valueW d.note) valueX (y + 3) 11 .dim
      lines := lines ++ ls
      y := y1
    if let some t := trouble? then
      let (ls, y1) := stack m (wrap m 11 valueW t.say) valueX (y + 3) 11 .bad
      lines := lines ++ ls
      y := y1
    y := max y labelEnd + gap
  -- the foot
  let mut fy := 8
  let inner := right - min right pad
  let mut code? : Option PxRect := none
  let mut codeLines : Array Line := #[]
  if !f.text.isEmpty then
    let more := f.text.size - min f.text.size codeMax
    let ts := (f.text.extract 0 codeMax).map (m.ellipsize 11 400 · (inner - min inner 16))
    let ts := if more == 0 then ts else ts.push s!"and {more} more"
    let (ls, y1) := stack m (#["OK writes:"] ++ ts) (pad + 8) (fy + 5) 11 .plain
    codeLines := ls.mapIdx fun k l => if k == 0 then { l with tone := .dim } else l
    code? := some ⟨pad, fy, inner, y1 + 5 - fy⟩
    fy := y1 + 13
  let st := f.status
  let (footLines, y1) := stack m (wrap m 12 inner st.say) pad fy 12
    (if st.bad then .bad else .dim)
  fy := max (y1 + 8) (fy + line)
  let mut foot : Hits Target := #[]
  if let some x := f.fixNow? then
    let bw := min inner (m.widthPt 12 400 x.label + 24)
    foot := foot.push (.fix, ⟨pad, fy, bw, rowH⟩)
    fy := fy + rowH + 8
  let mut x := right
  for (t, words) in #[(Target.ok, "OK"), (.apply, "Apply"), (.cancel, "Cancel")] do
    if t == .apply && !f.spec.apply then continue
    let bw := max 58 (m.widthPt 13 400 words + 24)
    foot := foot.push (t, ⟨x - min x bw, fy, bw, rowH⟩)
    x := x - min x (bw + 8)
  return { w, bodyH := y - gap + 4, body := hits, bodyLines := lines, chips
           footH := fy + rowH + 10, foot, footLines, code?, codeLines }

/-- The height that a form wants at the width `w`. -/
def height (s : State) (f : Form) (w : Nat) : Nat :=
  let sh := sheet s f w
  headH + sh.bodyH + sh.footH

/-- The height that the fields get in the place `p`. -/
def Sheet.bodyView (sh : Sheet) (p : Form.Place) : Nat :=
  p.h - min p.h (headH + sh.footH)

/-- The most that the fields can be scrolled in the place `p`. -/
def Sheet.scrollMax (sh : Sheet) (p : Form.Place) : Nat := sh.bodyH - min sh.bodyH (sh.bodyView p)

/-- The part of the rectangle with the corner (`x`, `y`) and the size `w` by `h` inside `c`. -/
def cut (c : PxRect) (x y : Int) (w h : Nat) : PxRect :=
  let x0 := max (c.x : Int) x
  let y0 := max (c.y : Int) y
  let x1 := min (c.x + c.w : Int) (x + w)
  let y1 := min (c.y + c.h : Int) (y + h)
  if x0 < x1 && y0 < y1 then ⟨x0.toNat, y0.toNat, (x1 - x0).toNat, (y1 - y0).toNat⟩ else {}

/-- The part of the window in which the form shows. -/
def box (p : Form.Place) : PxRect := cut p.clip p.x p.y p.w p.h

/-- The part of the window in which its fields show. -/
def bodyClip (sh : Sheet) (p : Form.Place) : PxRect :=
  cut p.clip p.x (p.y + headH) p.w (sh.bodyView p)

/-- The top of the first field in the window. -/
def bodyTop (f : Form) (sh : Sheet) (p : Form.Place) : Int :=
  p.y + headH - min f.scroll (sh.scrollMax p)

/-- The top of the foot in the window. -/
def footTop (sh : Sheet) (p : Form.Place) : Int := p.y + headH + sh.bodyView p

/-- The open list of a choice in the window: its box, over the form and not cut by it. It is under
the choice, or above it when the window ends there. `bottom` is the lower edge of the window. -/
def listBox? (f : Form) (sh : Sheet) (p : Form.Place) (bottom : Nat) : Option PxRect := do
  let (i, _) ← f.list?
  let r ← sh.body.get? (.choice i)
  let (_, n) := f.chosen i
  let h := n * optionH + 8
  let y := bodyTop f sh p + r.y
  let below := y + rowH + 2
  let top := if below + h > bottom && y ≥ h + 2 then y - h - 2 else below
  return ⟨(p.x + r.x).toNat, top.toNat, r.w, h⟩

/-- The targets of `f` in window points; the later ones are on top. `bottom` is the lower edge of
the window. -/
def hits (f : Form) (sh : Sheet) (p : Form.Place) (bottom : Nat) : Hits Target := Id.run do
  let mut out : Hits Target := #[(.sheet, box p)]
  let clip := bodyClip sh p
  let top := bodyTop f sh p
  for (t, r) in sh.body do
    out := out.push (t, cut clip (p.x + r.x) (top + r.y) r.w r.h)
  for (t, r) in sh.foot do
    out := out.push (t, cut p.clip (p.x + r.x) (footTop sh p + r.y) r.w r.h)
  out := out.push (.close, cut p.clip (p.x + p.w - 30) (p.y + 5) 22 22)
  if let (some (i, _), some b) := (f.list?, listBox? f sh p bottom) then
    for k in [0:(f.chosen i).2] do
      out := out.push (.option i k, ⟨b.x, b.y + 4 + k * optionH, b.w, optionH⟩)
  return out.filter (!·.2.isEmpty)

/-- The thing picked whose line is at the point (`x`, `y`) of the window: its field and its place.
-/
def Sheet.chipAt? (sh : Sheet) (f : Form) (p : Form.Place) (x y : Nat) : Option (Nat × Nat) := do
  if f.list?.isSome || !(bodyClip sh p).contains x y then none
  let (x, y) := ((x : Int) - p.x, (y : Int) - bodyTop f sh p)
  if x < 0 || y < 0 then none
  let c ← sh.chips.find? (·.box.contains x.toNat y.toNat)
  return (c.field, c.place)

/-- The weight and size of the text in a text field. -/
def textSize : Nat := 13

/-- The points before the text of a part of a vector: its name. -/
def partGap (s : State) (f : Form) (i k : Nat) : Nat :=
  match f.kindAt? i with
  | some (.vector parts ..) => s.uiMetrics.widthPt 11 400 (parts.getD k "") + 5
  | _ => 0

/-- The first point of the text of the text field `r` and its room. -/
def textRoom (s : State) (f : Form) (i k : Nat) (r : PxRect) : Nat × Nat :=
  let before := inset + partGap s f i k
  (r.x + before, r.w - min r.w (before + inset))

end PxForm

end Ideil.UI
