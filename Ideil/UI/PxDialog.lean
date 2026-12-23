/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View
import Ideil.UI.Codicon

/-!
# Dialogs and the message toast in pixels

`docs/design/chrome.md`, "Dialogs" and "Messages".

**Dialogs** follow the custom dialog box of VS Code:

* The box is 480 points wide, centered, a third of the way down the window.
* It has `editorWidget.background`, the widget border and shadow, and `cornerRadius.large` 8.
* It has a 32 point icon. This is a warning in `notificationsWarningIcon.foreground` when a button
  discards, and otherwise info.
* The title is bold 13, and the body is 13.
* The buttons are at the bottom right (26 high, at least 80 wide, 8 apart). The selected button has
  `button.background` with the focus border. The other buttons are secondary buttons.
* A check box (`Dialog.check?`) is a row of its own above the buttons: a box of `checkBox` points
  with the input border, a check mark when ticked, the focus border when it has the selection, and
  its label.

Each button stands for its cell (`Dialog.buttonCells`).

The body is laid out by measured width (`bodyLines`), and never cut. Each line wraps between words,
and a word wider than a line wraps between its characters (the dialog text of VS Code,
`word-wrap: break-word`). A wrapped line keeps its indent. The rows of a list of items
(`Dialog.listSpan`, the quit dialogs) are the exception: each is one line, fitted to the width as
the terminal fits it (`QuitRule.fitRows` in the font's points), so two items are never drawn alike.
A wrap could draw two different names as the same lines (a name broken at a space and one broken
inside a word).

The rows of a table (`Dialog.stops`, the groups of Verify This Build) are cut into cells drawn at
measured columns. Thus they line up in the proportional font. The last cell of a row wraps inside
its column.

The box grows with the body, up to the height of the window less `margin` above and below. The
dialog of VS Code also grows with its message. A body that is taller than that shows as many lines
as fit. It scrolls with the wheel (`Dialog.scroll`, clamped to `scrollMax`), and draws a slider at
its right edge.

**Messages**: the message line of the reducer (`State.message`) becomes a notification toast at the
bottom right. It follows the toasts of VS Code: 450 wide, 7 in from the right, above the status bar.
It has `notifications.background`, its border, radius 8 and the shadow.

* The toast shows the severity icon and the text, wrapped onto as many lines as fit above the status
  bar.
* A message that is longer is shown in its short form when it has one (`State.shortOf?`, its
  qualification first). Otherwise it ends with `…`. The hover of the toast shows the whole message.

The message row has no band. A diagnostic at the cursor does not show again there, because the error
lens and the Problems panel show it, as in VS Code.
-/

namespace Ideil.UI.PxDialog

open Ideil.Term

/-- The text size of the dialog and the toast (points). -/
def font : Nat := 13

/-- The side of a dialog's check box, in points. -/
def checkBox : Nat := 16

/-- The height of the row of a dialog's check box, in points. -/
def checkRowH : Nat := 26

/-- A soft shadow (`ChromeOp.shadow`). By default this is `--vscode-shadow-xl` of VS Code 1.145
(`0 0 20px` black at 15 %). For `blur` 12, it is `--vscode-shadow-lg` (`0 0 12px`, 14 %). -/
def shadowOps (_s : State) (b : PxRect) (r : Nat) (blur : Nat := 20) : Array ChromeOp :=
  #[.shadow b.x b.y b.w b.h (.rgb 0 0 0) r blur (if blur ≥ 20 then 38 else 36)]

/-- The height of a body line, in points. -/
def lineH : Nat := 18

/-- The room between two cells of a table row (`Dialog.stops`), in points. -/
def colGap : Nat := 12

/-- The room that the box keeps from the top and bottom edges of the window, in points. -/
def margin : Nat := 20

/-- The height of the box without its body, in points. This is the top padding, the title, the room
above the buttons, the buttons and the bottom padding. -/
def chromeH : Nat := 20 + 18 + 20 + 26 + 20

/-- The smallest width of the last column of a table, in points. A narrower column will wrap each
word onto its own line. -/
def minCol : Nat := 60

/-- `t` as lines of at most `w` points in the font of the dialog. The lines break between words, and
a word wider than `w` breaks between its characters (the dialog text of VS Code,
`word-wrap: break-word`). Each piece has at least one character. An empty `t` is one empty line. -/
def wrapPt (m : UiMetrics) (t : String) (w : Nat) : Array String := Id.run do
  let fits (x : String) : Bool := m.widthPt font 400 x ≤ w
  let mut out : Array String := #[]
  let mut cur := ""
  for wd in t.splitOn " " do
    let cand := if cur.isEmpty then wd else cur ++ " " ++ wd
    if fits cand then
      cur := cand
      continue
    if !cur.isEmpty then out := out.push cur
    -- the word alone, broken between its characters while it is wider than a line
    let mut rest := wd.toList
    for _ in [0:wd.length] do
      if fits (String.ofList rest) then break
      let piece := Ideil.Core.Text.takeWithin (m.advance font 400) rest (w * 100)
      let piece := if piece.isEmpty then rest.take 1 else piece
      out := out.push (String.ofList piece)
      rest := rest.drop piece.length
    cur := String.ofList rest
  return out.push cur

/-- One line of the body as drawn: its pieces, each at an offset in points from the left edge of the
body. -/
abbrev VLine := Array (Nat × String)

/-- The cells of `l` at the character columns `stops`, each without its padding, when `l` is a row
of the table. A row of the table (`Dialog.stops`) goes past the last stop, and has a blank
immediately before each stop and none at the stop. Otherwise, the value is `none`. -/
def rowCells? (stops : Array Nat) (l : String) : Option (Array String) := do
  let last ← stops.back?
  let cs := l.toList.toArray
  guard (cs.size > last)
  guard (stops.all fun k => k > 0 && cs[k - 1]? == some ' ' && cs[k]? != some ' ')
  let bounds := #[0] ++ stops ++ #[cs.size]
  return (Array.range (bounds.size - 1)).map fun i =>
    (String.ofList (cs.extract bounds[i]! bounds[i + 1]!).toList).trimAsciiEnd.toString

/-- The body of `d` laid out in `tw` points, line by line as drawn:

* Each line wraps (`wrapPt`), and its first blanks stay as an indent of each piece.
* A row of the list (`Dialog.listSpan`) is one line: the rows of `QuitRule.fitRows` in the points
  of the font (shortened in the middle, apart from each other), each with its first blanks as its
  indent. Only a box too narrow for `1. …` wraps them as other lines.
* A row of the table (`rowCells?`) is cut into cells, each drawn at its column. Each column is as
  wide as its widest cell in any row, and columns are `colGap` apart.
* The last cell wraps inside its column, which is at least `minCol` wide. -/
def bodyLines (m : UiMetrics) (d : Dialog) (tw : Nat) : Array VLine := Id.run do
  let rows := d.body.map (rowCells? d.stops)
  let n := d.stops.size
  let mut colW : Array Nat := Array.replicate n 0
  for r? in rows do
    if let some cs := r? then
      for i in [0:n] do colW := colW.set! i (max colW[i]! (m.widthPt font 400 (cs[i]?.getD "")))
  let mut xs : Array Nat := #[0]
  for i in [0:n] do xs := xs.push (xs[i]! + colW[i]! + colGap)
  -- the rows of the list, fitted together in hundredths of a point (`UiMetrics.width` adds up)
  let span := d.listSpan
  let fitted := span.bind fun (s, k) =>
    QuitRule.fitRows (m.width font 400) (tw * 100) (d.body.extract s (s + k))
  let mut out : Array VLine := #[]
  for h : i in [0:d.body.size] do
    let l := d.body[i]
    let listRow := match span, fitted with
      | some (s, k), some rs => if s ≤ i && i < s + k then rs[i - s]? else none
      | _, _ => none
    if let some r := listRow then
      let k := (r.toList.takeWhile (· == ' ')).length
      let ind := m.widthPt font 400 (String.ofList (List.replicate k ' '))
      out := out.push #[(ind, (r.drop k).toString)]
      continue
    match rows[i]? with
    | some (some cs) =>
      let lx := xs[n]!
      let detail := wrapPt m (cs[n]?.getD "") (max minCol (tw - min tw lx))
      let first := ((Array.range n).map fun j => (xs[j]!, cs[j]!)).push (lx, detail[0]!)
      out := out.push first
      for piece in detail.extract 1 detail.size do out := out.push #[(lx, piece)]
    | _ =>
      let k := (l.toList.takeWhile (· == ' ')).length
      let ind := m.widthPt font 400 (String.ofList (List.replicate k ' '))
      for piece in wrapPt m (l.drop k).toString (tw - min tw ind) do
        out := out.push #[(ind, piece)]
  return out

/-- The box of the open dialog and the boxes of its buttons (with their indices). Also, its body as
laid out (`bodyLines`) and the lines that are shown. -/
structure Geo where
  /-- The open dialog. -/
  d : Dialog
  /-- The box of the dialog in cells. -/
  cells : Rect
  /-- The box of the dialog in points. -/
  box : PxRect
  /-- The index of each button in the buttons of the dialog, with its box in points. -/
  buttons : Array (Nat × PxRect)
  /-- The lines of the body as drawn (`bodyLines`). -/
  lines : Array VLine := #[]
  /-- The first line shown (`Dialog.scroll`, clamped). -/
  top : Nat := 0
  /-- How many lines are shown. -/
  shown : Nat := 0
  /-- The row of the check box and its label, in points (`none`: no check box). -/
  check? : Option PxRect := none
deriving Inhabited

/-- The geometry of the open dialog in points, or `none` without a dialog or pixel geometry. The box
grows with the wrapped body, up to the height of the window less `margin` above and below. A body
that is taller than that shows the lines from `Dialog.scroll` (clamped) that fit. The `Dialog.hint`
takes one more line below the body, which no scroll moves, and the check box one more below it. -/
def geo? (s : State) (l : Layout := layout s) : Option Geo := do
  let d ← s.dialog?
  let p ← l.px
  let m := s.uiMetrics
  let W := p.window.w
  let H := p.window.h
  let w := min 480 (W - min W 40)
  let lines := bodyLines m d (w - min w (20 + 32 + 12 + 20))
  let maxH := H - min H (2 * margin)
  -- the hint's line (`Dialog.hint`), below the body, never scrolled
  let hintH := if d.hint.isEmpty then 0 else lineH
  -- the check box's row (`Dialog.check?`), below the hint
  let checkH := if d.check?.isSome then checkRowH else 0
  let shown := min lines.size (max 1 ((maxH - min maxH (chromeH + hintH + checkH)) / lineH))
  let top := min d.scroll (lines.size - shown)
  let h := chromeH + shown * lineH + hintH + checkH
  let x := (W - min W w) / 2
  let y := max (min margin ((H - min H h) / 2)) ((H - min H h) / 3)
  let ws := d.buttons.map fun (l, _) => max 80 (m.widthPt font 400 l + 24)
  let total := ws.foldl (· + ·) 0 + 8 * (ws.size - min ws.size 1)
  let mut bx := x + w - min (x + w) (20 + total)
  let mut bs := #[]
  for i in [0:ws.size] do
    bs := bs.push (i, (⟨bx, y + h - 20 - 26, ws[i]!, 26⟩ : PxRect))
    bx := bx + ws[i]! + 8
  let tx := x + 20 + 32 + 12
  let check? := d.check?.map fun (l, _) =>
    (⟨tx, y + 20 + 18 + shown * lineH + hintH, checkBox + 6 + m.widthPt font 400 l, checkRowH⟩ :
      PxRect)
  return { d, cells := d.rect s.cols s.rows, box := ⟨x, y, w, h⟩, buttons := bs, lines, top,
           shown, check? }

/-- How far the body of the open dialog scrolls: the lines that do not fit. This is 0 without pixel
geometry, in the terminal, or when the body fits. -/
def scrollMax (s : State) (l : Layout := layout s) : Nat :=
  match geo? s l with
  | some G => G.lines.size - G.shown
  | none => 0

/-- The painter of the open dialog, in points: shadow, box, border, icon, title, body lines and
buttons. Empty without a dialog. -/
def dialogOps (s : State) (l : Layout := layout s) : Array ChromeOp := Id.run do
  let some G := geo? s l | return #[]
  let m := s.uiMetrics
  let th := s.theme
  let b := G.box
  -- `.monaco-dialog-box`: `cornerRadius.xLarge` 12, `--vscode-shadow-xl`
  let mut out := shadowOps s b 12
  out := out.push (.rect b.x b.y b.w b.h (s.theme.bgOr .widget th.tabActiveBg) 12)
  out := out.push (.stroke b.x b.y b.w b.h (s.theme.fgOr .widgetBorder th.borderLine) 1 12)
  let warn := G.d.buttons.any fun (_, a) =>
    a == .discard || (match a with | .deletePath .. | .terminalPaste .. => true | _ => false)
  if m.icons then
    out :=
      out.push (.icon (if warn then Codicon.warning else Codicon.cp "info") (b.x + 20) (b.y + 20) 32
      (if warn then
        s.theme.fgOr .msgWarning (.rgb 0xCC 0xA7 0) else s.theme.fgOr .msgInfo th.accent.fg))
  let tx := b.x + 20 + 32 + 12
  let tw := b.w - min b.w (20 + 32 + 12 + 20)
  out := out.push (.text tx (b.y + 20) (m.ellipsize font 700 G.d.title tw) font th.editor.fg 700)
  -- the body as laid out, never cut: the lines shown from `top`
  for j in [0:G.shown] do
    for (dx, t) in (G.lines[G.top + j]?).getD #[] do
      out := out.push
        (.text (tx + dx) (b.y + 20 + 18 + j * lineH) t font (s.theme.fgOr .popup th.editor.fg))
  -- the hint on its own line below the body, never scrolled away
  if !G.d.hint.isEmpty then
    out := out.push (.text tx (b.y + 20 + 18 + G.shown * lineH)
      (m.ellipsize font 400 G.d.hint tw) font (s.theme.fgOr .popup th.editor.fg))
  -- the check box: the box, a check mark when ticked, the focus border when selected, the label
  if let (some r, some (l, on)) := (G.check?, G.d.check?) then
    let by_ := r.y + (checkRowH - min checkRowH checkBox) / 2
    out := out.push (.rect r.x by_ checkBox checkBox (s.theme.bgOr .widget th.tabActiveBg) 3)
    out := out.push (.stroke r.x by_ checkBox checkBox
      (if G.d.onCheck then s.theme.fgOr .focusBorder th.accent.fg
       else s.theme.fgOr .inputBorder (s.theme.fgOr .buttonBorder th.borderLine)) 1 3)
    if on then
      if m.icons then
        out := out.push (.icon (Codicon.cp "check") r.x by_ checkBox
          (s.theme.fgOr .popup th.editor.fg))
      else
        out := out.push (.text (r.x + 3) (by_ + (checkBox - min checkBox (m.lineBox font)) / 2)
          "✓" font (s.theme.fgOr .popup th.editor.fg))
    let ly := r.y + (checkRowH - min checkRowH (m.lineBox font)) / 2
    out := out.push (.text (r.x + checkBox + 6) ly
      (m.ellipsize font 400 l (tw - min tw (checkBox + 6))) font (s.theme.fgOr .popup th.editor.fg))
  -- a body taller than the box: a slider at the right edge (VS Code's overlay slider)
  if G.lines.size > G.shown then
    let trackY := b.y + 20 + 18
    let trackH := G.shown * lineH
    let thumbH := max 12 (trackH * G.shown / G.lines.size)
    let range := G.lines.size - G.shown
    let thumbY := trackY + (trackH - min trackH thumbH) * G.top / range
    out := out.push (.rect (b.x + b.w - min (b.x + b.w) 10) thumbY 6 thumbH
      (s.theme.bgOr .scrollbarSliderBg th.dim.fg) 3)
  for (i, r) in G.buttons do
    let sel := i == G.d.sel
    let hov := s.hoverPt.any fun (x, y) => r.contains x y
    let bg := if sel then
      s.theme.bgOr .button th.accent.fg else s.theme.bgOr .buttonSecondary th.tabActiveBg
    let bg := if hov && !sel then s.theme.bgOr .buttonHoverBg bg else bg
    let tfg := if sel then ThemePalette.controlText th .button (s.theme.bgOr .button th.accent.fg)
      else s.theme.fgOr .buttonSecondary th.editor.fg
    out := out.push (.rect r.x r.y r.w r.h bg 4)
    if sel then
      out := out.push
        (.stroke (r.x - min r.x 2) (r.y - min r.y 2) (r.w + 4) (r.h + 4)
          (s.theme.fgOr .focusBorder th.accent.fg) 1 6)
    -- a secondary button's border is `button.secondaryBorder` (#333536 in Dark 2026, =
    -- `input.border`)
    else
      out := out.push
        (.stroke r.x r.y r.w r.h
          (s.theme.fgOr .inputBorder (s.theme.fgOr .buttonBorder th.borderLine)) 1 4)
    let l := (G.d.buttons[i]!).1
    let lw := m.widthPt font 400 l
    out := out.push
      (.text (r.x + (r.w - min r.w lw) / 2) (r.y + (26 - min 26 (m.lineBox font)) / 2) l font tfg)
  return out

/-- The cell that a point stands for when a dialog is open: the cell of a button, or the first cell
of the check box (`Dialog.checkAt`). Otherwise, there is no cell. -/
def cellAt? (s : State) (x y : Nat) (l : Layout := layout s) (G? : Option Geo := geo? s l) :
    Option (Nat × Nat) := do
  let G ← G?
  let rc := G.cells
  match G.buttons.find? (·.2.contains x y) with
  | some (i, _) =>
    let (_, cx, _) ← (G.d.buttonCells rc).find? (·.1 == i)
    return (cx, Dialog.buttonRow rc)
  | none =>
    if G.check?.any (·.contains x y) then return (rc.x + 2, Dialog.checkRow rc)
    return (s.cols, s.rows)

/-! ### The message toast -/

/-- The prefix of the message of a quit that a failed save stopped (`State.notSavedQuitText`). -/
def quitStoppedPrefix : String := "Not saved, IDEiL stays open"

/-- The severity of a message by its words (`error`, `warning`). A quit that a failed save stopped
(`quitStoppedPrefix`) is a warning, as VS Code shows a close that was stopped. Otherwise, the
severity is info. -/
def severityOf (msg : String) : Severity :=
  let t := msg.toLower
  if t.startsWith "error" || (t.splitOn "failed").length > 1 then .error
  else if t.startsWith "warning" || msg.startsWith quitStoppedPrefix then .warning else .info

/-- The lines of the message of a toast, each at most `tw` points wide, and `true` if they are the
whole message.

* The lines wrap between words, and a word wider than a line wraps between its characters
  (`wrapPt`).
* There are at most `maxLines` lines, and at least one.
* A message that is longer is shown in its short form `short?` when it has one (`State.shortOf?`,
  which gives its qualification first).
* A text that is still longer ends its last line with `…`.

Only the message itself, wrapped whole, counts as whole. Otherwise, the hover of the toast shows the
whole message (`toastFull?`). This function reads at most `maxLines × 400` characters of the
message. -/
def toastFit (s : State) (msg : String) (tw : Nat) (maxLines : Nat := 3)
    (short? : Option String := none) : Array String × Bool :=
  let m := s.uiMetrics
  let cap := max 1 maxLines
  let lay (t : String) : Array String × Bool :=
    let head := (t.take (cap * 400)).copy
    (wrapPt m (head.map fun c => if c == '\n' then ' ' else c) tw,
      head.utf8ByteSize < t.utf8ByteSize)
  let (ls, cut) := lay msg
  if ls.size ≤ cap && !cut then (ls, true) else
  let (ls, cut) := match short? with
    | some sh => lay sh
    | none => (ls, cut)
  if ls.size ≤ cap && !cut then (ls, false) else
  let rest := (" ".intercalate (ls.extract (cap - 1) ls.size).toList).trimAscii.copy
  let last := m.ellipsize font 400 rest (tw - min tw (m.widthPt font 400 "…"))
  ((ls.extract 0 (cap - 1)).push (if last.endsWith "…" then last else last ++ "…"), false)

/-- The lines of the message of a toast (`toastFit` without a short form). -/
def toastLines (s : State) (msg : String) (tw : Nat) (maxLines : Nat := 3) : Array String :=
  (toastFit s msg tw maxLines).1

/-- How long an older (stacked) toast stays (VS Code removes toasts after some time). -/
def stackMs : Nat := 10_000
/-- At most this many older toasts. -/
def stackMax : Nat := 2
/-- A message replaced sooner than this was a short step of a flow. It is not stacked. -/
def stackMinShown : Nat := 2000

/-- A toast as drawn. It has these values:

* its box, its lines and its message;
* which toast it is (`none` for the toast of the current message, `some i` for the stacked
  `toastStack[i]`);
* `true` if its lines are the whole message. -/
structure Toast where
  /-- The box, in points. -/
  box : PxRect
  /-- The lines drawn. -/
  lines : Array String
  /-- The whole message. -/
  msg : String
  /-- `none` for the toast of the current message, or `some i` for the stacked `toastStack[i]`. -/
  stack? : Option Nat
  /-- True if the lines are the whole message, wrapped (not its short form, not cut). -/
  whole : Bool
  deriving Inhabited, Repr

/-- Each toast, from the bottom up: the toast of the current message (`none`), then the stacked
older toasts (`some i`, the newest first). Each has its box, lines and message, and a close button.
The toasts are 8 points apart.

* The current message wraps onto as many lines as the room above the status bar holds (VS Code shows
  the whole message of a notification).
* An older message wraps onto 3 lines at most.
* A message that does not fit shows its short form when it has one (`toastFit`). -/
def toasts (s : State) (l : Layout := layout s) : Array Toast := Id.run do
  if s.dialog?.isSome then return #[]
  let some p := l.px | return #[]
  let w := min 450 (p.window.w - min p.window.w 20)
  let tw := w - 36 - 16 - 26
  let mut bottom := p.status.y - min p.status.y 7
  let mut out := #[]
  let mut items : Array (String × Option Nat) := if s.message.isEmpty then
    #[] else #[(s.message, none)]
  for k in [0:s.toastStack.size] do
    let i := s.toastStack.size - 1 - k
    let (msg, t0) := s.toastStack[i]!
    if s.nowMs < t0 + stackMs then items := items.push (msg, some i)
  for (msg, i) in items do
    -- the lines that fit between the title bar's 40 points and `bottom`
    let room := (bottom - min bottom (40 + 22)) / 20
    if room == 0 then break
    let (lines, whole) := toastFit s msg tw (if i.isNone then room else min 3 room) (s.shortOf? msg)
    let h := max 42 (22 + lines.size * 20)
    if bottom < h + 40 then break
    out := out.push
      { box := ⟨p.window.w - min p.window.w (w + 7), bottom - h, w, h⟩, lines, msg, stack? := i,
        whole }
    bottom := bottom - h - 8
  return out

/-- The whole message of the toast named `name` (`toast`, `toast:<i>`, as `targets` names them), for
the hover of the toast. The value is not `none` exactly when the lines are not the whole message
(`Toast.whole`). That is, the lines are its short form, or end with `…`. -/
def toastFull? (s : State) (name : String) (l : Layout := layout s) : Option String := do
  let t ← (toasts s l).find? fun t =>
    name == (match t.stack? with | none => "toast" | some i => s!"toast:{i}")
  if t.whole then none else some t.msg

/-- The toast of the current message: its box and lines (`none` if there is no message). -/
def toast? (s : State) : Option (PxRect × Array String) :=
  ((toasts s).find? (·.stack?.isNone)).map fun t => (t.box, t.lines)

/-- The close button of a toast. This is the toolbar of VS Code at the top right: `codicon-close` 16
in a 22 point action. -/
def closeBox (b : PxRect) : PxRect := ⟨b.x + b.w - min (b.x + b.w) 30, b.y + 10, 22, 22⟩

/-- The painter of the toasts, in points. For each toast, it draws the shadow, box, border, severity
icon, text lines and close button. -/
def toastOps (s : State) (l : Layout := layout s) : Array ChromeOp := Id.run do
  let m := s.uiMetrics
  let th := s.theme
  let mut out := #[]
  for t in toasts s l do
    let (b, lines, msg) := (t.box, t.lines, t.msg)
    out := out ++ shadowOps s b VsM.radius 12
    out := out.push (.rect b.x b.y b.w b.h (s.theme.bgOr .notification th.tabActiveBg) VsM.radius)
    out := out.push
      (.stroke b.x b.y b.w b.h (s.theme.fgOr .notificationBorder th.borderLine) 1 VsM.radius)
    let sev := severityOf msg
    if m.icons then
      let (cp, c) := match sev with
        | .error => (Codicon.error, s.theme.fgOr .msgError (.rgb 0xF4 0x87 0x71))
        | .warning => (Codicon.warning, s.theme.fgOr .msgWarning (.rgb 0xCC 0xA7 0))
        | _ => (Codicon.cp "info", s.theme.fgOr .msgInfo th.accent.fg)
      out := out.push (.icon cp (b.x + 12) (b.y + 13) 16 c)
      let cb := closeBox b
      if s.hoverPt.any fun (x, y) => cb.contains x y then
        out := out.push
          (.rect cb.x cb.y cb.w cb.h (s.theme.bgOr .toolbarHoverBg th.tabActiveBg) VsM.radiusSmall)
      out := out.push
        (.icon (Codicon.cp "close") (cb.x + 3) (cb.y + 3) 16 (s.theme.fgOr .iconFg th.dim.fg))
    for i in [0:lines.size] do
      out := out.push
        (.text (b.x + 36) (b.y + 11 + i * 20 + (20 - min 20 (m.lineBox font)) / 2) lines[i]! font
          (s.theme.fgOr .notification th.editor.fg))
  return out

/-- Updates the toast stack:

* A message that another message replaces goes onto the stack. One that quotes a CAD result does
  not (`State.quotesCadResult`), because the result can lose its confirmation while the toast stays.
  For the same reason, a pass of the Comparator audit does not (`Comparator.passWords`).
* A cleared message clears the stack.
* Stacked toasts older than `stackMs` go away.
* A message shown for less than `stackMinShown` is not stacked, because the steps of a flow replace
  each other quickly.
* A notice of a CAD view that another one replaces is not stacked (`State.cadNotice`): choices are
  made one after the other beside the drawing, which the toasts would cover. -/
def noteMessage (s : State) : State :=
  let st := s.toastStack.filter fun (_, t0) => s.nowMs < t0 + stackMs
  if s.message == s.toastSeen then
    (if st.size == s.toastStack.size then s else { s with toastStack := st }) else
  if s.message.isEmpty then { s with toastStack := #[], toastSeen := "" } else
  let ofCad := s.toastSeenCad && s.message == s.cadNotice
  let st := if s.toastSeen.isEmpty || s.nowMs < s.toastSeenAt + stackMinShown || ofCad ||
      State.quotesCadResult s.toastSeen || s.toastSeen.startsWith Comparator.passWords then
    st else st.push (s.toastSeen, s.nowMs)
  { s with toastStack := st.extract (st.size - min st.size stackMax) st.size,
           toastSeen := s.message, toastSeenAt := s.nowMs
           toastSeenCad := s.message == s.cadNotice }

/-- True if at least one stacked toast is expired at `now`. Then the shell draws one frame. -/
def toastExpired (s : State) (now : Nat) : Bool := s.toastStack.any fun (_, t0) =>
    now ≥ t0 + stackMs

/-- A left press on the close button of a toast closes it. For the current toast, this clears the
message, and the stack stays. The press is used. -/
def toastEvents (s : State) (ms : Array Ideil.Term.Mouse) : State × Array Ideil.Term.Mouse :=
  ms.foldl (init := (s, #[])) fun (s, out) m =>
    match m.pt with
    | some (x, y) =>
      if m.kind != .press || m.button != .left then (s, out.push m) else
      match ((toasts s).find? fun t => (closeBox t.box).contains x y).map (·.stack?) with
      | some none => ({ s with message := "", toastSeen := "" }, out)
      | some (some i) => ({ s with toastStack := s.toastStack.eraseIdx! i }, out)
      | none => (s, out.push m)
    | none => (s, out.push m)

/-- The named targets in points: `dialog`, `dialog.button:<label>` for each button, and `toast` and
`toast.close` for each toast (`:<i>` after a stacked toast). -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) := Id.run do
  let mut out := #[]
  if let some G := geo? s l then
    out := out.push ("dialog", G.box)
    for (i, r) in G.buttons do
      out := out.push
        (s!"dialog.button:{(G.d.buttons[i]!).1.map fun c => if c == ' ' then '_' else c}", r)
  for t in toasts s l do
    let k := match t.stack? with | none => "" | some i => s!":{i}"
    out := out.push (s!"toast{k}", t.box)
    out := out.push (s!"toast.close{k}", closeBox t.box)
  return out

end Ideil.UI.PxDialog
