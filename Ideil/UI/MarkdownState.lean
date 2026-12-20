/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Infoview
import Ideil.UI.Diff

/-!
# Markdown preview tab state

`EditorDoc.md` of a `DocKind.markdown src` tab. `Ideil/UI/RunMarkdown.lean` fills it. It holds these
values:

* the folded headings;
* the source generation and the text of the last render;
* the debounce deadline;
* the width for which the rows were laid out;
* the rendered logical lines.

The value is small, so `State` can hold it.
-/

namespace Ideil.UI

/-- The state of one Markdown preview tab, `EditorDoc.md`. -/
structure MarkdownView where
  /-- Block indices of the folded headings (`Infoview.Toggle.mdHeading`). -/
  collapsed : Array Nat := #[]
  /-- The source tab's `EditorDoc.editGen` that `text` was taken at. -/
  srcGen : Option Nat := none
  /-- Debounce: render again (from the source tab) at this `nowMs` or later. -/
  dueAt : Option Nat := none
  /-- The width for which the rows were rendered and laid out (the width of the text area). -/
  width : Nat := 0
  /-- The rendered logical lines (`Markdown.render`), before the wrap. -/
  rows : Array Infoview.Line := #[]
  /-- The source text of the last render. It is kept when the source tab closes, so the fold and the
  resize continue to work. -/
  text : String := ""
  /-- The formulas of the text at the last render with the math preview on: the TeX source, and
  `true` for display math. The GUI lays them out (`texWarm`). -/
  math : Array (String × Bool) := #[]
  /-- True if the math preview was on at the last render (a change causes a new render). -/
  mathOn : Bool := false
  /-- The `State.mathGen` of the last render (a newer one causes a new render when there are
  formulas). -/
  mathGen : Nat := 0
  /-- True if the formulas of `math` are laid out in `State.texCache`. `prepareFrame` does this one
  time after each render. -/
  texWarm : Bool := false
  /-- The rows wrapped at `width` (`Infoview.layoutLines rows width`), made one time for each
  render. The frames, the keys and the mouse read them (`RunMarkdown.layoutAt`) when `layFor` is
  `rows`. -/
  built : Infoview.Built := {}
  /-- The rendered lines from which `built` was made (the same object as `rows` after a render). -/
  layFor : Array Infoview.Line := #[]
  /-- The theme of the render (a theme change causes a new render). -/
  theme : Theme := {}
deriving Inhabited

/-- The source file of a Markdown preview tab. -/
def DocKind.markdownSrc? : DocKind → Option System.FilePath
  | .markdown p => some p
  | _ => none

/-- True if the tab is a Markdown preview. -/
def DocKind.isMarkdown (k : DocKind) : Bool := k.markdownSrc?.isSome

/-- True if the tab shows text with a caret: a text file or a diff. The theme editor, the welcome
page, an image, a Markdown preview, a CAD view, a web page and the library have no text caret. -/
def DocKind.hasTextCaret (k : DocKind) : Bool :=
  !(k == .themeEditor || k == .welcome || k.isImage || k.isMarkdown || k.isCad || k.isWeb ||
    k == .library)

end Ideil.UI
