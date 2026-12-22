/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Groups
import Ideil.UI.FileTree
import Ideil.UI.Panel

/-!
# Problems rows and the outline's empty text

Lists derived from the open documents for the panel and the side bar:

* the rows of the Problems tab (`problems`, `problemLabel`, `invisibleMessage`). These are the
  diagnostics of each open document and its bidirectional or invisible characters, then the build
  entries about files that are not open;
* `outlineEmptyText`, what the OUTLINE section says when the active tab has no symbols.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-! ### The Problems tab's rows -/

/-- A document's name in the Problems tab: relative to the workspace root when
it is inside it, else the file name of an absolute path. -/
def problemLabel (s : State) (p : System.FilePath) : String :=
  let root := s.tree.root
  let abs := Path.absOf p s.tree.cwd
  if !root.toString.isEmpty && Path.isStrictlyUnder abs root then Path.relToOr abs root
  else if p.toString.startsWith "/" then p.fileName.getD p.toString else p.toString

/-- The Problems message of a tab that holds bidirectional or invisible characters. -/
def invisibleMessage (f : Ideil.Core.Invisible.Found) : String :=
  let what := if f.count == 1 then "1 bidirectional or invisible Unicode character"
    else s!"{f.count} bidirectional or invisible Unicode characters"
  s!"{what} (first: {Ideil.Core.Invisible.describe f.first}): the text may read differently \
    from what Lean reads"

/-- Problems: the diagnostics of each open document, in tab order, as IDEiL shows them
(`shownDiags`). A document can hold bidirectional or invisible characters (as of the last
`prepareFrame`). Then there is also one warning at the first of them, by position. Then come the
build entries about files that are not open. -/
def problems (s : State) : Array Problem := Id.run do
  let mut out : Array Problem := #[]
  -- both groups' tabs
  for d in s.allDocs do
    let label := s.problemLabel d.doc.path
    let mut rows : Array Problem := (s.shownDiags d).map fun x =>
      { severity := x.severity, path := d.doc.path, label, pos := x.start, message := x.message }
    if d.kind == .text then
      if let some f := d.invisible.found then
        rows := rows.push { severity := .warning, path := d.doc.path, label,
                            pos := ⟨f.line, f.col⟩, message := invisibleMessage f }
    out := out ++ rows.qsort fun a b => decide (a.pos < b.pos)
  for e in s.build.data.entries do
    let isOpen := if e.file.isEmpty then e.inOpenFile
      else s.allDocs.any (·.doc.path.toString == e.file)
    if isOpen then continue
    let file := (e.label.splitOn ":").headD e.label
    let line := s.build.data.lines.getD e.outLine ""
    -- `error: file:6:8: message` → `message`
    let msg := match line.splitOn (e.label ++ ": ") with
      | _ :: rest@(_ :: _) => (e.label ++ ": ").intercalate rest
      | _ => line
    out := out.push { severity := if e.isError then .error else .warning, path := e.file,
                      label := file, pos := ⟨e.line - 1, e.col⟩, message := msg }
  return out

/-! ### The outline's empty text -/

/-- What the OUTLINE of the sidebar says when the tab has no symbols:

* nothing on a tab that is not text (web page, Welcome, theme editor, diff, image), because such a
  tab has no outline;
* `(symbols unavailable)` only before the first outline of a text tab (no engine request);
* else `(no symbols)` / `(no symbols yet)`. -/
def outlineEmptyText (s : State) : Option String :=
  if !(s.cur.kind matches .text) then none else
  let noEngine := s.readOnly || s.engineLabel.startsWith "engine: off"
  let computed := s.cur.symbolsGot.isSome || s.cur.symbolsSynAt.isSome
  some (if noEngine && !computed then "   (symbols unavailable)"
    -- computed, none found; or no engine to ask for more
    else if !s.cur.lang.hasEngine || noEngine then "   (no symbols)"
    else "   (no symbols yet)")

end State

end Ideil.UI
