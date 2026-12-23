/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadScene
import LeanTests.Support.Check
import LeanTests.Support.Permits

/-!
# From a face to the text that made it, through the CAD worker

Run by the lane `cadlinks` of `tests/engine/run.sh` (`ideil-engine-test --cad-links FOLDER`). Each
document is written into the folder, opened as the CAD view opens it (`Session.openFor`), and its
scene and links are asked of a worker. A check then does what a user does: a *click* is a line of
sight whose first triangle names a face, and what is compared is the text that the links lead to; a
*cursor* is a place in the text, and what is compared is how many faces the piece under it made.

* a plate with two bores, in a definition that `#cad` only names;
* the same with a helper `bore x`, with bores from a list under a binder, and as fields of a
  structure;
* a filleted block: its planes come from the block, its round from the call;
* two blocks that share a plane, and a cutter whose end is flush with a face, which made none of it;
* a definition by recursion, and a `do` block;
* a solid placed after it was made;
* CRLF line endings and characters outside ASCII before the term;
* a solid that looks at its own recipe, a term past the cap, a scene of another version and a wrong
  hash: refused.
-/

namespace LeanTests.CadLinks

open Ideil.Engine Ideil.Engine.Protocol Ideil.Project.CadWorker LeanTests.Support

/-- Three numbers. -/
abbrev V := Float × Float × Float

/-- What a click must lead to. -/
structure Click where
  /-- A point on the line of sight. -/
  eye : V
  /-- Its direction. -/
  way : V
  /-- The texts of the pieces that made the face. -/
  made : List String
  /-- Texts that must stand among the pieces after those, in this order. -/
  through : List String := []

/-- What a cursor must light. -/
structure Cursor where
  /-- The text before the cursor, up to its first place in the document. -/
  before : String
  /-- How many faces the innermost piece there made. -/
  faces : Nat

/-- A document with the solid of its first `#cad`, its clicks and its cursors. -/
structure Case where
  /-- What the document shows. -/
  name : String
  /-- The document after its header. -/
  text : String
  /-- The clicks. -/
  clicks : List Click := []
  /-- The cursors. -/
  cursors : List Cursor := []
  /-- The words of the refusal, when no links are expected. -/
  refused? : Option String := none
  /-- Whether the document has CRLF line endings. -/
  crlf : Bool := false

/-- The first line of each document. -/
def header : String := "import CadView\nopen LeanKernel Solid\n"

/-- The documents. -/
def cases : List Case := [
  { name := "a plate that #cad names"
    text := "def plate : Solid :=\n  cuts (block (vec 0 0 0) (vec 4 2 1))\n    \
      [cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4), cylinder (vec 3 1 (-1)) (vec 3 1 2) (1 / 4)]\n\
      #cad plate\n"
    clicks := [
      ⟨(2, 1, 9), (0, 0, -1), ["block (vec 0 0 0) (vec 4 2 1)"], ["plate"]⟩,
      ⟨(1, 1, 0.5), (1, 0, 0), ["cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)"], ["plate"]⟩,
      ⟨(3, 1, 0.5), (0, 1, 0), ["cylinder (vec 3 1 (-1)) (vec 3 1 2) (1 / 4)"], ["plate"]⟩]
    cursors := [⟨"[cylinder (vec 1", 1⟩, ⟨"cuts (block", 6⟩] },
  { name := "a helper with a parameter"
    text := "def bore (x : Surd) : Solid := cylinder (vec x 1 (-1)) (vec x 1 2) (1 / 4)\n\
      #cad block (vec 0 0 0) (vec 4 2 1) \\ (bore 1 ∪ bore 3)\n"
    clicks := [
      ⟨(1, 1, 0.5), (1, 0, 0), ["cylinder (vec x 1 (-1)) (vec x 1 2) (1 / 4)"], ["bore 1"]⟩,
      ⟨(3, 1, 0.5), (1, 0, 0), ["cylinder (vec x 1 (-1)) (vec x 1 2) (1 / 4)"], ["bore 3"]⟩]
    cursors := [⟨":= cylinder", 2⟩] },
  { name := "bores from a list, under a binder"
    text := "#cad cuts (block (vec 0 0 0) (vec 4 2 1))\n  \
      ([1, 3].map fun x => cylinder (vec x 1 (-1)) (vec x 1 2) (1 / 4))\n"
    clicks := [
      ⟨(1, 1, 0.5), (1, 0, 0), ["cylinder (vec x 1 (-1)) (vec x 1 2) (1 / 4)"], []⟩,
      ⟨(9, 1, 0.5), (-1, 0, 0), ["block (vec 0 0 0) (vec 4 2 1)"], []⟩]
    cursors := [⟨"fun x => cylinder", 2⟩] },
  { name := "a structure of parts"
    text := "structure Part where\n  outer : Solid\n  holes : List Solid\n\
      def Part.solid (p : Part) : Solid := cuts p.outer p.holes\n\
      def lid : Part where\n  outer := block (vec 0 0 0) (vec 4 2 1)\n  \
      holes := [cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)]\n#cad lid.solid\n"
    clicks := [
      ⟨(1, 1, 0.5), (1, 0, 0), ["cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)"],
        ["p.holes", "lid.solid"]⟩,
      ⟨(3, 1, 9), (0, 0, -1), ["block (vec 0 0 0) (vec 4 2 1)"], ["p.outer", "lid.solid"]⟩] },
  { name := "a filleted block"
    text := "#cad filleted (block (vec 0 0 0) (vec 4 2 1)) \
      (fun p => p.x == 0 && p.y == 0) (1 / 2)\n"
    clicks := [
      ⟨(2, 1, 9), (0, 0, -1), ["block (vec 0 0 0) (vec 4 2 1)"], []⟩,
      ⟨(-1, -1, 0.5), (1, 1, 0),
        ["filleted (block (vec 0 0 0) (vec 4 2 1)) (fun p => p.x == 0 && p.y == 0) (1 / 2)"], []⟩]
    cursors := [⟨"filleted (block", 6⟩, ⟨"#cad fill", 1⟩] },
  { name := "a shared plane and a flush cutter"
    text := "#cad (block (vec 0 0 0) (vec 1 1 1) ∪ block (vec 2 0 0) (vec 5 3 1)) \\\n  \
      cylinder (vec 4 2 (-1)) (vec 4 2 1) (1 / 4)\n"
    clicks := [
      ⟨(0.5, 0.4, 9), (0, 0, -1),
        ["block (vec 0 0 0) (vec 1 1 1)", "block (vec 2 0 0) (vec 5 3 1)"], []⟩,
      ⟨(4, 2, 0.5), (1, 0, 0), ["cylinder (vec 4 2 (-1)) (vec 4 2 1) (1 / 4)"], []⟩] },
  { name := "a recursion"
    text := "def row : Nat → Solid\n  | 0 => block (vec 0 0 0) (vec 1 1 1)\n  \
      | n + 1 => row n ∪ block (vec (Surd.ofRat (3 * n + 3)) 0 0) \
      (vec (Surd.ofRat (3 * n + 4)) 2 1)\n\
      #cad row 2\n"
    clicks := [⟨(0.5, 9, 0.5), (0, -1, 0), ["block (vec 0 0 0) (vec 1 1 1)"], ["row 2"]⟩,
      ⟨(6.5, 9, 0.5), (0, -1, 0),
        ["block (vec (Surd.ofRat (3 * n + 3)) 0 0) (vec (Surd.ofRat (3 * n + 4)) 2 1)"],
        ["row 2"]⟩] },
  { name := "a do block, and a placement"
    text := "#cad do\n  let b := block (vec 0 0 0) (vec 1 1 1)\n  \
      let r ← filleted b (fun p => p.x == 0 && p.y == 0) (1 / 2)\n  \
      let m ← r.moved (vec 5 0 0)\n  return m\n"
    clicks := [⟨(5.7, 0.7, 9), (0, 0, -1), ["block (vec 0 0 0) (vec 1 1 1)"],
        ["r.moved (vec 5 0 0)"]⟩,
      ⟨(4, -1, 0.5), (1, 1, 0), ["filleted b (fun p => p.x == 0 && p.y == 0) (1 / 2)"],
        ["r.moved (vec 5 0 0)"]⟩] },
  { name := "CRLF and characters outside ASCII"
    text := "/- 𝔸∀\n-/ def é : Solid := /- 𝔸 -/ block (vec 0 0 0) (vec 1 1 1)\n/- ∀𝔸 -/ #cad é\n"
    crlf := true
    clicks := [⟨(0.5, 0.4, 9), (0, 0, -1), ["block (vec 0 0 0) (vec 1 1 1)"], ["é"]⟩] },
  { name := "a solid that looks at its own recipe"
    text := "def peek (s : Solid) : Solid := match s with\n  | .prim .. => s\n  \
      | _ => block (vec 0 0 0) (vec 3 3 3)\n#cad peek (block (vec 0 0 0) (vec 1 1 1))\n"
    refused? := some "looks at its own recipe" },
  { name := "a term past the cap"
    text := "def many : List Solid := [" ++
      ", ".intercalate (List.replicate 1500 "ball (vec 9 9 9) 1") ++
      "]\n#cad (many.take 1).foldl (· ∪ ·) (block (vec 0 0 0) (vec 1 1 1))\n"
    refused? := some "too long to follow" }]

/-- The text of the range `r` in `lines`, without carriage returns. -/
def textOf (lines : Array String) (r : Range) : String :=
  let cut := fun (s : String) (a b : Nat) => String.ofList ((s.toList.drop a).take (b - a))
  let line := fun (i : Nat) => lines.getD i ""
  if r.start.line == r.stop.line then cut (line r.start.line) r.start.col r.stop.col
  else "\n".intercalate <| [cut (line r.start.line) r.start.col (line r.start.line).length] ++
    (List.range (r.stop.line - r.start.line - 1)).map (fun i => line (r.start.line + 1 + i)) ++
    [cut (line r.stop.line) 0 r.stop.col]

/-- The place in `sc.faces` of the first face on the line from `o` along `d`. -/
def faceAt? (sc : CadView.Scene) (o d : V) : Option Nat := Id.run do
  let sub := fun (a b : V) => (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
  let dot := fun (a b : V) => a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
  let cross := fun (a b : V) =>
    (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
  let at_ := fun (i : UInt32) =>
    let k := 6 * i.toNat
    (sc.vertices.get! k, sc.vertices.get! (k + 1), sc.vertices.get! (k + 2))
  let mut best : Option (Float × Nat) := none
  for h : f in [0:sc.faces.size] do
    let t := sc.faces[f].triangles
    for k in [0:t.size / 3] do
      let (a, b, c) := (at_ t[3 * k]!, at_ t[3 * k + 1]!, at_ t[3 * k + 2]!)
      let (e, g) := (sub b a, sub c a)
      let p := cross d g
      let det := dot e p
      if det.abs < 1e-12 then continue
      let s := sub o a
      let u := dot s p / det
      let q := cross s e
      let v := dot d q / det
      let w := dot g q / det
      if u < 0 || v < 0 || u + v > 1 || w <= 0 then continue
      if best.all (w < ·.1) then best := some (w, f)
  return best.map (·.2)

/-- The innermost piece of `l` in the document at `p`. -/
def pieceAt? (l : CadLinks) (p : Pos) : Option Nat :=
  let le := fun (a b : Pos) => compare a b != .gt
  let rangeAt := fun (i : Nat) =>
    (l.parts[i]?.filter (·.module?.isNone)).bind (·.range?)
  (List.range l.parts.size).foldl (init := none) fun best i =>
    match rangeAt i with
    | none => best
    | some r =>
      if !(le r.start p && le p r.stop) then best else
      match best.bind rangeAt with
      | some b => if le b.start r.start && le r.stop b.stop then some i else best
      | none => some i

/-- True if `want` stands in `have_`, in its order. -/
def inOrder : (want have_ : List String) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, h :: hs => if w == h then inOrder ws hs else inOrder (w :: ws) hs

/-- Runs one case in the folder `dir`. -/
def runCase (check : String → Bool → String → IO Unit) (dir : System.FilePath) (i : Nat)
    (c : Case) : IO Unit := do
  let lf := header ++ c.text
  let text := if c.crlf then lf.replace "\n" "\r\n" else lf
  let file := dir / s!"Case{i}.lean"
  IO.FS.writeFile file text
  let s ← Session.openFor file 0 text none fun _ => LeanTests.Support.permit .engine
  let named := fun (what : String) => s!"cadlinks: {c.name}: {what}"
  try
    let .ok (_, solids) ← s.solids | check (named "the solids are listed") false ""
    let some solid := solids[0]? | check (named "the solid is listed") false ""
    let a ← match ← s.fetch (.scene solid.decl sceneDivisions) with
      | .ok a => pure a
      | .error e => check (named "a scene") false e; return
    let .scene _ .. := a.kind | return
    let .ok sc := a.scene | check (named "the scene decodes") false ""
    let t0 ← IO.monoMsNow
    let got ← s.links solid.decl a.sha256
    let ms := (← IO.monoMsNow) - t0
    if let some words := c.refused? then
      match got with
      | .ok _ => check (named "refused") false "links came"
      | .error e => check (named "refused") ((e.splitOn words).length > 1) e
      return
    let l ← match got with
      | .ok l => pure l
      | .error e => check (named "links") false e; return
    IO.println s!"{c.name}: links in {ms} ms, {l.parts.size} pieces, {l.faces.size} faces"
    check (named "one list for each face") (l.faces.size == sc.faces.size)
      s!"{l.faces.size} and {sc.faces.size}"
    let lines := (lf.splitOn "\n").toArray
    let words := fun (i : Nat) => match l.parts[i]?.bind (·.range?) with
      | some r => textOf lines r
      | none => "?"
    for (k, n) in c.clicks.zipIdx do
      let some f := faceAt? sc k.eye k.way | check (named s!"click {n} meets a face") false ""
      let pieces := (l.faces.getD f #[]).toList.map words
      let made := l.made.getD f 0
      let same := made == k.made.length && (k.made.all (pieces.take made).contains)
      check (named s!"click {n} leads to the text that made the face") same
        s!"face {f}, made by {made} of {pieces}"
      check (named s!"click {n}: the calls on the way") (inOrder k.through (pieces.drop made))
        s!"{pieces}"
    for (k, n) in c.cursors.zipIdx do
      let head := ((lf.splitOn k.before).head!) ++ k.before
      let ls := head.splitOn "\n"
      let p : Pos := ⟨ls.length - 1, (ls.getLast!).length⟩
      let some i := pieceAt? l p | check (named s!"cursor {n} is in a piece") false ""
      let count := (Array.range l.faces.size).foldl (init := 0) fun m f =>
        if ((l.faces.getD f #[]).extract 0 (l.made.getD f 0)).contains i then m + 1 else m
      check (named s!"cursor {n} lights the faces of its piece") (count == k.faces)
        s!"{words i}: {count} faces"
    if i == 0 then
      -- links of another scene, and of the text before an edit
      let other := String.ofList (a.sha256.toList.map fun c => if c == '0' then '1' else '0')
      for (h, what) in [(other, "a wrong hash"), ("", "no hash")] do
        match ← s.links solid.decl h with
        | .ok _ => check (named s!"{what} is refused") false "links came"
        | .error _ => check (named s!"{what} is refused") true ""
      s.update 1 (text.replace "(vec 4 2 1)" "(vec 5 2 1)") none
      match ← s.links solid.decl a.sha256 with
      | .ok _ => check (named "the scene before an edit is refused") false "links came"
      | .error _ => check (named "the scene before an edit is refused") true ""
  finally s.close

/-- The places in the text after an edit that moves them: the commands before the edit are kept from
the text before it. A choice for a loft is made twice in one session, and the faces of a solid lead
to their source after an edit above it. -/
def afterEdit (check : String → Bool → String → IO Unit) (dir : System.FilePath) : IO Unit := do
  let file := dir / "Kept.lean"
  let text (args : String) (more : String) : String :=
    "import CadView\nopen LeanKernel\n\n\
      def two : List Loft.Outline := [.square 40 0, .square 20 40]\n\
      " ++ more ++ s!"def post : Res Loft := Loft.through two{args}\n\n#cad post\n\
      #cad Solid.block (vec 0 0 0) (vec 1 2 3)\n"
  IO.FS.writeFile file (text "" "")
  let s ← Session.openFor file 0 (text "" "") none fun _ => LeanTests.Support.permit .engine
  try
    let steps : List (String × String × String × String) := [
      ("skin.straight", "", "", " (skin := .straight)"),
      ("skin.smooth", " (skin := .straight)", "", ""),
      ("matching.byDirection", "", "-- a line ∀ more\n\n", " (matching := .byDirection)"),
      ("below.square", " (matching := .byDirection)", "",
        " (matching := .byDirection) (below := .square)")]
    for ((id, args, more, new), i) in steps.zipIdx do
      let now := text args more
      s.update (i + 1) now none
      match ← s.solids with
      | .error e => check s!"cadlinks: after an edit: {id}: the solids" false e
      | .ok (_, solids) =>
        match ← s.loft (solids[0]!).decl with
        | .error e => check s!"cadlinks: after an edit: {id}: the kinds of a loft" false e
        | .ok l =>
          let c? := l.choices.find? (·.id == id)
          let line := ((now.splitOn "\n").toArray)[l.range.start.line]?.getD ""
          let made := (line.take l.range.start.col).toString ++ (c?.map (·.newText)).getD "" ++
            (line.drop l.range.stop.col).toString
          check s!"cadlinks: after an edit: the call that {id} rewrites"
            (made == s!"def post : Res Loft := Loft.through two{new}") made
        -- the block beside it
        match ← s.fetch (.scene (solids[1]!).decl 100) with
        | .error e => check s!"cadlinks: after an edit: {id}: a scene" false e
        | .ok a =>
          let l ← s.links (solids[1]!).decl a.sha256
          s.release a
          let lines := (now.splitOn "\n").toArray
          let texts : Array String := match l with
            | .ok l => l.parts.filterMap fun (p : CadLinkPart) => p.range?.map (textIn lines)
            | .error e => #[e]
          check s!"cadlinks: after an edit: {id}: the source of a block"
            (texts.contains "Solid.block (vec 0 0 0) (vec 1 2 3)") s!"{texts}"
  finally s.close

/-- Runs every case in the folder `dir` and prints the counts; `0` when all pass. -/
def main (dir : System.FilePath) : IO UInt32 := do
  let r ← IO.mkRef ({} : Result)
  let check := fun name ok detail => count r name ok fun _ => s!"FAIL {name} ({detail})"
  for (c, i) in cases.zipIdx do
    try runCase check dir i c
    catch e => check s!"cadlinks: {c.name}: no exception" false (toString e)
  try afterEdit check dir
  catch e => check "cadlinks: after an edit: no exception" false (toString e)
  let r ← r.get
  IO.println s!"cadlinks: {r.passed} passed, {r.failed} failed"
  return if r.failed == 0 then 0 else 1

end LeanTests.CadLinks
