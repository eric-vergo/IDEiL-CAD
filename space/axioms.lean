/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Lean.Util.Diff
import CadView.Cad.Shown
import GalleryPage.Entry
import SpacePage.Entry

/-!
# The check of the compiled libraries

Run by `scripts/space.sh gate` once the libraries are built, as `lake env lean --run axioms.lean` in
this folder. The manual has two pages from this package: "Workspace is R^3", with the theorems of
`Holds` (`SpacePage.sections`), and "Parts and Their Theorems", with those of the files `Gallery`
(`GalleryPage.sections`). The check fails when

* a declaration of these libraries or of `SpaceView` rests on more than Lean's three standard
  axioms;
* a page leaves out a theorem of its library, has one twice, or names what is no theorem of it;
* the statement of a theorem of the second page is about a part whose source is not under its
  heading, or the source of a part in the file of a picture is not that of the library;
* a goal of the first page has a theorem now, for it or against it, so that it is no open goal;
* a goal of leancad's proofs (a proposition of the namespace `LeanKernel.Spec` that no theorem
  proves or refutes) is not on the first page;
* the statements of a page, or a definition that they use, are not those of its record,
  `definitions.txt` or `gallery.txt`;
* the definitions that `#cad` takes the two relations of its claims to have
  (`CadView.Cad.knownMeanings`) are not those of leancad's proofs, or the modules of Mathlib that it
  takes as they were built (`CadView.Cad.knownMathlib`) are not those behind `SpaceView`;
* a theorem has no mark in `marks.tsv` from each of the two checkers, or one for another proof.

A record holds each statement as Lean prints it, and the name and a digest of each definition behind
it: those of leancad's proofs, of its examples and of this package, and the data types of leancad's
kernel and of the library of sketches. The functions of these two are in it by name only, because
the theorems are about whatever they compute. A definition of Lean or Mathlib is not in it.
A definition with another digest is to be read before `record` writes the file again: a statement
keeps its words when a definition under it changes, and can say less.

`lake env lean --run axioms.lean record` writes the records and the chapters
`manual/Manual/SpaceTheorems.lean` and `manual/Manual/GalleryTheorems.lean` that the pages of the
manual include. `… axioms.lean digests` prints for each theorem that needs marks a digest of its
whole proof, which `scripts/space.sh marks` puts beside the verdicts of the checkers.
-/

open Lean Meta

/-- The three axioms that Lean's own library and Mathlib rest on. -/
def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The libraries that are checked. -/
def ours : Array Name := #[`Holds, `SpacePage, `SpaceView, `Gallery, `GalleryPage]

/-- The checkers whose marks a theorem needs. -/
def checkers : Array String := #["con-leche", "con-ron"]

/-- The first lines of the record of the page `title`. -/
def recordHead (title : String) : String :=
  s!"-- Released under Apache 2.0 license as described in the file LICENSE.\n\
   -- Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)\n\
   -- What the theorems of the page \"{title}\" say, and a digest of each definition\n\
   -- behind them. A definition with another digest is to be read before this file is written\n\
   -- again.\n\
   -- Written by `bash scripts/space.sh record`; the gate fails when it differs.\n"

/-- How the record prints: names in full, and the types of bound variables. -/
def printing : Options :=
  let o := [`pp.fullNames, `pp.funBinderTypes, `pp.piBinderTypes, `pp.deepTerms].foldl
    (·.setBool · true) ({} : Options)
  o.set `pp.maxSteps (1000000 : Nat)

/-- The root of the module of a constant. -/
def rootOf (env : Environment) (c : Name) : Name :=
  ((env.getModuleIdxFor? c).map (env.header.moduleNames[·]!.getRoot)).getD .anonymous

/-- What a constant uses: its type, its value and its constructors. With `proofs` a theorem uses
what its proof does. -/
def uses (c : ConstantInfo) (proofs : Bool) : Array Name :=
  let value? := if c.isTheorem && !proofs then none else c.value? (allowOpaque := true)
  let used := c.type.getUsedConstants ++ (value?.map (·.getUsedConstants)).getD #[]
  match c with
  | .inductInfo i => used ++ i.ctors.toArray
  | _ => used

/-- True for a function of leancad's kernel or of the library of sketches: it computes a part, and a
page names it and does not say what it does. -/
def computes (env : Environment) (c : ConstantInfo) : Bool :=
  c.isDefinition && #[`LeanKernel, `Sketch].contains (rootOf env c.name)

/-- The constants of leancad, of its examples, of the library of sketches and of this package that
`start` uses, itself or through others, and `start`, in the order of their names. Without `proofs`
a proof counts for nothing, and the functions of the kernel and of the library of sketches end the
search: they are found and not entered. -/
def behind (env : Environment) (start : Name) (proofs : Bool) : Array ConstantInfo := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[start]
  let mut found := #[]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    let roots := ours ++ #[`LeanKernel, `Sketch, `Proofs, `Examples]
    if seen.contains n || !roots.contains (rootOf env n) then
      continue
    seen := seen.insert n
    let some c := env.find? n | continue
    if c.isTheorem && !proofs && n != start then continue
    found := found.push c
    if !proofs && computes env c then continue
    todo := todo ++ uses c proofs
  return found.qsort fun a b => a.name.lt b.name

/-- A digest of one constant: its type, and its value unless it is a theorem and `proofs` is not
set. -/
def digest (c : ConstantInfo) (proofs : Bool) : UInt64 :=
  let value? := if c.isTheorem && !proofs then none else c.value? (allowOpaque := true)
  mixHash (hash c.levelParams) (mixHash (hash c.type) (hash value?))

/-- A digest of the constant with everything of leancad, the library of sketches and this package
behind it, proofs too. -/
def wholeDigest (env : Environment) (c : Name) : UInt64 :=
  (behind env c true).foldl (init := 7) fun h c =>
    mixHash h (mixHash (hash c.name) (digest c true))

/-- Runs `x` on the compiled libraries, with no limit on its work. -/
def inMeta {α : Type} (env : Environment) (x : MetaM α) (options := printing) : IO α := do
  let ctx := { fileName := "", fileMap := default, options, maxHeartbeats := 0 }
  return (← x.run'.toIO ctx { env }).1

/-- The type of a constant as Lean prints it, with the namespaces of the page open. -/
def statement (c : ConstantInfo) : MetaM String :=
  withTheReader Core.Context (fun r => { r with openDecls :=
      [`LeanKernel, `MeasureTheory, `Metric, `Set].map (.simple · []) }) do
    return (← ppExpr c.type).pretty (width := 88)

/-- The theorem that proves the goal `g`, or that refutes it, if there is one. -/
def settled (theorems : Array ConstantInfo) (g : Name) : Option Name :=
  let p := Lean.mkConst g
  (theorems.find? fun t => t.type == p || t.type == mkApp (Lean.mkConst ``Not) p).map (·.name)

/-- The chapter of the manual that the page includes. -/
def chapterFile : System.FilePath := "../manual/Manual/SpaceTheorems.lean"

/-- The chapter of the manual that the page about parts includes. -/
def galleryFile : System.FilePath := "../manual/Manual/GalleryTheorems.lean"

/-- A text in lines of at most 96 characters. No line begins with a word such as `3.`, which would
begin a list. -/
def wrapped (s : String) : String :=
  let numeral (w : String) := w.endsWith "." && (w.dropEnd 1).all Char.isDigit
  let (done, last) := (s.splitOn " ").foldl (init := (#[], "")) fun (done, line) w =>
    if line.isEmpty then (done, w)
    else if line.length + w.length < 96 || numeral w then (done, line ++ " " ++ w)
    else (done.push line, w)
  "\n".intercalate (done.push last).toList

/-- The words `ws` in lines of at most 100 characters: the first begins with `first`, the others
with `later`. -/
def filled (ws : List String) (first later : String) : List String :=
  let (done, line, _) := ws.foldl (init := (#[], first, true)) fun (done, line, start) w =>
    if start then (done, line ++ w, false)
    else if line.length + w.length < 100 then (done, line ++ " " ++ w, false)
    else (done.push line, later ++ w, false)
  (done.push line).toList

/-- The lines `doc` of a docstring, each paragraph and each item of a list filled anew. -/
def docBroken (doc : List String) : List String := Id.run do
  let mut out : List String := []
  let mut words : List String := []
  let mut first := ""
  let mut later := ""
  for l in doc ++ [""] do
    let ws := (l.splitOn " ").filter (!·.isEmpty)
    if ws.isEmpty || ws.head? == some "*" then
      unless words.isEmpty do out := out ++ filled words first later
      words := []
      if ws.isEmpty then out := out ++ [""]
    if words.isEmpty then
      first := (l.takeWhile (· == ' ')).toString
      later := if ws.head? == some "*" then first ++ "  " else first
    words := words ++ ws
  return out.dropLast

/-- The place where the line `cs` of code is broken: the last space before the column 100 that
follows a comma or an operator and is in as few brackets as possible. There is none in a line with
a comment, and none inside a string. -/
def breakAt (cs : List Char) : Option Nat := Id.run do
  let mut best : Option (Nat × Nat) := none
  let mut depth := 0
  let mut quoted := false
  let mut word := ""
  let mut i := 0
  for c in cs.take 101 do
    if c == '"' then quoted := !quoted
    if !quoted then
      if "([{⟨⟪".contains c then depth := depth + 1
      if ")]}⟩⟫".contains c then depth := depth - 1
    if c == ' ' && !quoted then
      if word == "--" then return none
      if (word.endsWith "," || [":=", "do", "∧", "∨", "→", "=", "+", "-"].contains word) &&
          (best.all fun (d, _) => depth ≤ d) then
        best := some (depth, i)
      word := ""
    else word := word.push c
    i := i + 1
  return best.map (·.2)

/-- The line `l` of code in lines of at most 100 characters, where `breakAt` finds a place; the
lines after the first begin with `later`. -/
partial def codeBroken (l later : String) : List String :=
  if l.length ≤ 100 then [l] else
    match breakAt l.toList with
    | none => [l]
    | some i =>
      let rest := later ++ String.ofList (l.toList.drop (i + 1))
      if rest.length < l.length then String.ofList (l.toList.take i) :: codeBroken rest later
      else [l]

/-- The source `s` of a definition with its long lines broken: the paragraphs of a docstring that
has one are filled anew, and the rest of a line of code goes two columns further in. Apart from
spaces and line breaks the text is the same. -/
def linesBroken (s : String) : String := Id.run do
  let mut out : List String := []
  let mut doc : List String := []
  for l in s.splitOn "\n" do
    if !doc.isEmpty || l.trimAscii.startsWith "/--" then
      doc := doc ++ [l]
      if (l.splitOn "-/").length > 1 then
        out := out ++ (if doc.any (·.length > 100) then docBroken doc else doc)
        doc := []
    else out := out ++ codeBroken l ((l.takeWhile (· == ' ')).toString ++ "  ")
  return "\n".intercalate (out ++ doc)

/-- The first lines of a generated chapter with the title `title` and the tag `tag`. -/
def chapterHead (title tag : String) : String :=
  s!"/-\n\
    Released under Apache 2.0 license as described in the file LICENSE.\n\
    Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)\n\
    -/\n\
    import VersoManual\nimport Manual.Meta\n\n\
    -- GENERATED by `bash scripts/space.sh record` from space/. Do not edit: write it again.\n\n\
    open Verso.Genre Manual\nopen IdeilManual\n\n\
    #doc (Manual) \"{title}\" =>\n%%%\n\
    tag := \"{tag}\"\nhtmlSplit := .never\n%%%\n\n"

/-- The chapter of the manual: under each heading the theorems with their marks and the open goals,
`statement` giving the statement of a name as Lean prints it. -/
def chapterOf (page : Array SpacePage.Section) (statement : Name → String) : String := Id.run do
  let theorems := (page.map (·.theorems.size)).sum
  let goals := (page.map (·.goals.size)).sum
  let mut t := chapterHead "The Theorems and the Open Goals" "space-theorems"
  t := t ++ wrapped s!"This list has {theorems} theorems and {goals} open goals. A theorem has the \
    word *Proved*. An open goal has the words *Open goal: not proved*. Each entry shows the \
    statement as Lean prints it." ++ "\n"
  for s in page do
    t := t ++ s!"\n# {s.title}\n"
    for e in s.theorems do
      t := t ++ s!"\n{wrapped s!"*Proved*, accepted by {" and ".intercalate checkers.toList}: \
        `{e.name}`. {e.words}"}\n\n```\n{statement e.name}\n```\n"
    for e in s.goals do
      t := t ++ s!"\n{wrapped s!"*Open goal: not proved*: `{e.name}`. {e.words}"}\n\n\
        ```\n{statement e.name}\n```\n"
  return t

/-- The chapter of the page about parts: under each heading its text, its pictures, the source of
its parts and its theorems with their marks. `statement` gives the statement of a name as Lean
prints it, `source` the source of a part. -/
def galleryOf (page : Array GalleryPage.Section) (statement source : Name → String) : String :=
    Id.run do
  let sourcesOf (names : Array Name) := "\n\n".intercalate
    (names.map fun d => linesBroken (source d)).toList
  let mut t := chapterHead "The Parts and the Theorems" "gallery-theorems"
  t := t ++ wrapped s!"This list has {(page.map (·.theorems.size)).sum} theorems. Each has the \
    word *Proved* and the statement as Lean prints it. The source of a part is the source in its \
    file. This list breaks its long lines." ++ "\n"
  for s in page do
    t := t ++ s!"\n# {s.title}\n"
    let mut list := false
    for p in s.text do
      let item := p.startsWith "* "
      unless item && list do t := t ++ "\n"
      list := item
      t := t ++ (if item then (wrapped p).replace "\n" "\n  " else wrapped p) ++ "\n"
    for h in s.shots do
      t := t ++ s!"\n:::shot {repr h.name} {repr h.alt}\n{wrapped h.caption}\n:::\n"
    unless s.parts.isEmpty do
      t := t ++ s!"\n```\n{sourcesOf s.parts}\n```\n"
    for e in s.theorems do
      let who := " and ".intercalate checkers.toList
      t := t ++ s!"\n{wrapped s!"*Proved*, accepted by {who}: `{e.name}`. {e.words}"}\n"
      unless e.beyond.isEmpty do t := t ++ s!"\n{wrapped s!"*Limits:* {e.beyond}"}\n"
      t := t ++ s!"\n```\n{statement e.name}\n```\n"
    unless s.definitions.isEmpty do
      t := t ++ s!"\nThe statements use these definitions of leancad's proofs:\n\n```\n{
        sourcesOf s.definitions}\n```\n"
  return t

/-- The source of a definition, with its docstring, from the file that its library was built from.
-/
def sourceOf (env : Environment) (c : Name) : IO String := do
  let some i := env.getModuleIdxFor? c | throw <| .userError s!"there is no {c}"
  let module := env.header.moduleNames[i]!
  let some r ← inMeta env (findDeclarationRanges? c)
    | throw <| .userError s!"{c} has no place in a file"
  -- `PACKAGE/.lake/build/lib/lean/A/B.olean` is built from `PACKAGE/A/B.lean`
  let up := module.components.length + 4
  let mut folder ← IO.FS.realPath (← findOLean module)
  for _ in [0:up] do folder := folder.parent.getD "."
  let file := modToFilePath folder module "lean"
  let lines := (← IO.FS.readFile file).splitOn "\n"
  return "\n".intercalate ((lines.drop (r.range.pos.line - 1)).take
    (r.range.endPos.line - r.range.pos.line + 1))

/-- The definitions behind the constants `starts`, by digest, as the lines of a record. -/
def definitionsOf (env : Environment) (starts : Array Name) : String := Id.run do
  let mut all : NameMap ConstantInfo := {}
  for c in starts do
    for d in behind env c false do
      if d.name != c then all := all.insert d.name d
  let mut t := "\n-- The definitions behind them\n\n"
  for d in (all.toList.map (·.2)).toArray.qsort (·.name.toString < ·.name.toString) do
    let n := d.name
    if n.isInternalDetail && !isPrivateName n then continue
    t := t ++ (if !computes env d then s!"{n} {digest d false}\n"
      else if rootOf env n == `Sketch then s!"{n} (the library of sketches)\n"
      else s!"{n} (leancad's kernel)\n")
  return t

/-- Reads the compiled libraries and checks them, or writes the records (`record`) or prints the
digests of the proofs (`digests`). The exit status is 0 when every check passes, 2 for other
arguments. -/
unsafe def main (args : List String) : IO UInt32 := do
  unless args.isEmpty || args == ["record"] || args == ["digests"] do
    IO.println "axioms: the one argument it takes is `record` or `digests`"
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- every file of leancad's proofs, since any of them can settle a goal
  let folder : System.FilePath := ".lake/packages/leancad_proofs/proofs"
  let files := (← (folder / "Proofs").walkDir).filter (·.extension == some "lean")
  let proofs := files.map fun f =>
    ((f.withExtension "").components.drop folder.components.length).foldl Name.str .anonymous
  let env ← importModules (loadExts := true) (opts := {}) <|
    #[{ module := `SpacePage }, { module := `SpaceView }, { module := `GalleryPage.Sections }] ++
      (proofs.qsort Name.lt).map fun n => { module := n }
  let mine := env.constants.fold (init := #[]) fun (l : Array ConstantInfo) n c =>
    if ours.contains (rootOf env n) then l.push c else l
  let holds := (mine.filter fun c => c.isTheorem && c.name.getPrefix == `Holds &&
    !c.name.isInternalDetail).qsort fun a b => a.name.lt b.name
  -- the theorems of the files `Gallery`, each in the namespace of its file
  let gallery := (mine.filter fun c => c.isTheorem && rootOf env c.name == `Gallery &&
    c.name.components.length == 3 && !c.name.isInternalDetail && !isPrivateName c.name).qsort
      fun a b => a.name.lt b.name
  let .ok parts := env.evalConst (Array GalleryPage.Section) {} `GalleryPage.sections
    | IO.println "axioms: GalleryPage.sections is not to be read"; return 1
  let galleryEntries := parts.flatMap (·.theorems)
  let marked := holds ++ gallery
  if args == ["digests"] then
    for c in marked do IO.println s!"{c.name}\t{wholeDigest env c.name}"
    return 0
  let bad ← IO.mkRef false
  let fault (s : String) : IO Unit := do IO.println s!"axioms: {s}"; bad.set true
  -- axioms
  for (n, axs) in ← inMeta env (mine.mapM fun c => return (c.name, ← collectAxioms c.name)) do
    let more := axs.filter (!standard.contains ·)
    unless more.isEmpty do fault s!"{n} rests on {more}"
  -- the page
  let .ok page := env.evalConst (Array SpacePage.Section) {} `SpacePage.sections
    | fault "SpacePage.sections is not to be read"; return 1
  let entries := page.flatMap (·.theorems)
  let goals := page.flatMap (·.goals)
  for c in holds do
    unless (entries.filter (·.name == c.name)).size == 1 do
      fault s!"the page does not list {c.name} once"
  for e in entries do
    unless holds.any (·.name == e.name) do fault s!"{e.name} is no theorem of Holds"
  -- the page about parts
  for c in gallery do
    unless (galleryEntries.filter (·.name == c.name)).size == 1 do
      fault s!"the page about parts does not list {c.name} once"
  for e in galleryEntries do
    unless gallery.any (·.name == e.name) do fault s!"{e.name} is no theorem of Gallery"
  for s in parts do
    for e in s.theorems do
      for d in ((env.find? e.name).map (·.type.getUsedConstants)).getD #[] do
        if #[`Gallery, `Examples].contains (rootOf env d) && !s.parts.contains d then
          fault s!"{e.name} is about {d}, whose source is not under its heading"
        if #[`Proofs, `LongProofs].contains (rootOf env d) &&
            !(GalleryPage.explained.contains d || parts.any (·.definitions.contains d)) then
          fault s!"{e.name} uses the word {d} of leancad's proofs, which the page does not define"
    for h in s.shots do
      let folder : System.FilePath := s!"../tests/gui/docs_{h.name}"
      let there ← folder.pathExists
      let files ← if there then folder.walkDir else pure #[]
      let texts ← (files.filter (·.extension == some "lean")).mapM (IO.FS.readFile ·)
      for d in h.parts do
        let text ← sourceOf env d
        unless texts.any fun t => (t.splitOn text).length > 1 do
          fault s!"no file of {folder} has the source of {d}"
  let theorems := env.constants.fold (init := #[]) fun (l : Array ConstantInfo) n c =>
    if c.isTheorem && (rootOf env n == `Proofs || ours.contains (rootOf env n)) then l.push c else l
  for g in goals do
    unless (env.find? g.name).any fun c => c.isDefinition && c.type == mkSort .zero do
      fault s!"the goal {g.name} is no proposition"
    if let some t := settled theorems g.name then
      fault s!"{g.name} stands as an open goal, and {t} settles it"
  for (n, c) in env.constants.map₁.toList do
    if n.getPrefix == `LeanKernel.Spec && c.isDefinition && c.type == mkSort .zero &&
        (settled theorems n).isNone && !goals.any (·.name == n) then
      fault s!"the open goal {n} is not on the page"
  -- what #cad takes the relations to be
  for (n, d) in CadView.Cad.knownMeanings do
    let now := CadView.Cad.meaningDigest env n
    unless now == some d do
      fault s!"CadView.Cad.knownMeanings has the digest {d} for {n}, and it is {now}"
  let modules := CadView.Cad.modulesDigest (CadView.Cad.mathlibOf env)
  unless modules == CadView.Cad.knownMathlib do
    fault s!"CadView.Cad.knownMathlib is {CadView.Cad.knownMathlib}, and the modules of Mathlib \
      behind SpaceView have the digest {modules}"
  -- the record
  let mut record := recordHead "Workspace is R^3" ++ "\n-- The statements\n"
  let mut rows := #[]
  for c in holds do
    let s ← inMeta env (statement c)
    rows := rows.push (c.name, s)
    record := record ++ s!"\n{c.name} :\n  {s.replace "\n" "\n  "}\n"
  for g in goals do
    if let some c := env.find? g.name then
      let s ← inMeta env do
        return (← ppExpr (← instantiateValueLevelParams c [])).pretty (width := 88)
      rows := rows.push (g.name, s)
  record := record ++ definitionsOf env (holds.map (·.name))
  let mut galleryRecord := recordHead "Parts and Their Theorems" ++ "\n-- The statements\n"
  for c in gallery do
    -- with the type of each number: `0` is a point of the plane in one place and of space in
    -- another
    let s ← inMeta env (statement c) (printing.setBool `pp.numericTypes true)
    rows := rows.push (c.name, s)
    galleryRecord := galleryRecord ++ s!"\n{c.name} :\n  {s.replace "\n" "\n  "}\n"
  galleryRecord := galleryRecord ++ definitionsOf env (gallery.map (·.name))
  -- the marks
  let marks := (← if ← System.FilePath.pathExists "marks.tsv" then IO.FS.lines "marks.tsv"
      else pure #[]) |>.filter (!·.startsWith "#") |>.map (·.splitOn "\t")
  for c in marked do
    let d := toString (wholeDigest env c.name)
    for k in checkers do
      unless marks.any fun m => m.take 4 == [c.name.toString, d, k, "accepts"] do
        fault s!"{c.name} has no mark of {k} for the proof that it has now (scripts/space.sh marks)"
  let said (n : Name) : String := ((rows.find? (·.1 == n)).map (·.2)).getD ""
  let sources ← (parts.flatMap fun s => s.parts ++ s.definitions).mapM fun d =>
    return (d, ← sourceOf env d)
  let files : Array (System.FilePath × String) :=
    #[("definitions.txt", record), (chapterFile, chapterOf page said), ("gallery.txt",
      galleryRecord), (galleryFile, galleryOf parts said fun d =>
        ((sources.find? (·.1 == d)).map (·.2)).getD "")]
  for (d, s) in sources do
    let text (s : String) := s.toList.filter (!·.isWhitespace)
    unless text (linesBroken s) == text s do
      fault s!"the page does not have the text of {d} as it is in its file"
  for (f, s) in files do
    if f.extension == some "lean" then
      for l in s.splitOn "\n" do
        if l.length > 100 then fault s!"{f} has a line of more than 100 characters: {l}"
  if args == ["record"] then
    if ← bad.get then
      IO.println "axioms: the record is not written"
      return 1
    for (f, s) in files do
      IO.FS.writeFile f s
      IO.println s!"axioms: {f} is written"
    return 0
  for (f, s) in files do
    let old ← if ← f.pathExists then IO.FS.readFile f else pure ""
    unless old == s do
      fault s!"{f} is not what the libraries say now (- recorded, + now). Read each definition \
        that differs, then scripts/space.sh record:"
      for (a, l) in Diff.diff (old.splitOn "\n").toArray (s.splitOn "\n").toArray do
        unless a matches .skip do IO.println s!"{a.linePrefix} {l}"
  IO.println s!"axioms: {if ← bad.get then "FAIL" else "PASS"} ({mine.size} declarations, \
    {holds.size + gallery.size} theorems of the pages, {goals.size} open goals)"
  return if ← bad.get then 1 else 0
