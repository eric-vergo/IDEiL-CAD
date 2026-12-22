/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.Reach.Allow
import LeanTests.Reach.Clocks
import LeanTests.Reach.Plants
import LeanTests.Reach.RecoveryRule
import LeanTests.Reach.Theorems

/-!
# The reach gate

`lake exe ideil-reach` checks, on what the build produced, the rule that `Ideil.Rt.Permit` holds
by type (a folder's code runs only behind a permit) and the two rules beside it (a file is read
through the bounded readers, a folder is walked by the one tree walk). It reads the environment
`lake build` wrote, after elaboration: an `open`, a namespace, guillemets around a name, a
second binding of a C symbol or a function reached through three helpers are all the same
reference to it.

```
lake exe ideil-reach check       the gate: exit 0 when nothing is unlisted or stale, 1 otherwise
                                 (the theorems' check below included)
lake exe ideil-reach theorems    each theorem of proofs/ against the definitions the shipped
                                 programs run (`LeanTests/Reach/Theorems.lean`)
lake exe ideil-reach counts --check
                                 the theorem counts in README.md against the inventory
                                 (`manual/proved-subjects.tsv`) and `theoremsNotRun`; with
                                 `--update`, written again
lake exe ideil-reach list        every finding with its state and one chain of references, the
                                 `@[extern]`, `@[export]` and `@[implemented_by]` declarations
lake exe ideil-reach selftest    the plants: each must be reported, each control must not
lake exe ideil-reach plants      a trust check removed from each start site in turn: each
                                 planted module must fail to compile
lake exe ideil-reach try F.lean  what the gate reports for the declarations of the file F.lean,
                                 compiled against the built tree as if it were part of the product
lake exe ideil-reach c-record    rewrite scripts/c-symbols.txt from the built objects
lake exe ideil-reach clocks      the clock rule on the built test modules
                                 (`LeanTests/Reach/Clocks.lean`); with `--record`, the fourth
                                 column of scripts/clock-allow.txt written first
```

What is checked, what a gate and a listed declaration are, and what the gate cannot see:
`LeanTests/Reach/Rules.lean` (Lean) and `LeanTests/Reach/CObjects.lean` (C and Objective-C). The
lists: `LeanTests/Reach/Allow.lean`.

## Implementation notes

The modules checked are the programs' roots (the `*Main.lean` files at the top and under
`Ideil/` and `IdeilGui/`, plus `cadRoots`) and every module they import, which is what the
programs link. The packages they import (LeAnTeX, PILean) are checked with them, as they are
linked with them. A module that no program imports is not read: its `.olean` is not one that a
gate's build brings up to date (the `IdeilGui` library's root is no default target), and an old
one can import a module whose source is gone (an orphaned `.olean`, still on the search path).
Every program root declares `main`, so each is imported in an environment of its own, in a child
process (`--group`): an imported environment stays mapped until its process ends.
-/

open Lean

namespace LeanTests.Reach

/-- The standalone launcher, measurement process, command and compiler initializer. -/
def cadRoots : Array String :=
  #["CadEntry.lean", "cadview/MeasureMain.lean", "cadview/CadView.lean", "cadview/CadStartup.lean"]

/-- The package and the file relative to the package for each root. -/
def packageFile (f : String) : System.FilePath × String :=
  if f.startsWith "cadview/" then ("cadview", (f.drop 8).toString) else (".", f)

/-- Check each program and each compiler plugin root in its own environment. -/
def groups : IO (Array (Array String)) := do
  let mut files := (← leanFilesIn "Ideil") ++ (← leanFilesIn "IdeilGui")
  for e in ← System.FilePath.readDir "." do
    if e.fileName.endsWith ".lean" && e.fileName != "lakefile.lean" then
      files := files.push e.fileName
  let isRoot := fun (f : String) => f.endsWith "Main.lean"
  return (files.filter isRoot ++ cadRoots).map (#[·])

/-- The source files without an `.olean`. Whether an `.olean` is current is Lake's to say: the
gates build every target before they run this. -/
def unbuilt (files : Array String) : IO (Array String) :=
  files.filterM fun f => do
    let (pkg, rel) := packageFile f
    return !(← ((pkg / ".lake/build/lib/lean" / rel).withExtension "olean").pathExists)

/-- A declaration with a compiler attribute, as the inventory lists it. -/
structure Attr where
  /-- `X` an `@[extern]`, `E` an `@[export]`, `I` an `@[implemented_by]`, `A` an axiom, `S` a
  declaration that returns a `Permit` and is unsafe, opaque, bound to C or replaced when
  compiled (the value says how). -/
  tag : String
  /-- The declaring module. -/
  module : Name
  /-- The declaration. -/
  decl : Name
  /-- The symbol or the implementing declaration (empty for an axiom). -/
  value : String

/-- The compiler attributes of every declaration of `w` outside the toolchain. -/
def attrsOf (w : World) : Array Attr := Id.run do
  let mut out := #[]
  for (n, ci) in w.env.constants.map₁ do
    unless w.isSubject n do continue
    let m := w.moduleOf n
    let u := (privateToUserName n).eraseMacroScopes
    if let some s := w.externOf n then out := out.push ⟨"X", m, u, s⟩
    if let some s := w.exports[n]? then out := out.push ⟨"E", m, u, s.toString⟩
    if let some s := w.implBy[n]? then
      out := out.push ⟨"I", m, u, (privateToUserName s).toString⟩
    if ci matches .axiomInfo _ then out := out.push ⟨"A", m, u, ""⟩
    -- a permit that no Lean code builds: the result type names `Permit` and the declaration is
    -- unsafe, opaque, bound to C or replaced by another function when compiled
    let made := ci.type.getForallBody.getUsedConstants.contains `Ideil.Rt.Permit
    let how := if ci.isUnsafe then "unsafe" else if (w.externOf n).isSome then "extern" else
      if w.implBy.contains n then "implemented_by" else
      if ci matches .opaqueInfo _ then "opaque" else ""
    if made && how != "" then out := out.push ⟨"S", m, u, how⟩
  return out

/-- What one environment gave. -/
structure Result where
  /-- The findings of every class. -/
  findings : Array Finding := #[]
  /-- Class name and primitive, for each named primitive the environment does not hold. -/
  missing : Array (String × Name) := #[]
  /-- The compiler attributes. -/
  attrs : Array Attr := #[]
  /-- The recovery rule's lines (`RecoveryRule.lines`). -/
  recovery : Array String := #[]

/-- Analyses the environment `w` against the classes `cs`. -/
def analyse (w : World) (cs : Array Class) : Result := Id.run do
  let users := w.users
  let own := w.owners
  let mut r : Result := { attrs := attrsOf w, recovery := RecoveryRule.lines w users }
  for c in cs do
    let (fs, missing) := findings w users own c
    r := { r with findings := r.findings ++ fs, missing := r.missing ++ missing.map ((c.name, ·)) }
  return r

/-- One result as lines for the parent process (tab-separated). -/
def Result.lines (r : Result) : Array String :=
  r.findings.map (fun f => s!"F\t{f.cls}\t{f.module}\t{f.decl}\t{f.state}\t{f.recursive}\t\
    {" → ".intercalate (f.path.map fun n => (privateToUserName n).toString)}") ++
  r.missing.map (fun (c, n) => s!"M\t{c}\t{n}") ++
  r.attrs.map (fun a => s!"{a.tag}\t{a.module}\t{a.decl}\t{a.value}") ++ r.recovery

/-- A line of `Result.lines`, split. -/
def fields (l : String) : List String := l.splitOn "\t"

/-- Runs this program on one group of files (`--group`) and returns its lines, or the failure. -/
def runGroup (files : Array String) : IO (Except String (Array String)) := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--group"] ++ files }
  if out.exitCode != 0 then return .error s!"{files[0]!}…: exit {out.exitCode}: {out.stderr}"
  return .ok ((out.stdout.splitOn "\n").toArray.filter (· != ""))

/-- The lines of every group (the groups are read side by side), and the problems met. A named
primitive counts as missing only when no group's environment holds it. -/
def allLines : IO (Array String × Array String) := do
  let gs ← groups
  let stale ← unbuilt gs.flatten
  if !stale.isEmpty then
    return (#[], stale.map (s!"{·}: not built (build every target first)"))
  let tasks ← gs.mapM fun g => IO.asTask (runGroup g)
  let mut lines : Std.HashSet String := {}
  let mut miss : Std.HashMap String Nat := {}
  let mut problems := #[]
  for t in tasks do
    match t.get with
    | .ok (.ok ls) =>
      for l in ls do
        if l.startsWith "M\t" then miss := miss.insert l (miss.getD l 0 + 1)
        else lines := lines.insert l
    | .ok (.error e) => problems := problems.push e
    | .error e => problems := problems.push (toString e)
  let out := lines.toArray ++ (miss.toArray.filter (·.2 == gs.size)).map (·.1)
  return (out.qsort (· < ·), problems)

/-- The problems of the merged `lines` against the classes' lists, the extern and export lists
and the symbols the C objects define. -/
def leanProblems (lines : Array String) (cs : Array Class) (cDefined : Std.HashSet String) :
    Array String := Id.run do
  let mut out := #[]
  let where_ := "LeanTests/Reach/Allow.lean"
  let mut found : Std.HashSet (String × String × String) := {}
  let mut externs : Std.HashSet (String × String) := {}
  let mut exports : Std.HashSet (String × String) := {}
  let mut recovery : Std.HashSet (String × String) := {}
  let mut changersSeen : Std.HashSet String := {}
  for l in lines do
    match fields l with
    | ["F", cls, m, d, state, recursive, path] =>
      found := found.insert (cls, m, d)
      let c := cs.find? (·.name == cls)
      let what := (c.map (·.what)).getD cls
      if state == "unlisted" then
        out := out.push s!"{cls}: {m}: {d} {what} and is not named in {where_} ({path})"
      let kind := c.bind fun c => (c.allow.find? fun e =>
        e.module.toString == m && e.decl.toString == d).map (·.kind)
      if kind == some .flat && recursive == "true" then
        out := out.push s!"{cls}: {m}: {d} is listed as flat (a fixed number of steps) but is \
          recursive (partial, a recursion or a loop without a bound)"
    | ["M", cls, n] =>
      out := out.push s!"{cls}: the primitive {n} is in no environment checked (the name is \
        stale: {where_})"
    | ["X", m, d, sym] =>
      externs := externs.insert (d, sym)
      unless cDefined.contains s!"_{sym}" ||
          externAllow.any (fun e => e.1.toString == d && e.2.1 == sym) do
        out := out.push s!"extern: {m}: {d} binds the C symbol `{sym}`, which no object built \
          from c/ defines and {where_} does not list"
    | ["E", m, d, sym] =>
      exports := exports.insert (d, sym)
      unless exportAllow.any (fun e => e.1.toString == d && e.2.1 == sym) do
        out := out.push s!"export: {m}: {d} is exported to C as `{sym}` and {where_} does not \
          list it"
    | ["S", m, d, how] =>
      out := out.push s!"mint: {m}: {d} returns a permit and is {how}: its value is not built \
        by Lean code the gate can follow"
    | ["A", m, d, _] =>
      unless axiomAllow.any (·.1.toString == d) do
        out := out.push s!"axiom: {m}: {d} is an axiom in a module of the product and {where_} \
          does not list it"
    | ["R", m, d, r, c] =>
      recovery := recovery.insert (m, d)
      unless recoveryAllow.any (fun e => e.1.toString == m && e.2.1.toString == d) do
        out := out.push s!"recovery: {m}: {d} refers to {r} and changes a path by itself ({c}): \
          a recovery path is removed, renamed or written only through Recovery.ours? \
          ({where_} lists a declaration whose write is not under the recovery folder)"
    | ["RM", c] => changersSeen := changersSeen.insert c
    | _ => pure ()
  for c in cs do
    for e in c.allow do
      unless found.contains (c.name, e.module.toString, e.decl.toString) do
        out := out.push s!"{c.name}: {e.module}: {e.decl} is named in {where_} but reaches no \
          primitive of the class any more (remove the entry)"
  for (d, sym, _) in externAllow do
    unless externs.contains (d.toString, sym) do
      out := out.push s!"extern: {d} with `{sym}` is named in {where_} but no such binding \
        exists (remove the entry)"
  for (m, d, _) in recoveryAllow do
    unless recovery.contains (m.toString, d.toString) do
      out := out.push s!"recovery: {m}: {d} is named in {where_} but refers to no recovery \
        function and changer any more (remove the entry)"
  unless changersSeen.isEmpty do
    for c in RecoveryRule.changers do
      unless changersSeen.contains c.toString do
        out := out.push s!"recovery: the changer {c} is in no environment checked (the name is \
          stale: LeanTests/Reach/RecoveryRule.lean)"
  for (d, sym, _) in exportAllow do
    unless exports.contains (d.toString, sym) do
      out := out.push s!"export: {d} as `{sym}` is named in {where_} but no such export exists \
        (remove the entry)"
  return out

/-- The record file's lines (no comments). -/
def recordLines : IO (Array String) := do
  unless ← recordFile.pathExists do return #[]
  return ((← IO.FS.readFile recordFile).splitOn "\n").toArray.filter fun l =>
    l != "" && !l.startsWith "#"

/-- The definitions of `manual/proved-subjects.tsv` that some shipped program runs (each root in
a process of its own, `--reached`), and the problems met. -/
def theoremRuns : IO (Std.HashSet String × Array String) := do
  let tasks ← Theorems.productRoots.mapM fun f => IO.asTask do
    IO.Process.output { cmd := (← IO.appPath).toString, args := #["--reached", f] }
  let mut run : Std.HashSet String := {}
  let mut problems := #[]
  for (t, f) in tasks.zip Theorems.productRoots do
    match t.get with
    | .ok out =>
      if out.exitCode != 0 then problems := problems.push s!"theorems: {f}: exit {out.exitCode}: \
        {out.stderr.takeEnd 400}"
      else for l in out.stdout.splitOn "\n" do if !l.isEmpty then run := run.insert l
    | .error e => problems := problems.push s!"theorems: {f}: {e}"
  return (run, problems)

/-- The theorems against the shipped programs (`LeanTests.Reach.Theorems`): prints the table and
returns the problems. -/
def checkTheorems : IO (Array String) := do
  let (run, problems) ← theoremRuns
  if !problems.isEmpty then return problems
  let rows ← Theorems.readRows
  let o := Theorems.compare rows run specificationDefs theoremsNotRun
  for l in o.table do IO.println l
  let c := Theorems.classify rows theoremsNotRun
  if o.problems.isEmpty && o.counts != c then
    return #[s!"theorems: the shipped programs give the counts {repr o.counts}, the inventory and \
      theoremsNotRun give {repr c}"]
  return o.problems

/-- `counts`: the block of counts in `Theorems.countsFile` against the counts that the inventory
and `theoremsNotRun` give (`Theorems.classify`); with `update`, the block is written again. -/
def counts (update : Bool) : IO UInt32 := do
  let c := Theorems.classify (← Theorems.readRows) theoremsNotRun
  let text ← IO.FS.readFile Theorems.countsFile
  let said := s!"{c.all} theorems: {c.product} about what a shipped program runs, {c.notRun} \
    not run, {c.lean} about Lean's own operations or types"
  match Theorems.withBlock text (Theorems.countsBlock c) with
  | none =>
    IO.println s!"ideil-reach: counts FAIL ({Theorems.countsFile} does not have the two marker \
      lines of the block of counts once each, in order)"
    return 1
  | some new =>
    if new == text then
      IO.println s!"ideil-reach: counts PASS ({said})"
      return 0
    if update then
      IO.FS.writeFile Theorems.countsFile new
      IO.println s!"ideil-reach: counts written to {Theorems.countsFile} ({said})"
      return 0
    IO.println s!"ideil-reach: counts FAIL (the block of counts in {Theorems.countsFile} is not \
      the one for {said}: run `lake exe ideil-reach counts --update`)"
    return 1

/-- `check`: prints every problem and the verdict. -/
def check : IO UInt32 := do
  let objs ← Objects.read "."
  let cDefined : Std.HashSet String :=
    objs.objs.foldl (fun s o => o.defines.foldl (·.insert ·) s) {}
  let (lines, readProblems) ← allLines
  let problems := readProblems ++ leanProblems lines classes cDefined ++
    objs.problems (← recordLines) cSites cStrings ++ (← checkTheorems)
  for p in problems do IO.println p
  if !problems.isEmpty then
    IO.println s!"ideil-reach: FAIL ({problems.size} problem(s))"
    return 1
  let count := fun (cls state : String) => (lines.filter fun l =>
    match fields l with
    | "F" :: c :: _ :: _ :: s :: _ => c == cls && s == state
    | _ => false).size
  let per := classes.map fun c =>
    s!"{c.name}: {count c.name "open" + count c.name "sealed"} listed" ++
      (if c.permit then s!", {count c.name "gate"} gates" else "")
  IO.println s!"ideil-reach: PASS ({"; ".intercalate per.toList}; \
    {(lines.filter (·.startsWith "X\t")).size} extern bindings; {objs.objs.size} C objects, \
    {(objs.objs.map (·.imports.size)).foldl (· + ·) 0} imports as recorded)"
  return 0

/-- `list`: the inventory. -/
def list : IO UInt32 := do
  let (lines, problems) ← allLines
  for p in problems do IO.eprintln p
  for l in lines do IO.println l
  return if problems.isEmpty then 0 else 1

/-- `c-record`: rewrites the record from the built objects. -/
def cRecord : IO UInt32 := do
  let objs ← Objects.read "."
  for p in objs.unread do IO.println p
  unless objs.unread.isEmpty do return 1
  IO.FS.writeFile recordFile (recordHeader ++ "\n".intercalate objs.record.toList ++ "\n")
  IO.println s!"ideil-reach: wrote {recordFile} ({objs.record.size} lines, \
    {objs.objs.size} objects)"
  return 0

/-- Compiles `src` (C or Objective-C text) in `dir` as `name` with the tree's flags, and reads
the object under the object name `as`. -/
def compilePlant (sysroot dir : System.FilePath) (name src as : String) (objc : Bool) :
    IO (Except String CObject) := do
  let file := dir / name
  IO.FS.writeFile file src
  let obj := file.withExtension "o"
  let args := #["-O2", "-fPIC", "-c", "-I", (sysroot / "include").toString, file.toString, "-o",
    obj.toString] ++ (if objc then #["-fobjc-arc"] else #[])
  match ← toolOutput "/usr/bin/cc" args with
  | .error e => return .error e
  | .ok _ => readObject obj as

/-- `selftest`: every plant of `Plants.lean` is reported and no control is. -/
def selftest : IO UInt32 := do
  let sysroot ← findSysroot
  let mut ok := true
  let dir ← IO.FS.createTempDir
  try
    -- the Lean plants, compiled against the built tree
    IO.FS.writeFile (dir / "ReachPlants.lean") Plants.lean
    let path := ":".intercalate ((← searchPathRef.get).map (·.toString))
    let out ← IO.Process.output {
      cmd := (sysroot / "bin" / "lean").toString
      args := #[s!"--root={dir}", "-o", (dir / "ReachPlants.olean").toString,
        (dir / "ReachPlants.lean").toString]
      env := #[("LEAN_PATH", some path)] }
    if out.exitCode != 0 then
      IO.println s!"  selftest: the plants do not compile:\n{out.stdout}{out.stderr}"
      return 1
    searchPathRef.modify (dir :: ·)
    let w ← World.load sysroot #[`ReachPlants]
    let cs := classes.map fun c =>
      { c with allow := c.allow ++ (Plants.allow.filter (·.1 == c.name)).map (·.2) }
    let problems := leanProblems (analyse w cs).lines cs {}
    for (tag, name) in Plants.expected do
      unless problems.any (·.startsWith s!"{tag}: ReachPlants: {name} ") do
        IO.println s!"  selftest: the plant {name} ({tag}) passed"
        ok := false
    for name in Plants.controls do
      if problems.any fun p => (p.splitOn s!": ReachPlants: {name} ").length > 1 then
        IO.println s!"  selftest: the control {name} was reported: \
          {problems.filter fun p => (p.splitOn s!": ReachPlants: {name} ").length > 1}"
        ok := false
    -- the theorems' comparison: a theorem about what runs passes, one about a definition no
    -- program runs is reported unless listed, a specification definition passes, stale entries
    -- are reported
    let rows : Array Theorems.Row := #[{ thm := "T.runs", subjects := #["A.run", "A.spec"] },
      { thm := "T.dead", subjects := #["A.dead"] }, { thm := "T.kept", subjects := #["A.dead"] }]
    let run : Std.HashSet String := ({} : Std.HashSet String).insert "A.run"
    let o := Theorems.compare rows run #[("A.spec", "s"), ("A.unused", "u")]
      #[("T.kept", "k"), ("T.runs", "r"), ("T.gone", "g")]
    let says (w : String) := o.problems.any fun p => (p.splitOn w).length > 1
    unless says "T.dead is about" && says "T.runs is listed" && says "T.gone is listed" &&
        says "A.unused is listed" && !says "T.kept" && o.problems.size == 4 do
      IO.println s!"  selftest: the theorems' comparison said {o.problems}"
      ok := false
    -- the counts: a theorem about no IDEiL definition is Lean's, one listed as not run is not
    -- run, the rest are about what runs; the comparison counts the same when it passes; a
    -- theorem about no IDEiL definition that is listed is reported
    let rows2 : Array Theorems.Row := #[{ thm := "T.runs", subjects := #["A.run", "A.spec"] },
      { thm := "T.kept", subjects := #["A.dead"] }, { thm := "T.lean", subjects := #[] }]
    let c := Theorems.classify rows2 #[("T.kept", "k")]
    let o2 := Theorems.compare rows2 run #[("A.spec", "s")] #[("T.kept", "k")]
    let o3 := Theorems.compare rows2 run #[("A.spec", "s")] #[("T.kept", "k"), ("T.lean", "l")]
    unless c == { all := 3, product := 1, notRun := 1, lean := 1 } && o2.problems.isEmpty &&
        o2.counts == c && o3.problems.size == 1 do
      IO.println s!"  selftest: the counts: {repr c}, {repr o2.counts}, {o2.problems}, \
        {o3.problems}"
      ok := false
    -- the block of counts: the right block is kept, a stale number or a missing marker is not
    let doc :=
      s!"intro\n{Theorems.countsBegin}\n{Theorems.countsBlock c}{Theorems.countsEnd}\nrest\n"
    let stale := doc.replace s!"There are {c.all} theorems" s!"There are {c.all + 1} theorems"
    unless Theorems.withBlock doc (Theorems.countsBlock c) == some doc &&
        Theorems.withBlock stale (Theorems.countsBlock c) == some doc && stale != doc &&
        Theorems.withBlock "no block\n" (Theorems.countsBlock c) == none &&
        Theorems.withBlock (doc ++ doc) (Theorems.countsBlock c) == none do
      IO.println "  selftest: the block of counts is not replaced as it should be"
      ok := false
    -- the modules read: the programs' roots, each on its own; a library's root (whose `.olean`
    -- no gate's build brings up to date, and which can import an orphaned `.olean`) is not one
    let gs ← groups
    unless gs.all (fun g => g.size == 1 && g.all fun f =>
        f.endsWith "Main.lean" || cadRoots.contains f) &&
        cadRoots.all (fun f => gs.contains #[f]) &&
        moduleOfFile (packageFile "cadview/MeasureMain.lean").2 == `MeasureMain &&
        gs.any (· == #["IdeilGui/ProductMain.lean"]) &&
        !gs.any (fun g => g.contains "IdeilGui.lean" || g.contains "Ideil.lean") do
      IO.println s!"  selftest: the groups are not the programs' roots: {gs}"
      ok := false
    -- the C plants: the pseudo-terminal's file with starts appended, and an Objective-C file
    let recorded ← recordLines
    let pty ← IO.FS.readFile ("c" / "ideil_pty.c")
    for (name, src, as, objc, wants) in
        [("plant_pty.c", pty ++ Plants.c, "ideil_pty.o", false, Plants.cExpected),
         ("plant_objc.m", Plants.objc, "ideil_gui_open.o", true, Plants.objcExpected),
         ("plant_image.c", Plants.image, "ideil_gui_image.o", false, Plants.imageExpected),
         ("plant_env_name.c", Plants.envName, "ideil_gui_testhooks.o", false,
           Plants.envNameExpected),
         ("plant_font.c", Plants.font, "ideil_gui_raster.o", false, Plants.fontExpected),
         ("plant_foreign.c", Plants.foreign, "ideil_gui_pxplay.o", false,
           Plants.foreignExpected "ideil_gui_pxplay.o"),
         ("plant_foreign_backend.c", Plants.foreign, "ideil_r_metal.o", false,
           Plants.foreignExpected "ideil_r_metal.o"),
         ("plant_draw.c", Plants.draw, "ideil_gui_pxplay.o", false, Plants.drawExpected),
         ("plant_draw_by_message.m", Plants.drawByMessage, "ideil_gui_live.o", true,
           Plants.drawByMessageExpected)] do
      match ← compilePlant sysroot dir name src as objc with
      | .error e =>
        IO.println s!"  selftest: {name} does not compile: {e}"
        ok := false
      | .ok o =>
        let ps := Objects.problems { objs := #[o], unread := #[] } recorded cSites cStrings
        for want in wants do
          unless ps.any fun p => (p.splitOn want).length > 1 do
            IO.println s!"  selftest: the C plant `{want}` passed"
            ok := false
    -- the control: the Metal plant read as the backend's own object is not a drawing report
    match ← compilePlant sysroot dir "control_draw.c" Plants.draw "ideil_r_metal.o" false with
    | .error e =>
      IO.println s!"  selftest: control_draw.c does not compile: {e}"
      ok := false
    | .ok o =>
      let ps := Objects.problems { objs := #[o], unread := #[] } recorded cSites cStrings
      if ps.any fun p => (p.splitOn "a Metal symbol").length > 1 then
        IO.println s!"  selftest: the backend's own drawing was reported: {ps}"
        ok := false
  finally
    Ideil.Rt.IO.removeAll dir
  IO.println s!"ideil-reach: selftest {if ok then "PASS" else "FAIL"} \
    ({Plants.expected.length} Lean plants, {Plants.controls.length} controls, \
    {Plants.cExpected.length + Plants.objcExpected.length + Plants.imageExpected.length +
      Plants.envNameExpected.length +
      Plants.fontExpected.length + 2 * (Plants.foreignExpected "").length +
      Plants.drawExpected.length + Plants.drawByMessageExpected.length} C plants)"
  return if ok then 0 else 1

/-- `try FILE`: compiles the Lean file as a module of its own against the built tree, treats it as
part of the product and prints what the gate reports for its declarations: a way to see whether
a construct would be caught. Exit 0 when nothing is reported, 1 otherwise, 2 when it does not
compile. -/
def tryFile (file : String) : IO UInt32 := do
  let sysroot ← findSysroot
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "ReachTry.lean") (← IO.FS.readFile file)
    let path := ":".intercalate ((← searchPathRef.get).map (·.toString))
    let out ← IO.Process.output {
      cmd := (sysroot / "bin" / "lean").toString
      args := #[s!"--root={dir}", "-o", (dir / "ReachTry.olean").toString,
        (dir / "ReachTry.lean").toString]
      env := #[("LEAN_PATH", some path)] }
    if out.exitCode != 0 then
      IO.println s!"{file} does not compile:\n{out.stdout}{out.stderr}"
      return 2
    searchPathRef.modify (dir :: ·)
    let w ← World.load sysroot #[`ReachTry]
    let cDefined : Std.HashSet String :=
      (← Objects.read ".").objs.foldl (fun s o => o.defines.foldl (·.insert ·) s) {}
    let problems := (leanProblems (analyse w classes).lines classes cDefined).filter fun p =>
      (p.splitOn ": ReachTry: ").length > 1
    for p in problems do IO.println p
    IO.println s!"ideil-reach: try: {problems.size} declaration report(s) for {file}"
    return if problems.isEmpty then 0 else 1
  finally
    Ideil.Rt.IO.removeAll dir

/-- Whether the Lean file `file` compiles against the built tree, and the compiler's output. -/
def compiles (sysroot : System.FilePath) (file : System.FilePath) : IO (Bool × String) := do
  let path := ":".intercalate ((← searchPathRef.get).map (·.toString))
  let out ← IO.Process.output {
    cmd := (sysroot / "bin" / "lean").toString, args := #[file.toString]
    env := #[("LEAN_PATH", some path)] }
  return (out.exitCode == 0, out.stdout ++ out.stderr)

/-- `plants`: each plant of `Plants.compile` must fail to compile, and its module must compile
unplanted. A file a module includes by name (`include_str`) is copied beside it. -/
def plants : IO UInt32 := do
  let sysroot ← findSysroot
  let mut ok := true
  let dir ← IO.FS.createTempDir
  try
    let mut i := 0
    for (name, rel, old, new) in Plants.compile do
      i := i + 1
      let src ← IO.FS.readFile rel
      let count := (src.splitOn old).length - 1
      if count != 1 then
        IO.println s!"  plants: {name}: the text to replace occurs {count} time(s) in {rel}"
        ok := false
        continue
      for part in (src.splitOn "include_str \"").drop 1 do
        let inc := (part.splitOn "\"").headD ""
        let from_ := (System.FilePath.mk rel).parent.getD "." / inc
        if !inc.contains '/' && (← from_.pathExists) then
          IO.FS.writeBinFile (dir / inc) (← IO.FS.readBinFile from_)
      let clean := dir / s!"Clean{i}.lean"
      let planted := dir / s!"Plant{i}.lean"
      IO.FS.writeFile clean src
      IO.FS.writeFile planted (src.replace old new)
      let cleanTask ← IO.asTask (compiles sysroot clean)
      let (bad, out) ← compiles sysroot planted
      match cleanTask.get with
      | .ok (true, _) => pure ()
      | .ok (false, o) =>
        IO.println s!"  plants: {rel} does not compile unplanted:\n{o.takeEnd 600}"
        ok := false
        continue
      | .error e =>
        IO.println s!"  plants: {rel}: {e}"
        ok := false
        continue
      let first := ((out.splitOn "\n").find? fun l => (l.splitOn "error").length > 1).getD ""
      let why := (((first.splitOn "error").getLast?.getD "").trimAscii.toString.take 110).toString
      IO.println s!"  plants: {name}: {if bad then "COMPILES (not caught)" else s!"refused{why}"}"
      if bad then ok := false
  finally
    Ideil.Rt.IO.removeAll dir
  IO.println s!"ideil-reach: plants {if ok then "PASS" else "FAIL"}"
  return if ok then 0 else 1

/-- The command line. -/
def run (args : List String) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot [".lake/build/lib/lean"]
  match args with
  | "--group" :: files =>
    let w ← World.load sysroot (files.toArray.map fun f => moduleOfFile (packageFile f).2)
    for l in (analyse w classes).lines do IO.println l
    return 0
  | ["clocks"] => Clocks.check
  | ["clocks", "--record"] => Clocks.check (record := true)
  | ["clocks-selftest"] => Clocks.selftest
  | "--clocks-group" :: mods =>
    let w ← World.load sysroot (mods.toArray.map String.toName)
    for l in Clocks.lines w do IO.println l
    return 0
  | ["--reached", file] =>
    for l in ← Theorems.reachedLines sysroot (moduleOfFile file) do IO.println l
    return 0
  | ["check"] => check
  | ["counts", "--check"] => counts false
  | ["counts", "--update"] => counts true
  | ["theorems"] =>
    let ps ← checkTheorems
    for p in ps do IO.println p
    IO.println s!"ideil-reach: theorems {if ps.isEmpty then "PASS" else "FAIL"}"
    return if ps.isEmpty then 0 else 1
  | ["list"] => list
  | ["selftest"] => selftest
  | ["plants"] => plants
  | ["try", file] => tryFile file
  | ["c-record"] => cRecord
  | _ =>
    IO.eprintln "usage: ideil-reach check | list | theorems | counts --check | counts --update | \
      selftest | plants | try FILE.lean | c-record | clocks [--record] | clocks-selftest (from \
      the repository root)"
    return 2

end LeanTests.Reach

/-- `ideil-reach`: see the module docstring. -/
def main (args : List String) : IO UInt32 :=
  LeanTests.Reach.run args
