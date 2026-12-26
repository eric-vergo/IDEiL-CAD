/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Manual.Api
import Manual.Figures.Data
import Manual.Figures.Pic

/-!
# The architecture diagrams

Each diagram of the Architecture part is drawn from the structure it shows, read when this module
is elaborated, and each comes with a check that fails the manual's build when the drawing and the
code disagree:

* `layerGraph` — the layers of `scripts/layers.txt` and the imports they allow, each edge labeled
  with the number of module imports between its two layers, from the real import graph
  (`module_imports%`). Checks: every module of IDEiL has a layer, and every import goes to its
  own layer, a layer below it or an accepted exception (`layerProblems`).
* `processPicture` — the app and the processes it starts, with those of the library `CadView` and
  of the program `cad-entry`, grouped by the reach gate's kinds, every start site of its lists named
  under the process it starts (`spawn_sites%`, `processes`). Check: every site is drawn under
  exactly one process, and every site the drawing names is in the lists (`processProblems`).
* `trustPicture` — what workspace trust decides: the trust of a folder from the trust store
  (`TrustStore.decide` on three cases) and, for each effect a command can have, whether each trust
  allows it (`Trust.permits` over every constructor of `Effect`).
* `verdictPicture` — the states a tab's mark can show, in the type's order (most urgent first),
  each with its mark and its description (`TabCheck.mark`, `TabCheck.describe` on every
  constructor of `TabCheck`).
* `framePicture` — the frame pipeline, from the reducer's state to the backend's calls, with every
  constructor of the backend's `Op`.

By construction, adding a constructor, a layer, a module or a start site changes the picture; a
start site that the drawing does not place, or a module that breaks a layer rule, stops the
build.
-/

namespace IdeilManual.Figures.Arch

open PILean PILean.Canvas PILean.Graph PILean.Svg PILean.Trust
open IdeilManual.Figures IdeilManual.Figures.Data
open Ideil.UI

/-! ### The layers -/

/-- Whether the glob `pat` (`*` matches any run of characters, dots included) matches `s`. -/
def globMatch (pat s : List Char) : Bool :=
  match pat, s with
  | [], [] => true
  | '*' :: p, s => globMatch p s || (match s with | [] => false | _ :: t => globMatch ('*' :: p) t)
  | c :: p, d :: t => c == d && globMatch p t
  | _, _ => false
termination_by (pat.length, s.length)

/-- The layer of module `m` by the table's rules: an exact name first, else the longest glob. -/
def layerOf (t : LayerTable) (m : String) : Option String :=
  match t.rules.find? (·.1 == m) with
  | some (_, l) => some l
  | none =>
    let hits := t.rules.filter fun (p, _) => p.contains '*' && globMatch p.toList m.toList
    (hits.qsort (fun a b => a.1.length > b.1.length))[0]?.map (·.2)

/-- The layers `l` may import: itself and every layer below it through the table, transitively. -/
def reach (t : LayerTable) (l : String) (fuel : Nat := 32) : Array String :=
  match fuel with
  | 0 => #[l]
  | fuel + 1 =>
    let direct := ((t.layers.find? (·.1 == l)).map (·.2)).getD #[]
    direct.foldl (init := #[l]) fun acc d =>
      (reach t d fuel).foldl (fun a x => if a.contains x then a else a.push x) acc

/-- IDEiL's modules and their imports, read from the environment. -/
def imports : Array (String × Array String) := module_imports%

/-- The layer table. -/
def table : LayerTable := layer_table%

/-- What disagrees between the code and the drawing: modules without a layer, and imports that
go up or sideways without an accepted exception. Empty when the layer graph is the truth. -/
def layerProblems : Array String := Id.run do
  let mut out := #[]
  for (m, is) in imports do
    match layerOf table m with
    | none => out := out.push s!"{m} has no layer"
    | some lm =>
      for i in is do
        match layerOf table i with
        | none => pure ()
        | some li =>
          unless (reach table lm).contains li || table.allows.contains (m, i) do
            out := out.push s!"{m} ({lm}) imports {i} ({li})"
  return out

#guard layerProblems.isEmpty

/-- The number of IDEiL's modules in layer `l`. -/
def modulesIn (l : String) : Nat := (imports.filter fun (m, _) => layerOf table m == some l).size

/-- The number of module imports from layer `a` to layer `b`. -/
def importsBetween (a b : String) : Nat :=
  imports.foldl (init := 0) fun n (m, is) =>
    if layerOf table m == some a then
      n + (is.filter fun i => layerOf table i == some b).size
    else n

/-- The module imports between two different layers that the table does not list directly (an
import that skips a layer below, which the table allows): the drawing does not show them. -/
def skipImports : Nat :=
  imports.foldl (init := 0) fun n (m, is) =>
    match layerOf table m with
    | none => n
    | some a =>
      let lows := ((table.layers.find? (·.1 == a)).map (·.2)).getD #[]
      n + (is.filter fun i => match layerOf table i with
        | some b => b != a && !lows.contains b
        | none => false).size

/-- The pure layers: the UI core and everything it imports (`pure-layer UI`). -/
def pureLayers : Array String := reach table "UI"

/-- The layers above the services: the shell, the GUI, the roots. -/
def topLayers : Array String := #["Shell", "Gui", "App"]

/-- The layer graph: a node per layer, an edge for each import the table allows directly, labeled
with the module imports between the two layers. -/
def layerGraphModel : Graph :=
  let ls := table.layers.map (·.1)
  let idx (l : String) : Nat := (ls.findIdx? (· == l)).getD 0
  { nodes := ls.map fun l => { label := l }
    edges := table.layers.flatMap fun (l, lows) => lows.map fun d =>
      { src := idx l, dst := idx d, label := toString (importsBetween l d) } }

/-- The layout of the layer graph, top to bottom. -/
def layerLayout : Graph.Layout :=
  layout layerGraphModel
    { nodeHeight := 36, nodeGap := 22, layerGap := 32, minNodeWidth := 92, nodePadding := 22 }
    graphStyle

/-- A small legend row: a swatch and its words, at `(x, y)`. -/
def legendItem (x y : Float) (fill line : Rgba) (text : String) (pal : Palette) : Shape :=
  .group #[box x (y - 9) 14 12 (some fill) (some line) 3,
    label text (x + 20) (y + 1) pal.muted sizes.small]

/-- The layers of IDEiL's code and the imports the layer table allows directly, each edge labeled
with the number of module imports between its two layers. -/
@[figure]
def layerGraph : Pic :=
  let l := layerLayout
  let m := sizes.margin
  let legendY := l.height + 2 * m + 8
  { width := max (l.width + 2 * m) 430, height := legendY + 30
    alt := "The layers of the code of IDEiL as a graph. Each layer imports the layers below it: " ++
      "; ".intercalate (table.layers.toList.map fun (n, lows) =>
        s!"{n} ({modulesIn n} modules)" ++ (if lows.isEmpty then "" else
          " imports " ++ ", ".intercalate (lows.toList.map fun d =>
            s!"{d} ({importsBetween n d})"))) ++ "."
    draw := fun pal =>
      let ls := table.layers.map (·.1)
      let look (i : Nat) : NodeLook :=
        let name := ls.getD i ""
        let n := modulesIn name
        let note := s!"{n} module{if n == 1 then "" else "s"}"
        if pureLayers.contains name then
          { fill := pal.accentSoft, line := pal.accent, ink := pal.ink, note }
        else if topLayers.contains name then
          { fill := pal.surface, line := pal.gold, ink := pal.ink, note }
        else { fill := pal.surface, line := pal.accent2, ink := pal.ink, note }
      let labels := l.edges.filterMap fun e => e.label.map fun lb =>
        Shape.group #[
          box (lb.box.x0 + m) (lb.box.y0 + m) lb.box.width lb.box.height (some pal.page) none 4,
          label lb.text (lb.box.x0 + m + lb.box.width / 2) (lb.box.y0 + m + lb.box.height / 2 + 4)
            pal.muted sizes.small .middle]
      .group (#[drawLayout l look (fun _ => pal.rule) pal m m] ++ labels ++ #[
        legendItem m legendY pal.accentSoft pal.accent "the UI core (pure)" pal,
        legendItem (m + 140) legendY pal.surface pal.accent2 "services" pal,
        legendItem (m + 230) legendY pal.surface pal.gold "shell and programs" pal,
        label s!"Not drawn: {skipImports} imports that skip to a lower layer (allowed)." m
          (legendY + 20) pal.muted sizes.small]) }

/-- The first clause of a doc string, for a row of a picture: up to the first `: `, ` (`, `; ` or
`.`, without backticks. -/
def clause (doc : String) : String :=
  let d := (doc.replace "`" "").replace "\n" " "
  let cut := [": ", " (", "; ", ". "].foldl (fun acc sep => (acc.splitOn sep).headD acc) d
  if cut.endsWith "." then (cut.dropEnd 1).toString else cut

/-! ### The processes -/

/-- A kind of process the app starts, drawn as one box: its name, the column of its
kind in the reach gate's lists, and the start sites (`file:declaration`) that start it. -/
structure Proc where
  /-- The name shown. -/
  name : String
  /-- `gated`, `own` or `user`. -/
  kind : String
  /-- The sites that start it. -/
  sites : Array String
  /-- A line under the name: what starts it, when that is not the app. -/
  note : String := ""

/-- The processes IDEiL starts without a permit and the sites that start each, as the picture
groups them (the starts behind a permit are read from the code: `gatedCallers`). The CAD library and
the program `cad-entry` start theirs with Lean's own function, not with the app's primitives. -/
def processes : Array Proc := #[
  { name := "kernel checker", kind := "own",
    sites := #["Ideil/Kernel/Verify.lean:runChecker"] },
  { name := "Library git", kind := "own", sites := #["Ideil/Project/Library.lean:fetch"] },
  { name := "site viewer", kind := "own", sites := #["Ideil/Project/Viewer.lean:launch",
      "Ideil/Project/Viewer.lean:available"] },
  { name := "system tools", kind := "own", sites := #["Ideil/Rt/IO.lean:startGuard",
      "Ideil/Rt/IO.lean:descendants", "Ideil/Rt/IO.lean:descendants?", "Ideil/Rt/IO.lean:stopTree",
      "Ideil/Rt/Proc.lean:psSample",
      "Ideil/Engine/External.lean:sampleRss", "Ideil/Engine/Supervised.lean:defaultHardMb",
      "Ideil/Engine/CadPrepared.lean:runningPrograms?", "Ideil/Project/CodeSite.lean:startOf?",
      "Ideil/Project/BuildVerify.lean:verifySignature"] },
  { name := "cad-measure", kind := "own", note := "started by the library CadView",
    sites := #["CadView/Cad/MeasureParent.lean:run"] },
  { name := "ps, also from sh", kind := "own", note := "started by the library CadView",
    sites := #["CadView/Cad/MeasureParent.lean:memoryOf",
      "CadView/Cad/MeasureBind.lean:watchGrowth"] },
  { name := "ln and stat", kind := "own", note := "started by cad-entry",
    sites := #["CadEntry.lean:fill", "CadEntry.lean:checkMode"] },
  { name := "the user's shell", kind := "user",
    sites := #["Ideil/UI/App/Terminal.lean:spawnTermPty"] },
  { name := "open (a URL)", kind := "user", sites := #["Ideil/UI/App/Files.lean:openUrl"] },
  { name := "trash", kind := "user", sites := #["Ideil/Project/Tree.lean:trashWith"] },
  { name := "the private Lean and Lake", kind := "user", note := "started by cad-entry",
    sites := #["CadEntry.lean:compiler", "CadEntry.lean:cachedLake"] }]

/-- What a permit can be for: the effects that run a folder's code (`Ideil.Rt.Permit.For`). -/
def permitKinds : Array (String × String) := ctor_names% Ideil.Rt.Permit.For

/-- The declarations that start a process behind a permit (they call `Ideil.Rt.Permit.spawn` or
`Ideil.Rt.Permit.run`), read from the code. -/
def gatedCallers : Array String := callers_of% Ideil.Rt.Permit.spawn Ideil.Rt.Permit.run

/-- The start sites without a permit, from the reach gate's lists. -/
def sites : Array (String × String × String) := spawn_sites%

/-- The primitives every start goes through (`primitive` in the lists). -/
def primitives : Array String :=
  (sites.filter fun (_, k, _) => k == "primitive").map (·.1)

/-- What disagrees between the table of ungated starts and the picture: a site drawn under no
process or under two, a site drawn that is not in the table, a process in the wrong column. Empty
when they agree. -/
def processProblems : Array String := Id.run do
  let mut out := #[]
  for (k, kind, _) in sites do
    if kind == "primitive" then continue
    let under := processes.filter (·.sites.contains k)
    if under.size != 1 then out := out.push s!"{k} is drawn under {under.size} processes"
    for p in under do
      if p.kind != kind then out := out.push s!"{k} is {kind} but drawn in {p.kind}"
  for p in processes do
    for s in p.sites do
      unless sites.any (·.1 == s) do out := out.push s!"{s} is not a site of the table"
  return out

#guard processProblems.isEmpty

/-- `file:declaration` as the picture names it: the file's last part without `.lean`, a dot, the
declaration (`Supervised.spawn`). -/
def shortSite (s : String) : String :=
  if !s.contains ':' then
    -- a declaration's name: its last two components
    let cs := s.splitOn "."
    ".".intercalate (cs.drop (cs.length - min cs.length 2))
  else
  match s.splitOn ":" with
  | [f, d] =>
    if f.endsWith ".c" then s!"{d} (C)" else
    let base := ((f.splitOn "/").getLast?.getD f)
    let base := if base.endsWith ".lean" then (base.dropEnd 5).toString else base
    s!"{base}.{d}"
  | _ => s

/-- The height of a process's box: its name, its note and one line per site. -/
def procHeight (p : Proc) : Float :=
  26 + (if p.note.isEmpty then 0 else 14) + p.sites.size.toFloat * 14 + 6

/-- `s` cut with `…` to fit `width` at `size`. -/
def fitText (s : String) (size width : Float) : String := Id.run do
  if textWidth s size ≤ width then return s
  let mut t := s
  for _ in [0:s.length] do
    t := (t.dropEnd 1).toString
    if textWidth (t ++ "…") size ≤ width then return t.trimAsciiEnd.toString ++ "…"
  return "…"

/-- The app and the processes it starts, in three columns by the kinds of the reach gate's lists:
the folder's code behind a trust check, IDEiL's own programs and system tools, and what the user
asked for; under each process, the declarations that start it. -/
@[figure]
def processPicture : Pic :=
  let m := sizes.margin
  let colW : Float := 222
  let gap : Float := 16
  let appH : Float := 92
  let top := m + appH + 46
  let cols := #[("gated", "the folder's code, behind a permit"), ("own", "IDEiL's own programs"),
    ("user", "the user's own actions")]
  let colX (i : Nat) : Float := m + i.toFloat * (colW + gap)
  let gated : Array Proc := (permitKinds.map fun (n, doc) =>
      { name := n, kind := "gated", sites := #[], note := clause doc }) ++
    #[{ name := "started behind a permit by", kind := "gated", sites := gatedCallers }]
  let procs := gated ++ processes
  let colHeight (k : String) : Float :=
    (procs.filter (·.kind == k)).foldl (fun h p => h + procHeight p + 10) 0
  let height := top + 24 + (cols.foldl (fun h (k, _) => max h (colHeight k)) 0) + m + 10
  let width := 2 * m + 3 * colW + 2 * gap
  { width, height
    alt := "The IDEiL process and the processes it starts, in three groups. The code of the \
      folder, behind a permit: " ++ ", ".intercalate (permitKinds.toList.map (·.1)) ++
      ", started by " ++ ", ".intercalate (gatedCallers.toList.map shortSite) ++ ". " ++
      " ".intercalate ((cols.toList.drop 1).map fun (k, title) =>
        s!"{title.capitalize}: " ++ ", ".intercalate
          ((processes.filter (·.kind == k)).toList.map fun p =>
            p.name ++ if p.note.isEmpty then "" else s!" ({p.note})") ++ ".")
    draw := fun pal =>
      let inkOf (k : String) : Rgba :=
        if k == "gated" then pal.warn else if k == "own" then pal.accent else pal.accent2
      let app := Shape.group #[
        box m m (width - 2 * m) appH (some pal.surface) (some pal.ink) sizes.radius 1.5,
        label "IDEiL (ideil-gui), one process" (m + 12) (m + 22) pal.ink sizes.heading .start 1.4,
        label "in it: the reducer and the shell, the web view, the servers of the manual and of \
          sites" (m + 12) (m + 42) pal.muted sizes.small,
        label s!"each start of its own goes through {primitives.size} primitives:" (m + 12) (m + 60)
          pal.muted sizes.small,
        label (", ".intercalate ((primitives.map shortSite).toList)) (m + 12) (m + 76) pal.muted
          sizes.small]
      let columns := cols.zipIdx.map fun ((k, title), i) =>
        let x := colX i
        let ink := inkOf k
        let head := Shape.group #[
          label title (x + colW / 2) (top + 4) ink sizes.text .middle 1.3,
          arrow #[⟨x + colW / 2, m + appH + 2⟩, ⟨x + colW / 2, top - 14⟩] ink 1.5]
        let (_, boxes) := (procs.filter (·.kind == k)).foldl (init := (top + 16, #[]))
          fun (y, acc) p =>
            let h := procHeight p
            let off := if p.note.isEmpty then 0 else 14
            let note := if p.note.isEmpty then #[] else
              #[label (fitText p.note sizes.small (colW - 24)) (x + 12) (y + 36) pal.muted
                sizes.small]
            let lines := p.sites.zipIdx.map fun (s, j) =>
              label (shortSite s) (x + 12) (y + 38 + off + j.toFloat * 14) pal.muted sizes.small
            let b := Shape.group (#[
              box x y colW h (some pal.surface) (some ink) sizes.radius
                (if k == "gated" then 1.75 else sizes.stroke),
              label p.name (x + 12) (y + 19) pal.ink sizes.text .start 1.25] ++ note ++ lines)
            (y + h + 10, acc.push b)
        Shape.group (#[head] ++ boxes)
      let gateNote := label "behind a permit: only the trust decision makes one \
        (Ideil.Rt.Permit.ask); restricted mode makes none" m (height - m) pal.warn sizes.small
      .group (#[app] ++ columns ++ #[gateNote]) }

/-! ### Workspace trust -/

/-- The effects a command can have, in the order of the type, with their doc strings. -/
def effects : Array (String × String × Effect) := ctor_samples% Ideil.UI.Effect

/-- The trusts, in the order of the type. -/
def trusts : Array (String × String × Trust) := ctor_samples% Ideil.UI.Trust

/-- The three cases of the trust decision, decided by `TrustStore.decide`: trust off, a record
that covers the folder, and none. -/
def decisions : Array (String × Trust) := #[
  ("trust off (test build only)", TrustStore.decide .off #[] "/w/p"),
  ("a record covers the folder", TrustStore.decide (.store none) #["/w"] "/w/p"),
  ("no record covers it", TrustStore.decide (.store none) #["/w/q"] "/w/p")]

/-- The name of a trust, as the picture shows it. -/
def trustName : Trust → String
  | .trusted => "trusted"
  | .restricted => "restricted"
  | .unchecked => "unchecked"

/-- How workspace trust decides: the folder's trust from the trust store (left), and for every
effect a command can have, whether each trust lets it run (right). -/
@[figure]
def trustPicture : Pic :=
  let m := sizes.margin
  let rowH : Float := 24
  let leftW : Float := 268
  let effW : Float := 112
  let colW : Float := 92
  let tx := m + leftW + 30
  let tableTop := m + 34
  let height := tableTop + (effects.size + 1).toFloat * rowH + m + 8
  let width := tx + effW + trusts.size.toFloat * colW + m
  { width, height
    alt := "How trust is decided: " ++ "; ".intercalate (decisions.toList.map fun (c, t) =>
        s!"{c}: {trustName t}") ++ ". Which effects each trust lets run: restricted refuses " ++
      ", ".intercalate ((effects.filter fun (_, _, e) => !Trust.permits .restricted e).toList.map
        (·.1)) ++ ". Trusted and unchecked run every effect."
    draw := fun pal =>
      let decisionsShape := decisions.zipIdx.map fun ((case, t), i) =>
        let y := m + 34 + i.toFloat * 64
        let ink := match t with
          | .trusted => pal.good | .restricted => pal.warn | .unchecked => pal.muted
        Shape.group #[
          box m y 168 42 (some pal.surface) (some pal.rule),
          label case (m + 10) (y + 25) pal.ink sizes.small,
          arrow #[⟨m + 170, y + 21⟩, ⟨m + 200, y + 21⟩] pal.muted,
          box (m + 204) y 64 42 (some pal.page) (some ink) sizes.radius 1.75,
          centred (trustName t) (m + 236) y 42 ink sizes.small 1.3]
      let header := Shape.group (#[
        label "TrustStore.decide" m (m + 14) pal.ink sizes.heading .start 1.4,
        label "Trust.permits" tx (m + 14) pal.ink sizes.heading .start 1.4,
        label "effect" (tx + 8) (tableTop + 16) pal.muted sizes.small] ++
        trusts.zipIdx.map fun ((n, _, _), j) =>
          label n (tx + effW + j.toFloat * colW + colW / 2) (tableTop + 16) pal.muted sizes.small
            .middle)
      let rows := effects.zipIdx.map fun ((n, _, e), i) =>
        let y := tableTop + (i + 1).toFloat * rowH
        let cells := trusts.zipIdx.map fun ((_, _, t), j) =>
          let ok := t.permits e
          let cx := tx + effW + j.toFloat * colW + colW / 2
          Shape.group #[
            box (cx - 30) (y + 3) 60 (rowH - 6) (some (if ok then alpha pal.good 36 else
              alpha pal.bad 36)) none 4,
            centred (if ok then "runs" else "refused") cx (y + 3) (rowH - 6)
              (if ok then pal.good else pal.bad) sizes.small 1.3]
        Shape.group (#[
          .path (Outline.polyline #[⟨tx, y⟩, ⟨width - m, y⟩]) none
            (some { ink := pal.rule, width := 0.75 }),
          label n (tx + 8) (y + 16) (if e.runsFolderCode then pal.ink else pal.muted) sizes.small
            .start (if e.runsFolderCode then 1.3 else 1)] ++ cells)
      .group (#[header] ++ decisionsShape ++ rows) }

/-! ### The verdict of a document -/

/-- A mark as the picture shows it: a count written `N`. -/
def markShown (m : String) : String := m.replace "0" "N"

/-- The states of a tab's mark, in the order of the type (most urgent first). -/
def tabStates : Array (String × String × TabCheck) := ctor_samples% Ideil.UI.TabCheck

/-- The states a tab's mark shows while the status bar is hidden, most urgent first: each with
its mark (a count shown as N) and the first words of its doc string, from the type `TabCheck`. -/
@[figure]
def verdictPicture : Pic :=
  let m := sizes.margin
  let rowH : Float := 30
  let width : Float := 620
  let height := 2 * m + tabStates.size.toFloat * rowH + 18
  { width, height
    alt := "The states of the mark of a tab, most urgent first: " ++ "; ".intercalate
      (tabStates.toList.map fun (n, doc, st) => s!"{n} ({markShown st.mark}): {clause doc}") ++ "."
    draw := fun pal =>
      let rows := tabStates.zipIdx.map fun ((n, doc, s), i) =>
        let y := m + 14 + i.toFloat * rowH
        let ink := if s.isError then pal.bad else if s.isProblem then pal.warn else
          if s matches .passed _ then pal.good else pal.muted
        Shape.group #[
          box m y 54 (rowH - 6) (some pal.surface) (some ink) 5 1.5,
          markShape (markShown s.mark) (m + 27) (y + (rowH - 6) / 2 + sizes.text * 0.34) ink,
          label n (m + 68) (y + 17) pal.ink sizes.text .start 1.3,
          label (clause doc) (m + 196) (y + 17) pal.muted sizes.small]
      .group (#[label "most urgent first" m (m + 2) pal.muted sizes.small,
        arrow #[⟨width - m, m + 14⟩, ⟨width - m, height - m - 4⟩] pal.rule] ++ rows) }

/-! ### The frame pipeline -/

/-- The calls a frame's plan sends to the backend: the constructors of `IdeilGui.Op`. -/
def ops : Array (String × String) := ctor_names% IdeilGui.Op

/-- One frame, from the reducer's state to the window: the state is drawn into a screen (the cell
grid and its layers), `IdeilGui.plan` compares it with the frame before and gives the backend's
calls, and `IdeilGui.frame` makes them; the C layer only draws what it is told. -/
@[figure]
def framePicture : Pic :=
  let m := sizes.margin
  let stages := #[
    ("State", #["the reducer's state", "and layout"]),
    ("Screen", #["the cell grid", "decorations, images,", "pixel chrome, tiles"]),
    ("IdeilGui.plan", #["diff with the last frame:", "changed runs only,", "layers sent whole"]),
    ("Op calls", ops.map (·.1)),
    ("IdeilGui.frame", #["the backend's calls,", "then end of frame"]),
    ("C layer", #["Metal and Cocoa", "draw them"])]
  let w : Float := 118
  let gap : Float := 26
  let h : Float := 40 + (ops.size.toFloat) * 14
  { width := 2 * m + stages.size.toFloat * w + (stages.size - 1).toFloat * gap, height := 2 * m + h
    alt := "One frame from left to right: " ++ ", then ".intercalate (stages.toList.map (·.1)) ++
      ". The calls of the back end are " ++ ", ".intercalate (ops.toList.map (·.1)) ++ "."
    draw := fun pal =>
      let boxes := stages.zipIdx.map fun ((title, lines), i) =>
        let x := m + i.toFloat * (w + gap)
        let isOps := title == "Op calls"
        Shape.group (#[
          box x m w h (some (if isOps then pal.accentSoft else pal.surface))
            (some (if isOps then pal.accent else pal.rule)),
          label title (x + 10) (m + 21) pal.ink sizes.text .start 1.35] ++
          lines.zipIdx.map fun (t, j) =>
            label t (x + 10) (m + 40 + j.toFloat * 14) (if isOps then pal.ink else pal.muted)
              sizes.small)
      let arrows := (List.range (stages.size - 1)).toArray.map fun i =>
        let x := m + (i + 1).toFloat * w + i.toFloat * gap
        arrow #[⟨x + 3, m + 18⟩, ⟨x + gap - 3, m + 18⟩] pal.accent 1.5
      .group (boxes ++ arrows) }

end IdeilManual.Figures.Arch
