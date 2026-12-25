/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadFeatures
import LeanTests.Support.Check
import LeanTests.Support.Permits

/-!
# The features of a part, through the CAD worker

Run by the lane `cadfeatures` of `tests/engine/run.sh` (`ideil-engine-test --cad-features FOLDER`).
Each document is written into the folder and opened as the CAD view opens it (`Session.openFor`).

* a part with a step in each line, and beside them functions, a `do` block, a `let`, a list and a
  recursion: every definition that makes a solid is listed, with what is understood of it;
* the state of each: built, refused by leancad with the feature that refused first, an error;
* a shape for a definition that no `#cad` names, and none for one that rests on `sorry` or on
  another axiom, also when a later one uses it, with the words of `#cad`'s own error;
* an edit above and below; CRLF line endings and characters outside ASCII; a file with errors;
* a file that does not import the CAD library.

`ideil-engine-test --cad-features-times FOLDER N…` measures the answers for a file with `N`
features.
-/

namespace LeanTests.CadFeatures

open Ideil.Engine Ideil.Project.CadWorker
open Ideil.Core.Cad (Feature Features Built Grade FeatureKind)

/-- The header of the documents. -/
def header : String := "import CadView\nopen LeanKernel LeanKernel.Solid\n\n"

/-- A part, and other definitions beside it. -/
def part : String := header ++ "\
/-- The plate — 4 × 2. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))

def width : Rat := 4

-- one bore
def drilled : Res Solid := do return (← base) \\ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)

def wide : Res Solid := .ok (block (vec 0 0 0) (vec width 2 1))

def big : Res Solid := do (← drilled).filleted (fun _ => true) 7

def after : Res Solid := do return (← big) ∪ ball (vec 0 0 0) 1

def clevis (gap : Rat) : Solid :=
  let outer := block (vec 0 0 0) (vec 4 2 1)
  outer \\ block (vec 0 0 0) (vec gap 1 1)

def joint := clevis 2

def many : Res Solid := do
  let s ← base
  return s.cuts [ball (vec 0 0 0) (1 / 2)]

def chain : Nat → Solid
  | 0 => ball (vec 0 0 0) 1
  | n + 1 => chain n ∪ ball (vec 1 0 0) 1

def two := chain 2

def both : List Solid := [two, joint]

def typo : Res Solid := .ok (block (vec 0 0 0) (vec 1 1 nothing))

def afterTypo : Res Solid := do return (← typo) ∪ two

theorem hole : (1 : Nat) = 2 := by sorry

def viaSorry : Solid := (⟨two, hole⟩ : { _s : Solid // (1 : Nat) = 2 }).1

axiom mine : (1 : Nat) = 2

def viaAxiom : Solid := (⟨two, mine⟩ : { _s : Solid // (1 : Nat) = 2 }).1

@[cad_proves base] theorem isOk : ∃ s, base = .ok s := ⟨_, rfl⟩

#cad drilled
"

/-- A file with `n` features: a block, and holes one after the other. -/
def long (n : Nat) : String := Id.run do
  let mut t := header ++ "/-- The plate. -/\n\
    def f0 : Res Solid := .ok (block (vec 0 0 0) (vec 40 2 1))\n"
  for i in [1:n] do
    t := t ++ s!"\n/-- Step {i}. -/\ndef f{i} : Res Solid := do return (← f{i - 1}) \\ \
      cylinder (vec {i % 39 + 1} 1 (-1)) (vec {i % 39 + 1} 1 2) (1 / 4)\n"
  return t ++ s!"\n#cad f{n - 1}\n"

/-- Opens a session for `text` in the file `name` of `dir` and gives it to `k`. -/
def withFile (dir : System.FilePath) (name text : String) (k : Session → IO Unit) : IO Unit := do
  let file := dir / name
  IO.FS.writeFile file text
  let s ← Session.openFor file 0 text none fun _ => LeanTests.Support.permit .engine
  try k s finally s.close

/-- True if `part` is in `t`. -/
def has (t part : String) : Bool := (t.splitOn part).length > 1

/-- What a scene of `decl` gives: `ok`, or the words of the refusal. -/
def sceneOf (s : Session) (decl : Lean.Name) : IO String := do
  match ← s.fetch (.scene decl 40) with
  | .error e => return e
  | .ok a =>
    let r := match a.scene with
      | .ok sc => if sc.faces.isEmpty then "no faces" else "ok"
      | .error e => e
    s.release a
    return r

/-- The checks. -/
def run (check : String → Bool → String → IO Unit) (dir : System.FilePath) : IO Unit := do
  withFile dir "Part.lean" part fun s => do
    let f ← match ← s.features with
      | .ok f => pure f
      | .error e => check "cadfeatures: the features are listed" false e; return
    let names := f.features.map (·.name)
    check "cadfeatures: every definition that makes a solid is listed, in the order of the text"
      (names == #["base", "drilled", "wide", "big", "after", "clevis", "joint", "many", "chain",
        "two", "both", "typo", "afterTypo", "viaSorry", "viaAxiom"]) s!"{names}"
    let get (n : String) : Feature := (f.features.find? (·.name == n)).getD default
    let uses (n : String) : Array String := (get n).uses.map fun i => (f.features[i]!).name
    let told (n : String) : String := s!"{repr (get n)}"
    let grades := [("base", Grade.full), ("drilled", .full), ("wide", .partly), ("big", .partly),
      ("after", .full), ("clevis", .code), ("joint", .partly), ("many", .code), ("chain", .code),
      ("two", .partly), ("both", .code)]
    for (n, g) in grades do
      check s!"cadfeatures: how much of {n} is understood" ((get n).grade == g) (told n)
    check "cadfeatures: the docstring" ((get "base").doc == "The plate — 4 × 2.") (told "base")
    check "cadfeatures: the kinds"
      ((get "clevis").kind == .function && (get "both").kind == .group &&
      (get "chain").kind == .function && (get "two").kind == .solid) ""
    let d := get "drilled"
    check "cadfeatures: the operation, its feature and the call in its argument"
      (d.operation == "diff" && uses "drilled" == #["base"] &&
        (d.calls[0]!.args.map fun a => (a.text, a.feature?, a.calls)) ==
          #[("(← base)", some 0, #[]),
            ("cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)", none, #[1])] &&
        d.calls[1]!.operation == "cylinder" && d.calls[1]!.parent? == some 0 &&
        (d.calls[1]!.args.map fun a => (a.name, a.kind, a.text, a.plain)) ==
          #[("p", .point, "(vec 1 1 (-1))", true), ("q", .point, "(vec 1 1 2)", true),
            ("r", .number, "(1 / 4)", true)]) (told "drilled")
    check "cadfeatures: a computed argument"
      (((get "wide").calls[0]!.args.map (·.plain)) == #[true, false]) (told "wide")
    check "cadfeatures: the uses through a do block, a function and a list"
      (uses "many" == #["base"] && uses "joint" == #["clevis"] && uses "both" == #["joint", "two"])
      s!"{uses "many"} {uses "joint"} {uses "both"}"
    check "cadfeatures: a linked theorem with its line, and no mark"
      (((get "base").theorems.map (·.name)) == #["isOk"] &&
        (get "base").theorems[0]?.any (·.line?.isSome)) (told "base")
    check "cadfeatures: the command of the solid shown"
      (f.commands.any fun c => c.kind == .shown && c.features == #[1]) s!"{repr f.commands}"
    -- the states
    let state (n : String) : IO Built := do
      match ← s.state (get n).decl with
      | .ok (_, b) => return b
      | .error e => return .notEvaluated s!"no answer: {e}"
    let isBuilt (b : Built) (exact : Bool) : Bool := match b with
      | .built m .. => !exact || m == .exact
      | _ => false
    for (n, exact) in [("base", true), ("drilled", true), ("wide", true), ("joint", true),
        ("many", false), ("two", false)] do
      let b ← state n
      check s!"cadfeatures: {n} is built" (isBuilt b exact) s!"{repr b}"
    let b ← state "big"
    check "cadfeatures: a refusal, with its operation"
      (match b with | .refused why op o => has why "radius 7" && op == "filleted" && o.isNone
                    | _ => false) s!"{repr b}"
    let b ← state "after"
    check "cadfeatures: the feature that refused first"
      (match b with | .refused _ _ o => o == some `big | _ => false) s!"{repr b}"
    let b ← state "typo"
    check "cadfeatures: a definition with an error" ((get "typo").broken && b == .broken)
      s!"{repr b}"
    for (n, words) in [("afterTypo", "sorry"), ("viaSorry", "sorry"), ("viaAxiom", "axiom")] do
      let b ← state n
      check s!"cadfeatures: {n} is not evaluated"
        (match b with | .notEvaluated why => has why "does not evaluate" && has why words
                      | _ => false) s!"{repr b}"
      let sc ← sceneOf s (get n).decl
      check s!"cadfeatures: and {n} has no shape, in the words of #cad"
        (has sc "does not evaluate" && has sc words) sc
      let p ← s.fetch (.picture (get n).decl (#[0, 1, 0, 0, 0, 1].map Float.toBits) 32 "" 0)
      check s!"cadfeatures: nor a picture: {n}"
        (match p with | .error e => has e words | .ok _ => false) ""
      let l ← s.links (get n).decl (String.ofList (List.replicate 64 'a'))
      check s!"cadfeatures: nor links: {n}" (l matches .error _) ""
    -- shapes of definitions that no command names
    for n in ["base", "drilled", "joint", "two"] do
      let sc ← sceneOf s (get n).decl
      check s!"cadfeatures: the part up to {n} has a shape" (sc == "ok") sc
    match ← s.fetch (.scene `drilled 40) with
    | .error e => check "cadfeatures: a scene for the links" false e
    | .ok a =>
      s.release a
      match ← s.links `drilled a.sha256 with
      | .error e => check "cadfeatures: the links of a feature" false e
      | .ok l =>
        let lines := (part.splitOn "\n").toArray
        let made := (l.faces.zip l.made).map fun (ps, k) =>
          let ranges := (ps.extract 0 k).filterMap fun i => l.parts[i]?.bind (·.range?)
          (ranges.map (textIn lines ·)).toList
        check "cadfeatures: the faces of a feature lead to the text of the features"
          (made.contains ["cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)"] &&
            made.contains ["block (vec 0 0 0) (vec 4 2 1)"]) s!"{made}"
    for (n, words) in [("clevis", "not one solid"), ("both", "not one solid"), ("width", "not one"),
        ("nothing", "no definition"),
        ("LeanKernel.Solid.unions", "not a definition of this file")] do
      let sc ← sceneOf s n.toName
      check s!"cadfeatures: no shape for {n}" (has sc words) sc
    -- an edit below the features, then one above them
    let below := part ++ "\ndef last : Res Solid := do return (← drilled) ∪ two\n"
    s.update 1 below none
    match ← s.features with
    | .ok g =>
      check "cadfeatures: an edit below adds a row, and the places above stay"
        (g.version == 1 && g.features.size == f.features.size + 1 &&
          (g.features.extract 0 f.features.size).map (·.span) == f.features.map (·.span)) ""
    | .error e => check "cadfeatures: after an edit below" false e
    let t0 ← IO.monoMsNow
    let b ← state "drilled"
    IO.println s!"cadfeatures: a known state after an edit below: {(← IO.monoMsNow) - t0} ms"
    check "cadfeatures: a state after an edit below" (isBuilt b true) s!"{repr b}"
    let above := below.replace "/-- The plate" "-- α\n\n/-- The plate"
    s.update 2 above none
    match ← s.features with
    | .ok g =>
      let lines := (above.splitOn "\n").toArray
      check "cadfeatures: an edit above moves the places"
        (g.features.all fun x => x.nameSpan?.any fun n => textIn lines (rangeOf n) == x.name)
        s!"{g.features.map (·.nameSpan?.map (·.start.line))}"
    | .error e => check "cadfeatures: after an edit above" false e
  withFile dir "Crlf.lean" (part.replace "\n" "\r\n") fun s => do
    match ← s.features with
    | .error e => check "cadfeatures: CRLF" false e
    | .ok f =>
      check "cadfeatures: CRLF: the same rows, the names at their places" (f.features.size == 15 &&
        (f.features.find? (·.name == "drilled")).any fun d =>
          d.calls.any fun c => c.args.any (·.text == "(vec 1 1 (-1))")) s!"{f.features.size}"
  withFile dir "Unread.lean" (part ++ "\ndef open2 : Res Solid := do return (← base) \\\n\n\
      def later : Res Solid := .ok (ball (vec 0 0 0) 1)\n") fun s => do
    match ← s.features with
    | .error e => check "cadfeatures: a file that Lean does not read whole" false e
    | .ok f =>
      let names := f.features.map (·.name)
      check "cadfeatures: the features after a piece that Lean does not read"
        (names.contains "later" && names.contains "base") s!"{names}"
  withFile dir "Plain.lean" "def x : Nat := 1\n\n#eval x\n" fun s => do
    let r ← s.features
    check "cadfeatures: a file without the CAD library has no features, and that is no failure"
      (match r with | .ok f => f.features.isEmpty | .error _ => false)
      (match r with | .error e => e | .ok f => s!"{repr f}")

/-- The times of the answers for a file with `n` features. -/
def measure (dir : System.FilePath) (n : Nat) : IO Unit := do
  let text := long n
  withFile dir s!"Long{n}.lean" text fun s => do
    let time {α : Type} (what : String) (x : IO α) (told : α → String) : IO Unit := do
      let t0 ← IO.monoNanosNow
      let a ← x
      let t := ((← IO.monoNanosNow) - t0) / 100000
      IO.println s!"{n} features: {what}: {tenths t} ms {told a}"
    let list (r : Except String Features) := match r with
      | .ok f => s!"({f.features.size} rows)"
      | .error e => e
    let st (r : Except String (Nat × Built)) := match r with
      | .ok (_, b) => s!"({b.word})"
      | .error e => e
    time "the worker starts and elaborates" s.solids fun r =>
      (r.map fun _ => "").toOption.getD "failed"
    time "the features" s.features list
    time "the features again" s.features list
    time "the state of the first" (s.state `f0) st
    time "the state of the last" (s.state (.mkSimple s!"f{n - 1}")) st
    time "the state of the last again" (s.state (.mkSimple s!"f{n - 1}")) st
    time "the shape of the middle one" (sceneOf s (.mkSimple s!"f{n / 2}")) id
    s.update 1 (text ++ s!"\ndef g : Res Solid := f{n - 1}\n") none
    time "after an edit at the end: the solids" s.solids fun _ => ""
    time "and the features" s.features list
    time "and the state of the last" (s.state (.mkSimple s!"f{n - 1}")) st
    s.update 2 (text.replace "vec 40 2 1" "vec 41 2 1") none
    time "after an edit in the first: the solids" s.solids fun _ => ""
    time "and the features" s.features list
    time "and the state of the last" (s.state (.mkSimple s!"f{n - 1}")) st
where
  /-- A count of tenths as a decimal. -/
  tenths (k : Nat) : String := s!"{k / 10}.{k % 10}"

/-- Runs the checks in the folder `dir`. -/
def main (dir : System.FilePath) : IO UInt32 := do
  let bad ← IO.mkRef 0
  let good ← IO.mkRef 0
  run (dir := dir) fun name ok detail => do
    if ok then good.modify (· + 1) else
      bad.modify (· + 1)
      IO.println s!"FAIL {name}: {detail.take 1500}"
  IO.println s!"cadfeatures: {← good.get} passed, {← bad.get} failed"
  return if (← bad.get) == 0 then 0 else 1

end LeanTests.CadFeatures
