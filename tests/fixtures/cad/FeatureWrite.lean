/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Write
import CadView

/-!
# The writer of features on texts

The changes of `CadView.Cad.Write` are applied to texts as the editor, people and formatters write
them. Each new text is compared byte for byte with the text that is expected, and elaborated: it has
no error that the text before did not have. A change and its opposite give back the text, byte for
byte, also in long random sequences. What the writer must leave alone, it refuses with a reason.

The words `feature` and `suppressed`, and parts of several bodies, are tested with the definitions
of leancad where the leancad of the build has them, and else with those of `words`.
-/

open Lean Elab Command CadView.Cad.Write

namespace FeatureWrite

/-! ### Reading and changing a text -/

/-- What stands for the later words of leancad where the build has none. -/
def words : String := "
namespace LeanKernel
def feature (x : Res α) (name : String := by exact toString decl_name%) : Res α :=
  if name.isEmpty then x else x
@[macro_inline] def suppressed (input : Res α) (_x : Res α) : Res α := input
inductive EdgePick where
  | edge (a b : String) (nth : Nat := 0) (count : Nat := 1) (ends : List String := [])
  | around (a : String) (count : Nat)
structure Bodies where
  list : List (String × Solid)
structure Cutter where
  solidFor : Option Box → Res Solid
instance : Coe Solid Cutter := ⟨fun s => ⟨fun _ => .ok s⟩⟩
def Bodies.on (b : Bodies) (_t : String) (_change : Solid → Res Solid) : Res Bodies := .ok b
def Bodies.split (b : Bodies) (tool : Cutter) (only : List String := []) : Res Bodies :=
  if only.isEmpty then .ok ⟨b.list ++ (tool.solidFor none).toOption.toList.map ((\"\", ·))⟩ else .ok b
namespace Solid
def filletedOn (s : Solid) (_edges : List EdgePick) (_r : Surd) : Res Solid := .ok s
def split (s : Solid) (tool : Cutter) : Res Bodies := Bodies.split ⟨[(\"\", s)]⟩ tool
end Solid
end LeanKernel
"

/-- The state after the commands of `src`, read in `env` in place of what its header imports. -/
def process (env : Environment) (src : String) : IO Command.State := do
  let opts : Options := ({} : Options).setBool `cad.evaluate false
  let st := { Command.mkState env {} opts with infoState.enabled := true }
  let input := Parser.mkInputContext src "<part>"
  let (_, start, _) ← Parser.parseHeader input
  return (← IO.processCommands input start st).commandState

/-- The errors in `st`. -/
def errorsOf (st : Command.State) : IO (Array String) := do
  let l ← st.messages.toList.filterMapM fun m => do
    if m.severity == .error then return some (← m.toString) else return none
  return l.toArray

/-- The environment of this file, with `words` where leancad has none of them. -/
def wordsEnv : CommandElabM Environment := do
  let env ← getEnv
  if env.contains `LeanKernel.feature then return env
  let st ← process env words
  unless (← errorsOf st).isEmpty do throwError "{← errorsOf st}"
  return st.env

/-- The text after the change `e` of `src`, with what the answer says; or why there is none. The
errors of the new text are those that `src` has. -/
def act (env : Environment) (src : String) (e : FeatureEdit) :
    CommandElabM (Except String (String × Answer)) := do
  let st ← process env src
  let f ← match ← fileOf st.env {} st.infoState.trees.toArray with
    | .ok f => pure f
    | .error e => return .error e
  match ← ((answer e).run f).run with
  | .error why => return .error why
  | .ok a =>
    let new := applied src a.edits 0 src.utf8ByteSize
    let (old, now) := (← errorsOf st, ← errorsOf (← process env new))
    unless now.size ≤ old.size do throwError "{a.title}: {now} in\n{new}"
    return .ok (new, a)

/-- The number of checks that passed. -/
initialize passed : IO.Ref Nat ← IO.mkRef 0

/-- The change `e` of `src` gives `new`. -/
def gives (env : Environment) (what src : String) (e : FeatureEdit) (new : String)
    (select := "") : CommandElabM Unit := do
  match ← act env src e with
  | .error why => throwError "{what}: refused: {why}"
  | .ok (t, a) =>
    unless t == new do throwError "{what}: got\n{t}\nfor\n{new}"
    unless select.isEmpty || a.select.toString == select do throwError "{what}: selects {a.select}"

/-- The change `e` of `src` is refused with a sentence that has `part` in it. -/
def refuses (env : Environment) (what src : String) (e : FeatureEdit) (part : String) :
    CommandElabM Unit := do
  match ← act env src e with
  | .ok (t, _) => throwError "{what}: not refused:\n{t}"
  | .error why =>
    unless (why.splitOn part).length > 1 do throwError "{what}: {why}\nfor\n{part}"

/-! ### Requests -/

/-- An argument. -/
def arg (param text : String) (dflt := false) (named := false) : MakeArg :=
  { param, text, named, dflt }

/-- An operation with the function `decl` of `Solid`. -/
def op (decl : String) (args : Array MakeArg) (sign := "") (input := "") (method := false) :
    Make :=
  { op := decl, stem := decl, decl := "LeanKernel.Solid." ++ decl, sign, input, other := "", method
    args }

/-- A block. -/
def block (lo hi : String) (sign := "") (input := "") : Make :=
  op "block" #[arg "lo" lo, arg "hi" hi] sign input

/-- A cylinder. -/
def cylinder (p q r : String) (sign := "") (input := "") : Make :=
  op "cylinder" #[arg "p" p, arg "q" q, arg "r" r] sign input

/-- Two features with a sign. -/
def pair (sign input other : String) : Make :=
  { op := "pair", stem := "both", decl := "", sign, input, other, method := false, args := #[] }

/-! ### The texts -/

/-- `t` with each `old` as `new`. -/
def put (t old new : String) : String :=
  if (t.splitOn old).length == 1 then panic! s!"no {old} in the text" else t.replace old new

/-- A text as the editor writes it, with comments. -/
def part : String := "/-! A part — « ∀ » -/

open LeanKernel Solid

/-- The body, base of all. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1)) -- the base

-- about the hole
def drilled : Res Solid := do return (← base) \\ cylinder (vec 1 1 (-1)) (vec 1 /- y -/ 1 2) (1 / 4)

/-- `has` is about the base. -/
theorem has : ∃ s, base = .ok s := ⟨_, rfl⟩

#cad drilled
"

/-- A text as a person writes it: in a namespace, over several lines, with named arguments, code of
its own, and a solid without `Res`. -/
def byHand : String := "import CadView -- the parts

namespace Shop
open LeanKernel

def side : Surd := 4   -- the side

noncomputable section
end

def plate :
    Solid :=
  Solid.block
    (lo := vec 0 0 0)   -- lower
    (hi := vec side
             2 1)

def two (k : Nat) : Solid := if k = 0 then plate else plate

def bored : Res Solid := do
  return plate
    \\ .cylinder (vec 1 1 (-1)) -- from
        (vec 1 1 2) (1/4)

def own : Res Solid := do
  let b ← bored
  let c := Solid.ball (vec 0 0 0) 1
  return b ∪ c

end Shop

#cad Shop.bored
"
/-! ### Each change -/

run_cmd do
  let env ← getEnv
  -- new features
  gives env "the first feature of a text with the names open" "open LeanKernel Solid\n"
    (.insert (block "vec 0 0 0" "vec 4 2 1") "" "" .one)
    (if env.contains `LeanKernel.feature then "open LeanKernel Solid

def block1 : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

#cad block1
" else "open LeanKernel Solid

def block1 : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))

#cad block1
") "block1"
  refuses env "a text without a command" "" (.insert (block "vec 0 0 0" "vec 1 1 1") "" "" .one)
    "no command"
  let word := if env.contains `LeanKernel.feature then "feature " else ""
  let new (name input : String) :=
    let head := s!"def {name} : Res Solid :="
    let value := s!"{word}do return (← {input}) ∪ cylinder (vec 0 0 0) (vec 4 2 1) (1 / 2)"
    -- (a line of the text has at most 100 characters)
    let gap := if head.length + 1 + value.length ≤ 100 then " " else "\n  "
    s!"\n\n{head}{gap}{value}"
  let cyl := fun input => cylinder "vec 0 0 0" "vec 4 2 1" "1 / 2" "∪" input
  gives env "a feature at the end" part (.insert (cyl "drilled") "" "" .one)
    (put (put part "(1 / 4)" ("(1 / 4)" ++ new "cylinder1" "drilled")) "#cad drilled"
      "#cad cylinder1")
  gives env "a feature between two" part (.insert (cyl "base") "pin" "base" .one)
    (put (put part "-- the base" ("-- the base" ++ new "pin" "base")) "(← base) \\" "(← pin) \\")
    "pin"
  gives env "a feature between two that nothing takes" part (.insert (cyl "base") "pin" "base" .none)
    (put part "-- the base" ("-- the base" ++ new "pin" "base"))
  gives env "two features together" part (.insert (pair "∩" "base" "drilled") "" "" .none)
    (put part "(1 / 4)" s!"(1 / 4)\n\ndef both1 : Res Solid := {word}do return (← base) ∩ (← drilled)")
  refuses env "a name in use" part (.insert (cyl "base") "drilled" "base" .one) "used already"
  refuses env "a name of leancad" part (.insert (cyl "base") "block" "base" .one) "used already"
  refuses env "a name of a library" part (.insert (cyl "base") "ball" "base" .one) "library"
  refuses env "a word of Lean" part (.insert (cyl "base") "end" "base" .one) "not a name"
  refuses env "a name in two parts" part (.insert (cyl "base") "a.b" "base" .one) "not a name"
  refuses env "text in a name" part (.insert (cyl "base") "a : Nat := 1 --" "base" .one) "not a name"
  refuses env "a later feature as input" part (.insert (cyl "drilled") "" "base" .one) "below"
  -- arguments
  gives env "one number" part (.change "drilled"
      (cylinder "vec 1 1 (-1)" "vec 1 1 3" "1 / 4" "\\" "base"))
    (put part "/- y -/ 1 2)" "/- y -/ 1 3)")
  gives env "nothing" part (.change "drilled"
      (cylinder "vec 1 1 (-1)" "vec 1 1 2" "1 / 4" "\\" "base")) part
  gives env "a negative number gets brackets" part (.change "drilled"
      (cylinder "vec (-1) 1 (-1)" "vec 1 1 2" "1 / 4" "\\" "base"))
    (put part "(vec 1 1 (-1))" "(vec (-1) 1 (-1))")
  gives env "the sign" part (.change "drilled"
      (cylinder "vec 1 1 (-1)" "vec 1 1 2" "1 / 4" "∩" "base")) (put part ") \\ cyl" ") ∩ cyl")
  for (what, text, why) in [("a missing name", "vec 4 2 foo", "Unknown identifier"),
      ("a comment", "vec 4 2 1 -- x", "no comment"), ("two terms", "vec 4 2 1) (hi := vec 1 1 1", "more in it"), ("more commands", "1\n#eval 1", "one line"),
      ("an empty value", " ", "missing"), ("a hole", "_", "accept"), ("sorry", "vec 4 sorry 1", "of its own"),
      ("another type", "\"a\"", "accept"), ("a later definition", "have _ := drilled; let _ := base; vec 1 1 1", "below")] do
    refuses env what part (.change "base" (block "vec 0 0 0" text)) why
  -- names
  gives env "another name" part (.rename "base" "plate_1")
    (put (put (put part "def base" "def plate_1") "(← base)" "(← plate_1)") "∃ s, base" "∃ s, plate_1")
    "plate_1"
  refuses env "the name of another" part (.rename "base" "drilled") "used already, at line"
  refuses env "a name of a bound variable" part (.rename "base" "s") "used already"
  -- deleting
  refuses env "a feature in use" part (.delete "base" false) "used by drilled (line 9), has (line 12)"
  refuses env "a feature without an input" part (.delete "base" true) "no single input"
  gives env "the last feature" part (.delete "drilled" false)
    (put (put part ("\ndef drilled : Res Solid := do return (← base) \\ cylinder (vec 1 1 (-1)) \
      (vec 1 /- y -/ 1 2) (1 / 4)") "") "#cad drilled" "#cad base") "base"

run_cmd do
  let env ← getEnv
  -- the text of a person
  gives env "a named argument keeps its name" byHand
    (.change "Shop.plate" (block "vec 0 0 0" "vec side 3 1"))
    (put byHand "             2 1)" "             3 1)")
  gives env "a value with its lines and comments as it stands" byHand
    (.change "Shop.plate" (block "vec 0 0 0" "vec side\n             2 1")) byHand
  gives env "an argument over lines" byHand (.change "Shop.bored"
      (cylinder "vec 1 1 (-1)" "vec 1 1 2" "1/8" "\\" "Shop.plate"))
    (put byHand "(1/4)" "(1/8)")
  gives env "a call in code of its own" byHand (.change "Shop.own"
      (op "ball" #[arg "c" "vec 0 0 0", arg "r" "2"]))
    (put byHand "(vec 0 0 0) 1\n" "(vec 0 0 0) 2\n")
  refuses env "the shape of code of its own" byHand (.change "Shop.own"
      (op "ball" #[arg "c" "vec 0 0 0", arg "r" "2"] "∪" "Shop.bored")) "left to the text"
  refuses env "a definition with parameters" byHand (.change "Shop.two"
    (block "vec 0 0 0" "vec 1 1 1")) "not a solid"
  gives env "a name with uses in code" byHand (.rename "Shop.bored" "hole")
    (put (put (put byHand "def bored" "def hole") "← bored" "← hole") "Shop.bored" "Shop.hole")
    "Shop.hole"
  gives env "a name of a solid without Res" byHand (.rename "Shop.plate" "slab")
    (put byHand "plate" "slab")
  refuses env "a feature that code of its own uses" byHand (.delete "Shop.bored" true) "code of its own"
  refuses env "a feature that a function uses" byHand (.delete "Shop.plate" false) "two (line 18)"
  -- what Lean does not read, and what it does not resolve
  let bad := part ++ "\ndef x := base +\n"
  for e in [.rename "base" "b", .delete "drilled" false, .change "base" (block "vec 0 0 0" "vec 1 1 1")]
      do refuses env "a text with an error of syntax" bad e "Lean does not read"
  let lost := part ++ "\ndef x : Nat := missing drilled base\n"
  for e in [FeatureEdit.rename "drilled" "b", .delete "drilled" false] do
    refuses env "a use in a definition with an error" lost e "line 16"
  refuses env "a quoted name" (part ++ "\n#eval `drilled\n") (.rename "drilled" "b") "line 16"
  -- a comment inside what would go
  let inside := put part "(1 / 4)" "(1 /- why -/ / 4)"
  refuses env "a comment in the value that goes" inside (.change "drilled"
    (cylinder "vec 1 1 (-1)" "vec 1 1 2" "1 / 5" "\\" "base")) "comment"

run_cmd do
  let env ← getEnv
  -- recipes in floating point: another type, and an arrow where one is joined to a solid
  let floats (decl : String) (args : Array MakeArg) (sign input : String) : Make :=
    { op := decl, stem := decl, decl := "LeanKernel.Approx." ++ decl, sign, input, other := ""
      method := false, args }
  let thread (length : String) (hand := ".right") := floats "thread"
    #[arg "diameter" "10", arg "pitch" "3/2", arg "length" length,
      arg "hand" hand (hand == ".right") true, arg "plane" "Approx.flat" true true]
  let t := "open LeanKernel Solid

def base : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

#cad base
"
  let alone := put t "\n#cad base" "
def thread1 : Res Loft.Built := feature do Approx.thread 10 (3/2) 20

#cad base"
  gives env "a thread of its own" t (.insert (thread "20" "" "") "" "" .none) alone "thread1"
  let joined := put t "\n#cad base" "
def thread1 : Res Loft.Built :=
  feature do return (← base) ∪ (← Approx.thread 10 (3/2) 20 (hand := .left))

#cad base"
  gives env "a thread joined to a solid" t (.insert (thread "20" ".left" "∪" "base") "" "" .none)
    joined "thread1"
  gives env "another length" joined (.change "thread1" (thread "25" ".left" "∪" "base"))
    (put joined "(3/2) 20" "(3/2) 25")
  gives env "another name of a thread" alone (.rename "thread1" "m10") (put alone "thread1" "m10")
  gives env "a thread and a solid" alone (.insert (pair "\\" "base" "thread1") "" "" .none)
    (put alone "20\n" "20\n\ndef both1 : Res Loft.Built := feature do return (← base) \\ (← thread1)\n")
  refuses env "a round of a thread" joined (.insert (op "filletedOn" #[arg "edges"
      "[.edge \"base.top\" \"base.left\"]", arg "r" "1/4"] "" "thread1" (method := true)) "" "" .none)
    "cannot be changed"
  refuses env "a thread on a solid switched off" joined (.suppress "thread1" true) "approximate"

run_cmd do
  let env ← wordsEnv
  -- the words of features
  let t := "open LeanKernel Solid

def cube : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

def eased : Res Solid := feature do
  -- the edge
  (← cube).filletedOn [.edge \"cube.top\" \"cube.left\"] (1 / 4)

def core : Res Solid := feature do return (← eased) \\ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)

def halves : Res Bodies := feature do (← core).split (ball (vec 0 0 0) 1)

def said := \"cube.top\"

#cad halves -- all
"
  gives env "a name in the names of faces" t (.rename "cube" "box1")
    (put (put (put (put t "def cube" "def box1") "← cube" "← box1") "[.edge \"cube.top\"" "[.edge \
      \"box1.top\"") "\"cube.left\"" "\"box1.left\"")
  gives env "off" t (.suppress "eased" true)
    (put t "eased : Res Solid := " "eased : Res Solid := suppressed cube <| ")
  gives env "and on" (put t "eased : Res Solid := " "eased : Res Solid := suppressed cube <| ")
    (.suppress "eased" false) t
  refuses env "off twice" (put t "eased : Res Solid := " "eased : Res Solid := suppressed cube <| ")
    (.suppress "eased" true) "already"
  refuses env "the first feature off" t (.suppress "cube" true) "nothing would be left"
  refuses env "on, when it is on" t (.suppress "eased" false) "already"
  gives env "a step out of the middle" t (.delete "eased" true)
    (put (put t "\n\ndef eased : Res Solid := feature do\n  -- the edge\n  (← cube).filletedOn \
      [.edge \"cube.top\" \"cube.left\"] (1 / 4)" "") "(← eased)" "(← cube)")
  let split : Make :=
    { op := "split", stem := "split", decl := "LeanKernel.Bodies.split", sign := ""
      input := "halves", other := "", method := true, args := #[arg "tool" "ball (vec 1 1 1) 1"] }
  gives env "a method as the last step" t (.insert split "" "" .one)
    (put (put t "(ball (vec 0 0 0) 1)" "(ball (vec 0 0 0) 1)\n\ndef split1 : Res Bodies := feature do \
      (← halves).split (ball (vec 1 1 1) 1)") "#cad halves" "#cad split1")
  -- a feature as the tool of another
  let two := put t "\n#cad halves" "
def lid : Res Solid := feature do return ball (vec 0 0 0) 1

def core2 : Res Bodies := feature do (← halves).split (← lid) (only := [\"halves.inside\"])

def eased2 : Res Bodies := feature do
  (← core2).on \"halves.inside.core2.outside\" fun s => s.filletedOn [.around \"lid.wall\" 1] 1

#cad halves"
  gives env "a feature as an argument" two (.insert { split with args := #[arg "tool" "lid"] } "" "" .none)
    (put two "\"lid.wall\" 1] 1" "\"lid.wall\" 1] 1\n\ndef split1 : Res Bodies := feature do (← \
      halves).split (← lid)")
  gives env "a tool that is changed" two (.insert (cylinder "vec 0 0 0" "vec 1 0 0" "1" "∪" "lid") "bolt"
      "lid" .one)
    (put (put two "ball (vec 0 0 0) 1\n\ndef core2" "ball (vec 0 0 0) 1\n\ndef bolt : Res Solid := \
      feature do return (← lid) ∪ cylinder (vec 0 0 0) (vec 1 0 0) 1\n\ndef core2") "(← lid)" "(← bolt)"
      |> fun t => put t "return (← bolt)" "return (← lid)")
  gives env "a name inside the names of bodies" two (.rename "core2" "middle")
    (put two "core2" "middle")
  gives env "a name at the start of the names of bodies" two (.rename "halves" "parts")
    (put two "halves" "parts")
  gives env "nothing, of a tool and an argument with a name" two (.change "core2" { split with
    args := #[arg "tool" "(← lid)", arg "only" "[\"halves.inside\"]" (named := true)] }) two
  gives env "an argument that goes" two (.change "core2" { split with
    args := #[arg "tool" "lid", arg "only" "[]" (dflt := true) (named := true)] })
    (put two " (only := [\"halves.inside\"])" "")
  let on : Make :=
    { split with op := "on", decl := "LeanKernel.Bodies.on", input := "core2"
                 args := #[arg "_t" "\"a\"", arg "_change" "fun s => .ok (·)"] }
  refuses env "a dot of a function" two (.change "eased2" on) "of its own"
  refuses env "a solid joined to several bodies" two (.insert
    (cylinder "vec 0 0 0" "vec 1 0 0" "1" "∪" "halves") "" "" .none) "has several bodies"
  refuses env "a split of one solid off" two (.suppress "halves" true) "makes several bodies"
  gives env "a split of several bodies off" two (.suppress "core2" true)
    (put two "core2 : Res Bodies := " "core2 : Res Bodies := suppressed halves <| ")
  refuses env "a name of a face in a definition with an error"
    (two ++ "\ndef x : Res Solid := missing [.edge \"lid.wall\" \"cube.top\"]\n") (.rename "lid" "b")
    "line 24"
  -- the names of bodies
  unless featuresIn "core" "top.outside.core.inside" == [12] && featuresIn "top" "cube.top" == [] &&
      featuresIn "hole" "hole.3.wall" == [0] && featuresIn "base" "base" == [] do
    throwError "features in the names of faces and bodies"

/-! ### Random changes -/

/-- A random change of `src`, whose features are `names`. -/
def randomEdit (names : Array String) (n : Nat) : StateT StdGen CommandElabM FeatureEdit := do
  let pick (k : Nat) : StateT StdGen CommandElabM Nat := fun g => let (x, g) := randNat g 0 (k - 1); return (x, g)
  let any : StateT StdGen CommandElabM String := return names[← pick names.size]!
  let num : StateT StdGen CommandElabM String :=
    return #["1", "2", "(-1)", "(1 / 3)", "(2 + 1)"][← pick 5]!
  let size : StateT StdGen CommandElabM String := return s!"{(← pick 9) + 5}"
  let make (input : String) : StateT StdGen CommandElabM Make := do
    let sign := #["∪", "\\", "∩"][← pick 3]!
    if (← pick 2) == 0 then
      return block s!"vec {← num} {← num} {← num}" s!"vec {← size} {← size} {← size}" sign input
    return cylinder s!"vec {← num} 0 0" s!"vec {← num} 0 {← size}" "1 / 2" sign input
  match ← pick 6 with
  | 0 | 1 =>
    let after ← any
    return .insert (← make after) "" (if (← pick 2) == 0 then after else "")
      (#[Follow.one, .all, .none][← pick 3]!)
  | 2 => return .change (← any) (← make (← any))
  | 3 => return .rename (← any) s!"n{n}"
  | 4 => return .delete (← any) ((← pick 3) != 0)
  | _ => return .suppress (← any) ((← pick 2) == 0)

run_cmd do
  let env ← wordsEnv
  let start := part ++ "\n-- the end, without a last line break"
  let marks := ["/-! A part — « ∀ » -/", "/-- `has` is about the base. -/", "-- about the hole",
    "-- the end, without a last line break"]
  let mut done := 0
  let mut kinds : Array String := #[]
  for seed in [1:7] do
    let mut g := mkStdGen (seed * 7919)
    let mut src := start
    let mut history : Array (String × Array Ed) := #[]
    for n in [0:14] do
      let st ← process env src
      let f ← IO.ofExcept (← fileOf st.env {} st.infoState.trees.toArray)
      let names := f.cmds.flatMap fun c => c.decls.filterMap fun (d, _, _) =>
        if (gives? f.env d).isSome then some d.toString else none
      let (e, g') ← (randomEdit names n).run g
      g := g'
      match ← act env src e with
      | .error why => unless why.length > 8 do throwError "no reason"
      | .ok (new, a) =>
        done := done + 1
        kinds := kinds.push ((a.title.splitOn " ").headD "")
        for m in marks do
          unless (new.splitOn m).length == 2 do throwError "{a.title}: {m} is gone from\n{new}"
        -- what no edit touches is the same text
        let mut (i, shift) := (0, (0 : Int))
        for d in a.edits do
          let there := (Int.ofNat i + shift).toNat
          unless slice src i d.start == slice new there (there + (d.start - i)) do
            throwError "{a.title} changed more than it said"
          shift := shift + d.new.utf8ByteSize - (d.stop - d.start)
          i := d.stop
        history := history.push (src, a.edits)
        src := new
    -- the opposite of each change, from the last to the first
    for (before, es) in history.reverse do
      let mut (back, shift) := (#[], (0 : Int))
      for d in es do
        let there := (Int.ofNat d.start + shift).toNat
        back := back.push ⟨there, there + d.new.utf8ByteSize, slice before d.start d.stop⟩
        shift := shift + d.new.utf8ByteSize - (d.stop - d.start)
      src := applied src back 0 src.utf8ByteSize
      unless src == before do throwError "the way back differs:\n{src}\nfor\n{before}"
    unless src == start do throwError "the way back does not end at the start"
  unless done ≥ 25 do throwError "only {done} changes were made: {kinds}"
  IO.println s!"CAD features passed: {done} random changes"

end FeatureWrite
