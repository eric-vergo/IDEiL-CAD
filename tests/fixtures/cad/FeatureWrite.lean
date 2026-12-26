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
inductive FacePick where
  | face (a : String) (also : List String := []) (count : Nat := 1)
structure Bodies where
  list : List (String × Solid)
structure Cutter where
  solidFor : Option Box → Res Solid
instance : Coe Solid Cutter := ⟨fun s => ⟨fun _ => .ok s⟩⟩
def Bodies.on (b : Bodies) (t : String) (change : Solid → Res Solid) : Res Bodies :=
  if t.isEmpty then (change (.ball (vec 0 0 0) 1)).map fun _ => b else .ok b
def Bodies.onEach (b : Bodies) (l : List String) (change : Solid → Res Solid) : Res Bodies :=
  if l.isEmpty then .ok b else b.on \"\" change
def Res.whole (x : Res Solid) : Res Bodies := x.map fun s => ⟨[(\"\", s)]⟩
def Bodies.split (b : Bodies) (tool : Cutter) (only : List String := []) : Res Bodies :=
  if only.isEmpty then .ok ⟨b.list ++ (tool.solidFor none).toOption.toList.map ((\"\", ·))⟩ else .ok b
namespace Solid
def filletedOn (s : Solid) (edges : List EdgePick) (r : Surd) : Res Solid := .ok s
def chamferedOn (s : Solid) (edges : List EdgePick) (b : Bevel) (first : List FacePick := []) :
    Res Solid := .ok s
def copiedAround (s : Solid) (count : Nat) (angle : Rat := 360 / count)
    (without : List String := []) : Res Solid := .ok s
def split (s : Solid) (tool : Cutter) : Res Bodies := Bodies.split ⟨[(\"\", s)]⟩ tool
end Solid
end LeanKernel
"

/-- A sketch as it stands in a file, with the functions that make a solid of it. -/
def sketchWords : String := "structure Sketch where
  size : Nat
def Sketch.extrude (s : Sketch) (lo hi : LeanKernel.Surd) (deep : Bool := false) :
    LeanKernel.Res LeanKernel.Solid :=
  if s.size == 0 || deep then .ok (.ball (LeanKernel.vec 0 0 0) 1) else
    .ok (.block (LeanKernel.vec 0 0 lo) (LeanKernel.vec 1 1 hi))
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
    let value := s!"{word}do return (← {input}) ∪ cylinder (vec 0 0 0) (vec 4 2 1) (1 / 2)"
    let head := s!"def {name} : Res Solid :="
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
  let thread (length hand : String) := floats "thread"
    #[arg "diameter" "10", arg "pitch" "3/2", arg "length" length,
      arg "hand" hand (hand == ".right") true, arg "plane" "Approx.flat" true true]
  let t := "open LeanKernel Solid

def base : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

#cad base
"
  let alone := put t "\n#cad base" "
def thread1 : Res Loft.Built := feature do Approx.thread 10 (3/2) 20

#cad base"
  gives env "a thread of its own" t (.insert (thread "20" ".right" "" "") "" "" .none) alone
    "thread1"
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
    (put alone "20\n"
      "20\n\ndef both1 : Res Loft.Built := feature do return (← base) \\ (← thread1)\n")
  refuses env "a round of a thread" joined (.insert (op "filletedOn" #[arg "edges"
      "[.edge \"base.top\" \"base.left\"]", arg "r" "1/4"] "" "thread1" (method := true))
      "" "" .none)
    "cannot be changed"
  refuses env "a thread on a solid switched off" joined (.suppress "thread1" true) "approximate"

run_cmd do
  let env ← getEnv
  -- another place
  let t := "open LeanKernel Solid

/-- The body. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 9 9 1))

-- a pin,
-- on two lines
def pin : Res Solid := .ok (ball (vec 0 0 0) 1) -- behind it

def lid : Res Solid := do return (← base) ∪ cylinder (vec 1 1 0) (vec 1 1 4) 1

/-- With the pin. -/
def whole : Res Solid := do return (← lid) ∪ (← pin)
#cad whole
"
  let pin := "-- a pin,
-- on two lines
def pin : Res Solid := .ok (ball (vec 0 0 0) 1) -- behind it

"
  let lid := "def lid : Res Solid := do return (← base) ∪ cylinder (vec 1 1 0) (vec 1 1 4) 1

"
  gives env "a feature goes up, above the comment of another" t (.move "pin" "base" false)
    (put (put t pin "") "/-- The body. -/" (pin ++ "/-- The body. -/")) "pin"
  gives env "a feature goes down, with its comments" t (.move "pin" "lid" true)
    (put (put t pin "") lid (lid ++ pin)) "pin"
  gives env "to the place just above" t (.move "lid" "pin" false)
    (put (put t lid "") pin (lid ++ pin)) "lid"
  gives env "to the place that it has" t (.move "pin" "base" true) t "pin"
  gives env "beside itself" t (.move "pin" "pin" false) t "pin"
  refuses env "above what it uses" t (.move "lid" "base" false)
    "lid uses base (line 4), which would come after it"
  refuses env "below what uses it" t (.move "base" "lid" true)
    "lid (line 10) would come before base, and uses it"
  refuses env "the last one up" t (.move "whole" "pin" false)
    "whole uses pin (line 8), lid (line 10)"
  refuses env "a place that is no definition" t (.move "pin" "other" true) "not a definition"
  -- the first feature of the file, whose value holds its name; also in a file without another
  -- command before it
  if env.contains `LeanKernel.feature then
    let ball := "def one : LeanKernel.Res LeanKernel.Solid := LeanKernel.feature do \
      return LeanKernel.Solid.ball (LeanKernel.vec 0 0 0) 5\n"
    let block := "def two : LeanKernel.Res LeanKernel.Solid := LeanKernel.feature do \
      return LeanKernel.Solid.block (LeanKernel.vec 0 0 0) (LeanKernel.vec 1 1 8)\n"
    for head in ["", "open LeanKernel Solid\n\n"] do
      let (a, b) := (head ++ ball ++ "\n" ++ block, head ++ block ++ "\n" ++ ball)
      gives env "the first feature goes down" a (.move "one" "two" true) b "one"
      gives env "a feature goes to the top" a (.move "two" "one" false) b "two"
  let tight := put t "#cad whole" "def more := 1 #cad whole"
  refuses env "a definition that begins behind another on its line"
    (put t (lid ++ "/-- With")
      (lid.trimAsciiEnd.toString ++ " def tail : Res Solid := lid\n\n/-- With"))
    (.move "tail" "whole" true) "left to the text"
  gives env "a line with something behind the definition" tight (.move "pin" "lid" true)
    (put (put tight pin "") lid (lid ++ pin)) "pin"
  -- a scope that gives a name another meaning
  let walled := "open LeanKernel Solid

section
local notation \"R\" => (2 : Surd)
def disc : Res Solid := .ok (ball (vec 0 0 0) R)
end

def slab : Res Solid := .ok (block (vec 0 0 0) (vec 9 9 1))
"
  refuses env "out of the section whose words it uses" walled (.move "disc" "slab" true) "Lean"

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
  -- a solid beside the bodies, and one joined to one of them
  let bolt (sign : String) (bodies : Array String) : Make :=
    { cylinder "vec 0 0 0" "vec 1 0 0" "1" sign "halves" with bodies }
  if env.contains `LeanKernel.Bodies.withBody then
    let made ← act env two (.insert (bolt "+" #[]) "bolt" "" .none)
    let some (t, _) := made.toOption | throwError "a new body: {(match made with
      | .error e => e | _ => "")}"
    unless ((t.splitOn "\n").any (·.trimAscii.toString.endsWith
        "(← halves).withBody (cylinder (vec 0 0 0) (vec 1 0 0) 1)")) do throwError t
    let made ← act env two (.insert (bolt "\\" #[]) "bolt" "" .none)
    let some (t, _) := made.toOption | throwError "a cut from all bodies"
    unless (t.splitOn "(← halves).cutBy (cylinder (vec 0 0 0) (vec 1 0 0) 1)").length == 2 do
      throwError t
    let made ← act env two (.insert (bolt "∪" #["halves.inside"]) "bolt" "" .none)
    let some (t, _) := made.toOption | throwError "joined to one body"
    unless (t.splitOn "(← halves).joinTo \"halves.inside\" (cylinder (vec 0 0 0) (vec 1 0 0) 1)").length
        == 2 do throwError t
  -- a gear, and one in mesh with it as a second body
  let gear (teeth beside sign input : String) : Make :=
    { op := "gear", stem := "gear", decl := "LeanKernel.Gear.spur", sign, input, other := ""
      method := false
      args := #[arg "module" "2", arg "teeth" teeth, arg "width" "10",
        arg "bore" "5" false true, arg "pressure" "20" true true, arg "backlash" "0" true true,
        arg "beside" beside (beside == "0") true] }
  let bare := "open LeanKernel Solid\n\ndef lid : Res Solid := feature do return ball (vec 0 0 0) 1\n\n#cad lid\n"
  let made ← act env bare (.insert (gear "20" "0" "" "") "" "" .none)
  let some (one, _) := made.toOption | throwError "a gear: {(match made with
    | .error e => e | _ => "")}"
  unless (one.splitOn "def gear1 : Res Solid := feature do Gear.spur 2 20 10 (bore := 5)\n").length
      == 2 do throwError one
  let made ← act env one (.insert (gear "40" "20" "+" "gear1") "" "" .none)
  let some (pair, _) := made.toOption | throwError "a gear in mesh: {(match made with
    | .error e => e | _ => "")}"
  unless (pair.splitOn "Gear.spur 2 40 10 (bore := 5) (beside := 20)").length == 2 &&
      (pair.splitOn "withBody").length == 2 do throwError pair
  gives env "another number of teeth" pair (.change "gear2" (gear "30" "20" "+" "gear1"))
    (put pair "2 40 10" "2 30 10")
  gives env "a tool that is changed" two (.insert (cylinder "vec 0 0 0" "vec 1 0 0" "1" "∪" "lid") "bolt"
      "lid" .one)
    (put (put two "ball (vec 0 0 0) 1\n\ndef core2" "ball (vec 0 0 0) 1\n\ndef bolt : Res Solid := \
      feature do return (← lid) ∪ cylinder (vec 0 0 0) (vec 1 0 0) 1\n\ndef core2") "(← lid)" "(← bolt)"
      |> fun t => put t "return (← bolt)" "return (← lid)")
  gives env "a name inside the names of bodies" two (.rename "core2" "middle")
    (put two "core2" "middle")
  gives env "a name at the start of the names of bodies" two (.rename "halves" "parts")
    (put two "halves" "parts")
  -- the whole names of features and of bodies in the arguments of the functions that take them
  if env.contains `LeanKernel.Solid.setback then
    let gap := put two "\n#cad halves" "\ndef gap : Res Bodies := feature do (← eased2).setback \
      [\"halves\", \"core2\"] (1 / 10)\n\n#cad halves"
    gives env "a name in the features whose faces are set back" gap (.rename "core2" "middle")
      (put gap "core2" "middle")
    refuses env "a split whose body a step names" gap (.delete "core2" true)
      "names the body core2.outside"
    let bare := put (put gap "def eased2 : Res Bodies := feature do
  (← core2).on \"halves.inside.core2.outside\" fun s => s.filletedOn [.around \"lid.wall\" 1] 1

" "") "(← eased2)" "(← core2)"
    refuses env "the split whose faces are set back" bare (.delete "core2" true)
      "names of faces of core2"
    let nut := put two "\n#cad halves" "\ndef nut : Res Bodies := feature do \
      (← halves).withBody (ball (vec 9 9 9) 1)\n\ndef alone : Res Bodies := feature do \
      (← nut).keep [\"nut\"]\n\n#cad halves"
    gives env "a name of a new body" nut (.rename "nut" "cap") (put nut "nut" "cap")
  gives env "nothing, of a tool and an argument with a name" two (.change "core2" { split with
    args := #[arg "tool" "(← lid)", arg "only" "[\"halves.inside\"]" (named := true)] }) two
  gives env "an argument that goes" two (.change "core2" { split with
    args := #[arg "tool" "lid", arg "only" "[]" (dflt := true) (named := true)] })
    (put two " (only := [\"halves.inside\"])" "")
  let on : Make :=
    { split with op := "on", decl := "LeanKernel.Bodies.on", input := "core2"
                 args := #[arg "t" "\"a\"", arg "change" "fun s => .ok (·)"] }
  refuses env "a dot of a function" two (.change "eased2" on) "of its own"
  refuses env "a solid joined to several bodies" two (.insert
    (cylinder "vec 0 0 0" "vec 1 0 0" "1" "∪" "halves") "" "" .none) "has several bodies"
  if env.contains `LeanKernel.Res.whole then
    gives env "a split of one solid off" two (.suppress "halves" true)
      (put two "halves : Res Bodies := " "halves : Res Bodies := suppressed core.whole <| ")
  else refuses env "a split of one solid off" two (.suppress "halves" true) "makes several bodies"
  gives env "a split of several bodies off" two (.suppress "core2" true)
    (put two "core2 : Res Bodies := " "core2 : Res Bodies := suppressed halves <| ")
  refuses env "a name of a face in a definition with an error"
    (two ++ "\ndef x : Res Solid := missing [.edge \"lid.wall\" \"cube.top\"]\n") (.rename "lid" "b")
    "line 24"
  -- the names of bodies
  unless featuresIn "core" "top.outside.core.inside" == [12] && featuresIn "top" "cube.top" == [] &&
      featuresIn "hole" "hole.3.wall" == [0] && featuresIn "base" "base" == [] do
    throwError "features in the names of faces and bodies"

/-! ### Sketches, bodies, and values that several fields give -/

run_cmd do
  let env ← wordsEnv
  let word := if env.contains `LeanKernel.feature then "feature " else ""
  let first := sketchWords ++ "open LeanKernel Solid
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))
def plan : Sketch := ⟨1⟩ -- a sketch
def plan2 : Sketch := ⟨2⟩
#cad base
"
  let up (on hi : String) (sign := "") (input := "") : Make :=
    { op := "extrude", stem := "slab", decl := "Sketch.extrude", sign, input, other := ""
      method := false, args := #[arg "lo" "0", arg "hi" hi, arg "deep" "" true true], on }
  -- a sketch is a feature too, so the new one goes below the last sketch, or below the one selected
  gives env "a sketch drawn up at the end" first (.insert (up "plan" "5") "" "" .none)
    (put first "plan2 : Sketch := ⟨2⟩"
      s!"plan2 : Sketch := ⟨2⟩\n\ndef slab1 : Res Solid := {word}do plan.extrude 0 5\n") "slab1"
  let one := put first "plan : Sketch := ⟨1⟩ -- a sketch"
    s!"plan : Sketch := ⟨1⟩ -- a sketch\n\ndef slab1 : Res Solid := {word}do plan.extrude 0 5\n"
  gives env "a sketch drawn up at the end" first (.insert (up "plan" "5") "" "" .none)
    (put first "plan2 : Sketch := ⟨2⟩"
      s!"plan2 : Sketch := ⟨2⟩\n\ndef slab1 : Res Solid := {word}do plan.extrude 0 5\n") "slab1"
  gives env "a sketch drawn up" first (.insert (up "plan" "5") "" "plan" .none) one "slab1"
  gives env "a sketch joined to a feature" first (.insert (up "plan" "5" "∪" "base") "" "plan" .one)
    (put (put first "plan : Sketch := ⟨1⟩ -- a sketch"
      s!"plan : Sketch := ⟨1⟩ -- a sketch\n\ndef slab1 : Res Solid := {word}do return (← base) ∪ \
        (← plan.extrude 0 5)\n") "#cad base" "#cad slab1")
  refuses env "a sketch below the place" first (.insert (up "plan" "5") "" "base" .none)
    "plan stands below this place"
  refuses env "no sketch" first (.insert (up "base" "5") "" "" .none) "base is not a sketch"
  -- another height and another sketch; the input of a method call stays apart from its sketch
  let two := put one "#cad" "def slab2 : Res Solid := do return (← base) ∪ (← plan.extrude (deep := \
    true) 0 (5)) -- here\n#cad"
  gives env "another height" two (.change "slab1" (up "plan" "6")) (put two "0 5\n" "0 6\n")
  refuses env "a sketch that stands below" two (.change "slab1" (up "plan2" "5"))
    "plan2 stands below"
  gives env "another sketch, and a value that goes" two
    (.change "slab2" (up "plan2" "7" "\\" "slab1"))
    (put two "(← base) ∪ (← plan.extrude (deep := true) 0 (5))"
      "(← slab1) \\ (← plan2.extrude 0 7)")
  gives env "a sketch in front of a function" (put two "do plan.extrude 0 5" "do Sketch.extrude plan 0 5")
    (.change "slab1" (up "plan" "9")) (put two "do plan.extrude 0 5" "do Sketch.extrude plan 0 9")
  -- parts of several bodies
  let part := "open LeanKernel Solid
def cube : Res Solid := .ok (block (vec 0 0 0) (vec 4 4 4))
def lid : Res Solid := .ok (ball (vec 2 2 4) 1)
def top : Res Bodies := do (← cube).split (← lid)
#cad top
"
  let split (tool input : String) (only := "") : Make :=
    { op := "split", stem := "split", decl := "LeanKernel.Solid.split", sign := "", input
      other := "", method := true, several := "LeanKernel.Bodies.split"
      args := #[arg "tool" tool, arg "only" only only.isEmpty true] }
  let round (r : String) (bodies : Array String) (input := "top") : Make :=
    { op := "round", stem := "round", decl := "LeanKernel.Solid.filletedOn", sign := "", input
      other := "", method := true, bodies
      args := #[arg "edges" "[.edge \"cube.top\" \"cube.left\"]", arg "r" r] }
  let edges := "filletedOn [.edge \"cube.top\" \"cube.left\"]"
  let more (text : String) : String :=
    put part "(← lid)\n" s!"(← lid)\n\ndef {text}\n\n"
  gives env "a split of several bodies" part
    (.insert (split "lid" "top" "[\"top.inside\"]") "core" "" .one)
    (put (more s!"core : Res Bodies := {word}do (← top).split (← lid) (only := [\"top.inside\"])")
      "#cad top" "#cad core")
  let rounded := put (more s!"soft : Res Bodies :=\n  \
    {word}do (← top).on \"top.inside\" fun s => s.{edges} (1 / 2)") "#cad top" "#cad soft"
  gives env "a round of one body" part (.insert (round "1 / 2" #["top.inside"]) "soft" "" .one)
    rounded
  refuses env "a round of a part of several bodies" part (.insert (round "1" #[]) "" "" .one)
    "top has several bodies: pick those that change"
  refuses env "a body of one solid" part (.insert (round "1" #["a.b"] "cube") "" "" .none)
    "cube is one solid"
  gives env "another radius of a body" rounded (.change "soft" (round "1 / 3" #["top.inside"]))
    (put rounded "(1 / 2)" "(1 / 3)")
  let both := #["top.inside", "top.outside"]
  gives env "other bodies" rounded (.change "soft" (round "1 / 2" both))
    (put rounded "on \"top.inside\"" "onEach [\"top.inside\", \"top.outside\"]")
  gives env "one body again" (put rounded "on \"top.inside\"" "onEach [\"top.inside\", \"top.outside\"]")
    (.change "soft" (round "1 / 2" #["top.outside"])) (put rounded "top.inside" "top.outside")
  gives env "another name of a part with bodies" rounded (.rename "top" "halves")
    ("halves".intercalate (rounded.splitOn "top" |>.foldl (init := []) fun l t =>
      match l.reverse with
      | last :: before => if last.endsWith "cube." then (before.reverse ++ [last ++ "top" ++ t])
        else l ++ [t]
      | [] => [t]))
  -- an argument with an arrow in it for one without
  let plain := put part "split (← lid)" "split (ball (vec 0 0 0) 1)"
  for (a, b) in [("lid", "ball (vec 0 0 0) 1"), ("← .ok (ball (vec 0 0 0) 2)", "ball (vec 0 0 0) 1"),
      ("lid", "← .ok (ball (vec 0 0 0) 2)")] do
    let text (t : String) := put plain "(ball (vec 0 0 0) 1)" (if t == "lid" then "(← lid)" else s!"({t})")
    gives env "a tool with an arrow" (text a) (.change "top" (split b "cube")) (text b)
    gives env "a tool without one" (text b) (.change "top" (split a "cube")) (text a)
  -- names of faces of copies, and a name in the middle that is told and not changed
  for (t, places) in [("lid.wall", [0]), ("copies.2.lid.3.wall", [9]), ("copies.3-2.lid.wall", [11]),
      ("a.inside.lid.outside", [9]), ("lid.2.lid.wall", [0, 6]), ("wire.lid.2", []), ("cube.lid", []),
      ("lid", [])] do
    unless featuresIn "lid" t == places do throwError "lid in {t}: {featuresIn "lid" t}"
  -- names in other names: a tool that splits twice, and a face that a feature makes between others
  for (t, new) in [("right.lid.wall", "right.zed.wall"), ("other.lid.wall", "other.lid.wall"),
      ("round.lid:right&mid:top", "round.mid:top&zed:right"),
      ("round.lid:right&lid:top", "round.zed:right&zed:top"),
      ("copies.2.round.a:wall&lid:2:top", "copies.2.round.a:wall&zed:2:top"),
      ("round.lid&lid:lid", "round.lid&zed:lid"), ("hollow.lid:right", "hollow.zed:right"),
      ("lid.inside.lid.outside", "zed.inside.zed.outside"),
      ("round.right:lid:wall&up:top", "round.right:zed:wall&up:top"),
      ("lid.lid:top&mid:top", "zed.mid:top&zed:top"), ("round.é:lid&lid:é", "round.zed:é&é:lid")] do
    unless renamedIn "lid" "zed" t ["right"] == new do
      throwError "lid in {t}: {renamedIn "lid" "zed" t ["right"]}"
  let named := part ++ "def w : Res Bodies := do (← top).on \"wire.lid.2\" fun s => .ok s\n\
    def e := EdgePick.edge \"copies.2.lid.wall\" \"cube.lid\"\n"
  match ← act env named (.rename "lid" "cap") with
  | .error why => throwError why
  | .ok (t, a) =>
    let want := put (put named "copies.2.lid.wall" "copies.2.cap.wall") "def lid" "def cap"
    unless t == put want "(← lid)" "(← cap)" do throwError t
    unless a.note == "A text at line 6 still has the old name" do throwError a.note
  let picks (a b : String) := part ++ "def soft : Res Bodies := do (← top).on \"top.inside\" fun s => " ++
    "s.filletedOn [.edge \"soft." ++ a ++ "\" \"" ++ b ++ "\"] 1\n"
  -- (names that did not stand in their order come into it)
  for (old, new) in [("cube:top&lid:wall", "lid:wall&zed:top"), ("lid:wall", "lid:wall"),
      ("cube:top&cube:right", "zed:right&zed:top")] do
    gives env "a name inside the name of a face" (picks old "top.lid.wall") (.rename "cube" "zed")
      (put (put (picks new "top.lid.wall") "def cube " "def zed ") "(← cube)" "(← zed)")
  gives env "the name of a tool behind that of the split" (picks "lid:wall" "top.lid.wall")
    (.rename "lid" "cap") (put (put (picks "cap:wall" "top.cap.wall") "def lid" "def cap")
      "(← lid)" "(← cap)")
  match ← act env (picks "cube:top&soft:cube:right" "top.lid.wall") (.rename "cube" "zed") with
  | .error why => throwError why
  | .ok (_, a) => unless a.note == "The face at line 6 may have to be picked again" do throwError a.note
  -- words of leancad that the file has for other things
  let ownWords := "open LeanKernel\nnamespace Mine\ndef false : Bool := .true\n\
    def cube : Res Solid := .ok (.block (vec 0 0 0) (vec 9 9 9))\n\
    def _root_.LeanKernel.Solid.thinned (s : Solid) (_n : Nat) (_deep : Bool := Bool.false) : Res Solid := .ok s\n\
    def b : Res Solid := do (← cube).thinned 4 (_deep := false)\nend Mine\n"
  let thin (n : String) : Make := { op := "thinned", stem := "thinned", decl := "LeanKernel.Solid.thinned"
                                    sign := "", input := "Mine.cube", other := "", method := true
                                    args := #[arg "_n" n, arg "_deep" "false" true true] }
  gives env "a word of the file where the default stands" ownWords (.change "Mine.b" (thin "8"))
    (put ownWords "thinned 4" "thinned 8")
  -- a split of one solid stands for one body while it is off
  let off := put part "do (← cube)" "suppressed cube.whole <| do (← cube)"
  if env.contains `LeanKernel.Res.whole then
    gives env "a split of one solid off" part (.suppress "top" true) off
    gives env "a split of one solid on" off (.suppress "top" false) part
    gives env "another name of the input of a split that is off" off (.rename "cube" "die")
      ("die".intercalate (off.splitOn "cube"))
  -- an input that is no result
  let bare := "open LeanKernel Solid
def raw : Solid := block (vec 0 0 0) (vec 4 2 1)
def bored : Res Solid := do return raw \\ ball (vec 0 0 0) 1
#cad bored
"
  let bareOff := put bare "Res Solid := do" "Res Solid := suppressed (.ok raw) <| do"
  gives env "a feature of a plain solid off" bare (.suppress "bored" true) bareOff
  gives env "a feature of a plain solid on" bareOff (.suppress "bored" false) bare
  gives env "another name of a plain solid" bareOff (.rename "raw" "blank") (put bareOff "raw" "blank")
  -- a default that follows another argument
  if let some params := (env.find? `LeanKernel.Solid.copiedAround).map (·.type.bindingBody!) then
    let count := toString (if params.bindingName! == `axis then params.bindingBody!.bindingName!
      else params.bindingName!)
    let axis := if params.bindingName! == `axis then ".z " else ""
    let wheel := put part "def top" s!"def wheel : Res Solid := do (← lid).copiedAround {axis}6\ndef top"
    let copies (n : String) (others : Array MakeArg) : Make :=
      { op := "copies", stem := "copies", decl := "LeanKernel.Solid.copiedAround", sign := ""
        input := "lid", other := "", method := true, args := #[arg count n] ++ others }
    gives env "another count" wheel (.change "wheel" (copies "8" #[])) (put wheel "6\n" "8\n")

/-! ### What the rest of the file means -/

/-- The edits `es` of `src`, said to do `aim`, are refused with a sentence that has `part` in it. -/
def differs (env : Environment) (what src : String) (es : Array Ed) (aim : Aim) (part : String) :
    CommandElabM Unit := do
  let st ← process env src
  let f ← IO.ofExcept (← fileOf st.env {} st.infoState.trees.toArray)
  match ← ((meansTheSame es aim).run f).run with
  | .ok _ => throwError "{what}: not refused"
  | .error why => unless (why.splitOn part).length > 1 do throwError "{what}: {why}\nfor\n{part}"

run_cmd do
  let env ← wordsEnv
  let word := if env.contains `LeanKernel.feature then "feature " else ""
  let base := "def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))\n"
  -- a name that Lean records as a local one
  let mutual_ (outer : String) := "open LeanKernel Solid\n" ++ outer ++ "namespace N\nmutual\n" ++ base ++
    "def drilled : Res Solid := do return (← base) \\ ball (vec 0 0 0) 1\nend\nend N\n"
  refuses env "a use inside a mutual block, with another meaning"
    (mutual_ "def base : Res Solid := .ok (ball (vec 0 0 0) 1)\n") (.rename "N.base" "plate")
    "drilled would mean something else"
  refuses env "a use inside a mutual block, with none" (mutual_ "") (.rename "N.base" "plate")
    "Unknown identifier"
  -- names that Lean makes of the name, or reads twice
  refuses env "a field with the name of its value" ("open LeanKernel Solid\n" ++ base ++
    "structure Pair where\n  base : Res Solid\ndef p : Pair := { base }\n") (.rename "base" "plate")
    "would not accept p (line 5)"
  refuses env "a definition inside the feature" ("open LeanKernel Solid\ndef base : Res Solid := go\n\
    where go := .ok (ball (vec 0 0 0) 1)\ndef z := base.go\n") (.rename "base" "plate") "z (line 4)"
  -- the input has the name of a bound variable
  let bound (x : String) := "open LeanKernel Solid\ndef two : Res Bodies := .ok ⟨[]⟩\n\
    def base : Solid := block (vec 0 0 0) (vec 4 2 1)\ndef m : Solid := base \\ ball (vec 0 0 0) 1\n\
    def e : Res Bodies := feature do (← two).on \"two.inside\" fun " ++ x ++ " => .ok (" ++ x ++
    " ∪ m)\n"
  refuses env "a deleted feature under a variable with the name of its input" (bound "base")
    (.delete "m" true) "e would mean something else"
  gives env "a deleted feature under a variable" (bound "s") (.delete "m" true)
    (put (put (bound "s") "def m : Solid := base \\ ball (vec 0 0 0) 1\n" "") "∪ m" "∪ base")
  -- definitions that are private, or have a name like those that Lean makes
  let two := "open LeanKernel Solid\ndef base : Res Solid := .ok (ball (vec 0 0 0) 1)\nnamespace N\n\
    mutual\n" ++ base
  let hole (d : String) := d ++ " : Res Solid := do return (← base) \\ ball (vec 0 0 0) 1\n"
  for d in ["private def drilled", "def _drilled", "def match_1", "private def _drilled"] do
    refuses env s!"{d}: a use inside a mutual block" (two ++ hole d ++ "end\nend N\n")
      (.rename "N.base" "plate") "would mean something else"
    refuses env s!"{d}: a deleted feature under a variable with the name of its input"
      (put (bound "base") "def e" d) (.delete "m" true) "would mean something else"
    -- (and what is ordinary is done)
    let users := "open LeanKernel Solid\n" ++ base ++ hole d ++ "#cad base\n"
    gives env s!"{d}: another name of its input" users (.rename "base" "plate")
      (put users "base" "plate")
    let first := "def base : LeanKernel.Res LeanKernel.Solid := .ok (.ball (LeanKernel.vec 0 0 0) 1)\n\
      " ++ d ++ " := base\n#cad base\n"
    gives env s!"{d}: another name in the first command" first (.rename "base" "plate")
      (put first "base" "plate")
  let secret := "open LeanKernel Solid\ndef r : Surd := 9\nprivate def s : Res Solid := do\n  \
    let r : Surd := 2\n  return ball (vec 0 0 0) (r + 1)\n"
  let s := toString (mkPrivateName env `s)
  let radius (r : String) := op "ball" #[arg "c" "vec 0 0 0", arg "r" r]
  refuses env "a private feature, a value with the name of a local value" secret
    (.change s (radius "2 * r")) "r is a value of its own"
  gives env "a private feature" secret (.change s (radius "7")) (put secret "(r + 1)" "7")
  -- `#cad` with an option of its own, and commands that run a definition
  for show_ in ["#cad z", "#cad z -- shown", "#cad ball (vec 0 0 0) 1"] do
    let text := "open LeanKernel Solid\n" ++ base ++ "def z : Res Solid := .ok (ball (vec 0 0 0) 1)\n\
      set_option cad.timeout 60000 in\n" ++ show_ ++ "\n"
    gives env s!"a change before {show_} with an option" text
      (.change "base" (block "vec 0 0 0" "vec 9 9 9")) (put text "4 2 1" "9 9 9")
    gives env s!"a name before {show_} with an option" text (.rename "base" "plate")
      (put text "base" "plate")
  let last := "open LeanKernel Solid\n" ++ base ++ "set_option cad.timeout 60000 in\n#cad base\n"
  gives env "a name in `#cad` with an option" last (.rename "base" "plate") (put last "base" "plate")
  gives env "a step in front of `#cad` with an option" last (.insert (pair "∪" "base" "base") "" "" .one)
    (put (put last "4 2 1))\n" s!"4 2 1))\n\ndef both1 : Res Solid := {word}do return (← base) ∪ \
      (← base)\n\n") "#cad base" "#cad both1")
  let runs := "open LeanKernel Solid\n" ++ base ++ "def four : Nat := 4\n\
    set_option maxRecDepth 1000 in\n#eval four\nexample : four = 4 := by native_decide\n\
    run_cmd do if four != 4 then throwError \"no\"\n"
  gives env "a definition that later commands run" runs (.rename "base" "plate")
    (put runs "base" "plate")
  -- an argument that goes back to its default
  let slab (call : String) := "open LeanKernel Solid\nnamespace LeanKernel.Solid\n\
    def bar (_lo : Surd := 0) (_hi : Surd := 1) : Solid := ball (vec 0 0 0) 1\n\
    end LeanKernel.Solid\ndef s : Res Solid := .ok (" ++ call ++ ")\n"
  let toDefault := op "bar" #[arg "_lo" "0" true true, arg "_hi" "3"]
  gives env "a default in front of another argument" (slab "bar (_lo := 5) 3") (.change "s" toDefault)
    (slab "bar (_lo := 0) 3")
  gives env "a default behind the others" (slab "bar 3 (_hi := 5)")
    (.change "s" (op "bar" #[arg "_lo" "3", arg "_hi" "1" true true])) (slab "bar 3")
  let text := slab "bar (_lo := 5) 3"
  let k := ((text.splitOn " (_lo := 5)").headD "").utf8ByteSize
  let aim := Aim.changed `s toDefault #[(`_lo, true)] false #[]
  differs env "an argument that moves to another parameter" text #[⟨k, k + 11, ""⟩] aim
    "s would mean something else"
  -- a value that means a local name
  refuses env "a value with the name of a local value" "open LeanKernel Solid\ndef r : Surd := 9
def s : Res Solid := do\n  let r : Surd := 2\n  return ball (vec 0 0 0) (r + 1)\n"
    (.change "s" (op "ball" #[arg "c" "vec 0 0 0", arg "r" "r"])) "r is a value of its own"
  -- edits that do other things than they say
  let two := "open LeanKernel Solid\n" ++ base ++ "def x : Surd := 1\ndef y : Surd := x\n#cad base\n"
  let at_ (t : String) : Nat := ((two.splitOn t).headD "").utf8ByteSize
  let off := Aim.changed `base (block "vec 0 0 0" "vec 4 2 1") #[] false #[]
  for (what, e, part) in [("another value", (⟨at_ "1\ndef y", at_ "\ndef y", "2"⟩ : Ed), "x would mean"),
      ("another type", ⟨at_ "Surd := x", at_ " := x", "P3"⟩, "y (line 4)"),
      ("one more", ⟨at_ "def y", at_ "def y", "def w := 1\n"⟩, "a definition w more"),
      ("one less", ⟨at_ "def y", at_ "#cad", ""⟩, "y would not be in the file"),
      ("an argument that was not asked for", ⟨at_ "4 2 1", at_ " 2 1", "5"⟩, "base would mean")] do
    differs env what two #[e] off part
  -- a file that begins with a definition
  let whole := "import CadView\ndef base : LeanKernel.Res LeanKernel.Solid :=\n  \
    .ok (.ball (LeanKernel.vec 0 0 0) 1)\n#cad base\n\ndef same := base\n"
  gives env "a name in the first command" whole (.rename "base" "plate") (put whole "base" "plate")
  -- what still has the old name is said
  match ← act env ("open LeanKernel Solid\n" ++ base ++ "-- of base, not of database\n\
      /-- See `base`. -/\ndef z := base\n") (.rename "base" "plate") with
  | .error why => throwError why
  | .ok (_, a) => unless a.note == "A comment at line 3, 4 still has the old name" do throwError a.note
  -- a proof that takes too long is left out, and that is said
  let slow := "open LeanKernel Solid\n" ++ base ++
    "theorem t : base = base := by\n  run_tac IO.sleep 1500\n  rfl\n"
  let st ← process env slow
  let f ← IO.ofExcept (← fileOf st.env {} st.infoState.trees.toArray)
  match ← ((do
      let a ← rename `base "plate"
      let some aim := a.aim? | throw "no aim"
      meansTheSame a.edits aim (patience := 100) : W String).run f).run with
  | .error why => throwError why
  | .ok note => unless (note.splitOn "proof of t (line 3) was not tried").length > 1 do
    throwError "the note: {note}"
  -- a program of the file is not run again, and that is said; a definition that it makes is missing
  for word in ["run_cmd", "run_elab", "run_meta", "open Nat in\nrun_cmd"] do
    let ran := "open LeanKernel Solid\n" ++ base ++ word ++ " pure ()\n#eval! 1\n"
    let name := (word.splitOn "\n").getLastD ""
    match ← act env ran (.rename "base" "plate") with
    | .error why => throwError why
    | .ok (_, a) => unless a.note == s!"Not run again with this change, so not checked: {name} (line 3)" do
      throwError "the note: {a.note}"
  refuses env "a definition that a program makes" ("open LeanKernel Solid\n" ++ base ++
    "open Lean in\nrun_cmd Elab.Command.elabCommand (← `(def $(mkIdent `made) := 1))\n")
    (.rename "base" "plate") "made would not be in the file"

/-! ### A split of one body, and of several -/

run_cmd do
  let env ← wordsEnv
  let word := if env.contains `LeanKernel.feature then "feature " else ""
  let half (n v : String) := s!"def {n} : Res Solid := .ok (halfSpace (vec {v}) (-1))\n"
  let head := "open LeanKernel Solid\n" ++ half "a" "0 0 1" ++ half "b" "0 1 0" ++ half "c" "1 0 0" ++
    "def cube : Res Solid := .ok (block (vec 0 0 0) (vec 9 9 9))\n"
  let first := "def s1 : Res Bodies := do (← cube).split (← a)\n"
  let second := "def s2 : Res Bodies := do (← s1).split (← b)\n"
  let text := head ++ first ++ second
  let split (tool : String) := op "split" #[arg "tool" tool] "" "cube" true
  gives env "the first of two splits goes" (text ++ "#cad c\n") (.delete "s1" true)
    (head ++ "def s2 : Res Bodies := do (← cube).split (← b)\n#cad c\n")
  let made := s!"\ndef split1 : Res Bodies := {word}do (← cube).split (← c)\n\n"
  gives env "a split in front of a split" (text ++ "#cad c\n") (.insert (split "c") "" "cube" .one)
    (head ++ made ++ put first "cube" "split1" ++ second ++ "#cad c\n")
  -- a step that names a body, whose name would be another
  for (step, e) in [("(← s2).split (← c) (only := [\"s1.inside.s2.inside\"])", "s3 (line 8)"),
      ("(← s2).on \"s1.inside.s2.inside\" fun s => .ok s", "s3 (line 8)")] do
    let t := text ++ "def s3 : Res Bodies := do " ++ step ++ "\n"
    let part := e ++ " names the body s1.inside.s2.inside"
    refuses env "the first split, with a body of it named" t (.delete "s1" true) part
    refuses env "a split in front, with a body named" t (.insert (split "c") "" "cube" .one) part
  let noted := text ++ "#cad c\ndef nm := \"s1.inside.s2.inside\"\n"
  for e in [FeatureEdit.delete "s1" true, .insert (split "c") "" "cube" .one] do
    match ← act env noted e with
    | .error why => throwError why
    | .ok (_, a) => unless (a.note.splitOn "The text at line 9 may name a body").length > 1 do
      throwError "the note: {a.note}"
  -- the bodies that a split gets, or its tool, are not those that were asked for
  let at_ (t : String) : Nat := ((text.splitOn t).headD "").utf8ByteSize
  let gone : Ed := ⟨at_ "def s1", at_ "def s2", ""⟩
  let aim := Aim.gone `s1 `cube #[`s2]
  let input : Ed := ⟨at_ "s1).split", at_ ").split (← b)", "cube"⟩
  for (what, e) in [("another tool", (⟨at_ "b)\n", at_ "b)\n" + 1, "c"⟩ : Ed)),
      ("an argument of its own", ⟨at_ "(← b)", at_ "(← b)" + "(← b)".utf8ByteSize,
        "(← b) |>.bind (·.split (← b))"⟩)] do
    differs env what text #[gone, input, e] aim "s2 would mean something else"
  differs env "another input" text #[gone, { input with new := "c" }] aim
    "s2 would mean something else"
  differs env "a user that nobody named" text #[gone, input] (.gone `s1 `cube #[])
    "s2 would mean something else"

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
  match ← pick 7 with
  | 0 | 1 =>
    let after ← any
    return .insert (← make after) "" (if (← pick 2) == 0 then after else "")
      (#[Follow.one, .all, .none][← pick 3]!)
  | 2 => return .change (← any) (← make (← any))
  | 3 => return .rename (← any) s!"n{n}"
  | 4 => return .delete (← any) ((← pick 3) != 0)
  | 5 => return .move (← any) (← any) ((← pick 2) == 0)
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
