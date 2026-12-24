/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Write
import CadView

/-!
# The writer of features on texts

Every action of `CadView.Cad.Write` is applied to texts as people and commands write them: the new
text is compared with the text that is expected, and it is elaborated.
-/

namespace LeanKernel
end LeanKernel

open Lean Elab CadView.Cad.Write

/-- The file of the text `src` after the imports of this file, with the errors that Lean gives. -/
def readFile (src : String) : Command.CommandElabM (File × Array String) := do
  let env ← getEnv
  let ctx := Parser.mkInputContext src "<part>"
  let opts : Options := ({} : Options).setBool `cad.evaluate false
  let st := { Command.mkState env {} opts with infoState.enabled := true }
  let s ← IO.processCommands ctx {} st
  let errors ← s.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .error then return some (← m.toString) else return none
  match ← fileOf s.commandState.env opts s.commandState.infoState.trees.toArray with
  | .ok f => return (f, errors.toArray)
  | .error e => throwError "{e}"

/-- The text after the action `e` on `src`, with what the answer says. -/
def act (src : String) (e : FeatureEdit) : Command.CommandElabM (Except String (String × Answer)) := do
  let (f, _) ← readFile src
  match ← ((answer e).run f).run with
  | .error why => return .error why
  | .ok a => return .ok (applied f.src a.edits 0 f.src.utf8ByteSize, a)

def show_ (src : String) (e : FeatureEdit) : Command.CommandElabM Unit := do
  match ← act src e with
  | .error why => IO.println s!"REFUSED {why}"
  | .ok (t, a) => IO.println s!"== {a.title} | {a.select} | {a.note}\n{t}"; let (_, e) ← readFile t; IO.println s!"errors {e}"

def arg (param text : String) (named := false) (dflt := false) : MakeArg := ⟨param, text, named, dflt⟩
def blockMake (lo hi : String) (sign := "") (input := "") : Make :=
  { op := "block", stem := "block", decl := "LeanKernel.Solid.block", sign, input, other := "", method := false, args := #[arg "lo" lo, arg "hi" hi] }
def cyl (p q r : String) (sign := "") (input := "") : Make :=
  { op := "cylinder", stem := "cylinder", decl := "LeanKernel.Solid.cylinder", sign, input, other := "", method := false, args := #[arg "p" p, arg "q" q, arg "r" r] }

def part := "/-! part -/

open LeanKernel Solid

/-- The body, base of all. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1)) -- the base

def drilled : Res Solid := do return (← base) \\ (cylinder (vec 1 1 (-1)) (vec 1 /- y -/ 1 2) (1 / 4))

/-- About the base. -/
@[cad_proves base]
theorem has : ∃ s, base = .ok s ∧ s.holds (vec 1 1 0) = true := ⟨_, rfl, by decide +kernel⟩

#cad drilled
"
run_cmd show_ "open LeanKernel Solid\n" (.insert (blockMake "vec 0 0 0" "vec 4 2 1") "" "" .one)
run_cmd show_ "/-! x -/\n" (.insert (blockMake "vec 0 0 0" "vec 4 2 1") "" "" .one)
run_cmd show_ part (.insert (cyl "vec 0 0 0" "vec 4 2 1" "1/2" "∪" "drilled") "" "" .one)
run_cmd show_ part (.insert (cyl "vec 0 0 0" "vec 4 2 1" "1/2" "∪" "base") "" "base" .one)
run_cmd show_ part (.change `drilled.toString (cyl "vec 1 1 (-1)" "vec 1 1 3" "1/3" "\\" "base"))
run_cmd show_ part (.change `drilled.toString (cyl "vec 1 1 (-1)" "vec 1 1 2" "1/4" "∩" "base"))
run_cmd show_ part (.change `drilled.toString (cyl "vec 1 1 (-1)" "vec 1 1 2" "1/4"))
run_cmd show_ part (.rename "base" "plate")
run_cmd show_ part (.rename "base" "drilled")
run_cmd show_ part (.delete "base" true)
run_cmd show_ part (.delete "drilled" false)
