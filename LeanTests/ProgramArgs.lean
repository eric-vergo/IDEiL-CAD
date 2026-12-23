/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Support.Args
import LeanTests.Support.Check

/-!
# The command line of the test programs

The rules of `LeanTests/Support/Args.lean` on a sample program, and that the list of `--help` of the
GUI test program names each variable that selects a part of it. `tests/build/start_cost.sh` starts
each test program without an argument, with an unknown option and with `--help`.
-/

namespace LeanTests.ProgramArgs

open LeanTests.Support

/-- The sample program. -/
def sample : Program where
  name := "sample"
  opts := [⟨"--one", "one"⟩, ⟨"--file FILE [K]", "a file"⟩, ⟨"--probe DIR FILE…", "a probe"⟩]
  env := [⟨"SAMPLE_ONLY=1", "a part"⟩]

/-- Whether `a` is a refusal whose reason has `part` in it. -/
def refusedWith (a : Asked) (part : String) : Bool :=
  match a with
  | .refused why => (why.splitOn part).length > 1
  | _ => false

/-- The names `IDEIL_…_ONLY` in a source text. -/
def onlyNames (text : String) : List String :=
  (text.splitOn "\"").filter fun w => w.startsWith "IDEIL_" && w.endsWith "_ONLY"

/-- Every check of this module; `check` counts one. -/
def run (check : Check) : IO Unit := do
  let go := [[], ["--all"], ["--one"], ["--file", "a"], ["--file", "a", "3"], ["--probe", "d"],
    ["--probe", "d", "a", "b", "--more"]]
  for args in go do
    check s!"test program: {args} is accepted" (sample.asked args == .go)
      s!"{repr (sample.asked args)}"
  check "test program: --help is the list, whatever follows it"
    (sample.asked ["--help"] == .help && sample.asked ["--help", "--one"] == .help) ""
  for (args, part) in [(["--two"], "unknown option --two"), (["one"], "unknown argument one"),
      (["--all", "--one"], "stands alone"), (["--one", "x"], "--one"), (["--file"], "FILE"),
      (["--file", "a", "3", "4"], "FILE"), (["--probe"], "DIR"), ([""], "unknown argument")] do
    check s!"test program: {args} is refused with its reason" (refusedWith (sample.asked args) part)
      s!"{repr (sample.asked args)}"
  let help := sample.help
  check "test program: --help names every option and variable"
    ((["--all", "--help"] ++ (sample.opts ++ sample.env).map (·.usage)).all fun u =>
      (help.splitOn u).length > 1) help
  let source : System.FilePath := "LeanTests/Gui.lean"
  let text ← try IO.FS.readFile source catch _ => pure ""
  let selectors := (text.splitOn "getEnv ").drop 1 |>.flatMap fun s =>
    onlyNames ((s.splitOn ")").headD "")
  let missing := selectors.filter fun n => (text.splitOn s!"{n}=1\"").length < 2
  check s!"test program: --help of the GUI test program names each selector of its parts \
      ({selectors.length})" (missing.isEmpty && selectors.length > 10) s!"{missing}"

end LeanTests.ProgramArgs
