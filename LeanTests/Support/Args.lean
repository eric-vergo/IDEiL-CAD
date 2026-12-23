/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The command line of a test program

A test program starts nothing by accident:

* `--help` lists what the program can run, and the program ends with exit code 0;
* `--all` runs everything;
* an option or an argument that is not in the program's list is refused with one line and exit
  code 2;
* a start that selects nothing, by an option or by the environment, is refused in the same way.

A program is described by a `Program`: its options and the variables that select a part of it. Its
`main` calls `argsAnswered?` first, and `nothingAsked?` after its own selections, directly before it
runs everything. The second call also refuses an option that is in the list and that no selection of
`main` took, so a program cannot take such an option for the whole suite.
-/

namespace LeanTests.Support

/-- An option of a test program, or a variable that selects a part of it. -/
structure Opt where
  /-- The name and what follows it: a word in capitals is required, one in `[…]` is not, and a last
  word that ends with `…` stands for any further words. -/
  usage : String
  /-- What it runs, for `--help`. -/
  doc : String

/-- The option's name. -/
def Opt.name (o : Opt) : String :=
  (o.usage.splitOn " ").headD ""

/-- Whether `n` words can follow the option's name. -/
def Opt.takes (o : Opt) (n : Nat) : Bool :=
  let words := (o.usage.splitOn " ").drop 1
  let open_ := words.any (·.endsWith "…")
  let least := (words.filter fun w => !w.startsWith "[" && !w.endsWith "…").length
  least ≤ n && (open_ || n ≤ words.length)

/-- What a test program can be asked to run. -/
structure Program where
  /-- The name of the program's file. -/
  name : String
  /-- Its options, without `--all` and `--help`. -/
  opts : List Opt := []
  /-- The variables that select a part of it. -/
  env : List Opt := []

/-- The usage of a program in one line. -/
def Program.usage (p : Program) : String :=
  s!"usage: {p.name} --all{if p.opts.isEmpty then "" else " | OPTION"} (--help lists what it runs)"

/-- The text of `--help`. -/
def Program.help (p : Program) : String :=
  let rows (os : List Opt) := os.map fun o => s!"  {o.usage}\n      {o.doc}"
  "\n".intercalate <|
    [p.usage, "", "  --all\n      everything", "  --help\n      this list"] ++ rows p.opts ++
      if p.env.isEmpty then [] else ["", "Selected by the environment:"] ++ rows p.env

/-- What a command line asks for. -/
inductive Asked where
  /-- The program goes on with its own selections. -/
  | go
  /-- The list of what there is. -/
  | help
  /-- Nothing that the program knows, with the reason. -/
  | refused (why : String)
  deriving Repr, BEq

/-- What `args` ask of the program `p`. -/
def Program.asked (p : Program) : List String → Asked
  | [] | ["--all"] => .go
  | "--help" :: _ => .help
  | a :: rest =>
    match p.opts.find? (·.name == a) with
    | some o => if o.takes rest.length then .go else .refused s!"{a} is used as: {o.usage}"
    | none => .refused <|
      if a == "--all" then "--all stands alone"
      else s!"unknown {if a.startsWith "-" then "option" else "argument"} {a}"

/-- Print the refusal of a command line; exit code 2. -/
def Program.refuse (p : Program) (why : String) : IO UInt32 := do
  IO.eprintln s!"{p.name}: {why}; {p.usage}"
  return 2

/-- The exit code when the command line is answered without a check: `--help`, or an option that the
program does not know. -/
def argsAnswered? (p : Program) (args : List String) : IO (Option UInt32) := do
  match p.asked args with
  | .go => return none
  | .help => IO.println p.help; return some 0
  | .refused why => return some (← p.refuse why)

/-- Before everything runs: the exit code of the refusal, unless `args` are `--all`, or are empty
while the environment selects a part (`selected`). -/
def nothingAsked? (p : Program) (args : List String) (selected : Bool := false) :
    IO (Option UInt32) := do
  if args == ["--all"] || (args.isEmpty && selected) then return none
  return some (← p.refuse
    (if args.isEmpty then "nothing is selected" else s!"nothing runs for {" ".intercalate args}"))

end LeanTests.Support
