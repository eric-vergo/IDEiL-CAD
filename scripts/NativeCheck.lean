/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Json

/-!
# The test programs with a checked copy of the C layer

`lean --run scripts/NativeCheck.lean PROGRAM…` links each named program of `.lake/build/bin` a
second time, into `.lake/checked/bin`, with the C and Objective-C files of `c/` compiled by the
address checker and the undefined-behaviour checker of the system's clang. `scripts/native-check.sh`
calls it and runs the results; `docs/HARDENING.md` says what this covers.

It writes under `.lake/checked` only. Lake does not know of these files: the lakefile has no target
for them, and no program, object or flag of the ordinary build changes.

The commands are those that Lake recorded in the trace of each object, archive and program, so the
flags of a file are never written down twice. Changed are:

* an object: `-O1 -g` for `-O2`, a warning is no error, the flags of the checkers, and
  `tests/build/checked_lean.h` ahead of a file that takes Lean objects;
* an archive: its checked objects;
* a program: its checked objects and archives, the runtime library of the checkers, and one more
  object with the checkers' options. The options are compiled in because the programs start others
  of their kind with an environment of their own.
-/

open Lean System

namespace NativeCheck

/-- The folder of the checked copies. -/
def outDir : FilePath := ".lake" / "checked"

/-- The checkers' flags for an object. A report of the undefined-behaviour checker lets the program
go on, so that one run shows all of them; a report of the address checker ends it. The checkers'
own record of a file's name keeps its last two parts, so the toolchain's folder is not in the
program. -/
def checkFlags : Array String :=
  #["-O1", "-g", "-Wno-error", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
    "-fsanitize-undefined-strip-path-components=-2"]

/-- Options of both checkers. Reports go to files in `reports`, one per process, since a test
program may drop what a child writes to its standard error. The runtime of Lean sets a signal stack
for each thread and frees it itself; with `use_sigaltstack` the address checker would free it once
more. -/
def optionsSource (reports : FilePath) : String :=
  let shared := s!"external_symbolizer_path=/usr/bin/atos:log_path={reports / "report"}"
  let f (name text : String) :=
    s!"__attribute__((visibility(\"default\"), used)) const char *{name}(void) " ++
      "{ return " ++ text.quote ++ "; }\n"
  f "__asan_default_options" s!"use_sigaltstack=0:{shared}" ++
    f "__ubsan_default_options" s!"print_stacktrace=1:{shared}"

/-- Runs `cmd` and ends with its messages when it fails. -/
def exec (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) :
    IO String := do
  let r ← IO.Process.output { cmd, args, env }
  if r.exitCode != 0 then
    throw (IO.userError s!"{cmd} {" ".intercalate args.toList}\n{r.stdout}{r.stderr}")
  return r.stdout

/-- A command that Lake ran, and the folder of the package it ran for. -/
structure Recorded where
  /-- The variables set for the command. -/
  env : Array (String × Option String)
  /-- The program. -/
  cmd : String
  /-- Its arguments, those of a response file in their place. -/
  args : Array String

/-- The arguments in a response file of Lake: one on each line, in quotation marks. -/
def readRsp (file : FilePath) : IO (Array String) := do
  let mut out := #[]
  for l in (← IO.FS.readFile file).splitOn "\n" do
    if l.isEmpty then continue
    let .ok (.str s) := Json.parse l | throw (IO.userError s!"{file}: cannot read {l}")
    out := out.push s
  return out

/-- The command that built `file` (`.lake/build/…`), from its trace, as if it had run in `root`: a
build folder that was copied from another checkout names that one. -/
def recorded (root file : FilePath) : IO Recorded := do
  let trace := FilePath.mk s!"{file}.trace"
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile trace))
  let log := (json.getObjValAs? (Array Json) "log").toOption.getD #[]
  let some line := log.findSome? fun m =>
      match m.getObjValAs? String "message" with
      | .ok s => if s.startsWith ".> " && (s.splitOn file.toString).length > 1 then some s else none
      | .error _ => none
    | throw (IO.userError s!"{trace} has no command: remove {file} and build it again")
  let words := ((line.drop 3).toString.splitOn " ").toArray
  let some target := words.find? (·.endsWith s!"/{file}")
    | throw (IO.userError s!"{trace}: no output in the command")
  let old := (target.dropEnd (file.toString.length + 1)).toString
  let here (s : String) : String := s.replace s!"{old}/" s!"{root}/"
  let sets := words.takeWhile (·.contains '=')
  let mut args := #[]
  for w in words.extract (sets.size + 1) words.size do
    if w.startsWith "@" then args := args ++ (← readRsp (here (w.drop 1).toString))
    else args := args.push w
  return {
    env := sets.map fun s =>
      let parts := s.splitOn "="
      (parts.headD "", some ("=".intercalate (parts.drop 1)))
    cmd := words[sets.size]!, args := args.map here }

/-- The part of `path` after `<root>/`, or `none` when it is elsewhere. -/
def under (root : FilePath) (path : String) : Option String :=
  if path.startsWith s!"{root}/" then some (path.drop (root.toString.length + 1)).toString else none

/-- Whether `path` is an object of `c/`, or an archive with a trace that holds only such objects. -/
partial def ours (root : FilePath) (path : String) : IO Bool := do
  let some p := under root path | return false
  if p.startsWith ".lake/build/c/" && p.endsWith ".o" then return true
  unless p.startsWith ".lake/build/" && p.endsWith ".a" do return false
  unless ← FilePath.pathExists s!"{p}.trace" do return false
  let r ← recorded root p
  (r.args.filter (·.endsWith ".o")).allM (ours root)

/-- The checked copies made so far. -/
abbrev Done := IO.Ref (Std.HashMap String String)

/-- The checked copy of the object or archive `path` (`ours`), made the first time. -/
partial def checked (root : FilePath) (done : Done) (path : String) : IO String := do
  if let some c := (← done.get)[path]? then return c
  let some p := under root path | throw (IO.userError s!"{path} is not in {root}")
  let r ← recorded root p
  let out := (root / outDir / "obj" / (FilePath.mk path).fileName.get!).toString
  if p.endsWith ".a" then
    let objs ← (r.args.filter (·.endsWith ".o")).mapM (checked root done)
    if ← FilePath.pathExists out then IO.FS.removeFile out
    let _ ← exec r.cmd (#["rcs", out] ++ objs)
  else
    let args := r.args.map fun a => if a == path then out else a
    -- a file that takes Lean objects reads their bytes through copies that the checker knows
    let lean := if args.any (·.endsWith "/include") then
      #["-include", (root / "tests" / "build" / "checked_lean.h").toString] else #[]
    let _ ← exec r.cmd (args ++ checkFlags ++ lean) r.env
  done.modify (·.insert path out)
  return out

/-- Links the checked copy of `.lake/build/bin/<name>`, or of `.lake/build/lib/<name>` when the name
ends with `.dylib`; the checked objects of `c/` in it. -/
def link (root : FilePath) (done : Done) (runtime options name : String) : IO Nat := do
  let lib := name.endsWith ".dylib"
  let place := if lib then "lib" else "bin"
  let r ← recorded root (FilePath.mk ".lake" / "build" / place / name)
  let old := (root / ".lake" / "build" / place / name).toString
  let out := root / outDir / place / name
  let mut args := #[]
  let mut n := 0
  for a in r.args do
    if a == old then args := args.push out.toString
    else if ← ours root a then
      args := args.push (← checked root done a)
      n := n + 1
    else args := args.push a
  if n == 0 then throw (IO.userError s!"{name}: nothing of c/ is linked into it")
  args := args.push runtime
  unless lib do args := args ++ #[options, s!"-Wl,-rpath,{(FilePath.mk runtime).parent.get!}"]
  let rsp := s!"{out}.rsp"
  IO.FS.writeFile rsp ("\n".intercalate (args.map (·.quote)).toList ++ "\n")
  let _ ← exec r.cmd #[s!"@{rsp}"] r.env
  return n

/-- Links the checked copy of each program named in `names`. -/
def main (names : List String) : IO UInt32 := do
  let root ← IO.currentDir
  for d in ["obj", "bin", "lib", "reports"] do IO.FS.createDirAll (outDir / d)
  let res := (← exec "cc" #["-print-resource-dir"]).trimAscii.toString
  let runtime := s!"{res}/lib/darwin/libclang_rt.asan_osx_dynamic.dylib"
  unless ← FilePath.pathExists runtime do
    throw (IO.userError s!"the system's clang has no checker runtime: {runtime}")
  let src := outDir / "obj" / "options.c"
  IO.FS.writeFile src (optionsSource (root / outDir / "reports"))
  let options := (root / outDir / "obj" / "options.o").toString
  let _ ← exec "cc" #["-c", src.toString, "-o", options]
  let done : Done ← IO.mkRef {}
  for name in names do
    let n ← link root done runtime options name
    IO.println s!"{name}: linked with {n} checked objects and archives"
  -- the libraries beside the programs that have nothing of `c/` in them, by links
  for d in ["lib", "lean-libs"] do
    IO.FS.createDirAll (outDir / d)
    for e in ← (FilePath.mk ".lake" / "build" / d).readDir do
      let there := outDir / d / e.fileName
      if !(← there.pathExists) then
        let _ ← exec "ln" #["-sfn", (root / e.path).toString, there.toString]
  let files := (← done.get).keys.filter (·.endsWith ".o")
  IO.println s!"{files.length} files of c/ compiled with the checkers"
  return 0

end NativeCheck

/-- The program's entry. -/
def main (names : List String) : IO UInt32 := NativeCheck.main names
