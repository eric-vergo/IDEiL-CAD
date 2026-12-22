/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean

/-!
# Native signatures

Run with the pinned Lean after the reach targets build. Read native declarations from generated
C for tracked modules. Compile the product and test implementations separately with a forced
header. Check the exported names as well because a prototype does not require a definition.
Every binding that the library `Ideil` uses must be defined in the static library `libideil_c`:
the manual links that library and has stand-ins only for the bindings under `IdeilGui/`.
-/

open System

/-- Read generated prototypes, including copies in callers. All copies must agree. -/
private def prototypes (files : Array String) : IO (Array (String × String)) := do
  if files.isEmpty then throw <| IO.userError "missing generated C"
  let text ← IO.Process.run { cmd := "grep", args := #["-hE",
    "^[[:alnum:]_*]+ ideil_[[:alnum:]_]+\\("] ++ files }
  let mut result := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let [ret, name] := ((line.takeWhile (· != '(')).toString.splitOn " ")
      | throw <| IO.userError line
    unless (ret == "lean_object*" || ret == "size_t") && line.endsWith ");" do
      throw <| IO.userError s!"unexpected native declaration: {line}"
    -- An empty parameter list permits extra arguments in older C dialects.
    let decl := line.replace "();" "(void);"
    if let some (_, other) := result.find? (·.1 == name) then
      unless decl == other do throw <| IO.userError s!"conflicting declarations: {decl} {other}"
    else
      result := result.push (name, decl)
  if result.isEmpty then throw <| IO.userError "no native bindings"
  return result

/-- Use tracked paths to exclude orphaned build outputs. Lean source spelling is immaterial. -/
private def writeHeader (dir ir : FilePath) (files : List String) : IO (Array String) := do
  let mut generated := #[]
  for file in files do
    if file.isEmpty || file == "lakefile.lean" then continue
    let path := ir / (FilePath.mk file).withExtension "c"
    if ← path.pathExists then generated := generated.push path.toString
  let imports ← prototypes generated
  IO.FS.writeFile (dir / "imports.h") ("#include <lean/lean.h>\n" ++
    String.intercalate "\n" (imports.toList.map Prod.snd) ++ "\n")
  return imports.map Prod.fst

/-- Every wrapper marked for export must have a generated declaration, even if unused. -/
private def exports (text : String) (names : Array String) : Except String (Array String) := do
  let mut result := #[]
  for definition in (text.splitOn "LEAN_EXPORT").drop 1 do
    let words := (definition.takeWhile (· != '(')).toString.splitToList Char.isWhitespace
    let [_, name] := words.filter (!·.isEmpty)
      | throw s!"unknown export: {definition.take 100}"
    unless names.contains name do throw s!"no generated declaration for {name}"
    result := result.push name
  return result

/-- Compile one native file and return its external definitions or the compiler diagnostics. -/
private def compile (dir src : FilePath) (flags : Array String) :
    IO (Except String (List String)) := do
  let obj := (dir / "wrapper.o").toString
  let args := #["-O2", "-fPIC", "-Werror", "-I", ((← IO.appDir) / ".." / "include").toString,
    "-I", "c", "-include", (dir / "imports.h").toString, "-c", src.toString, "-o", obj] ++ flags
  let out ← IO.Process.output { cmd := "cc", args }
  if out.exitCode != 0 then return .error out.stderr
  let names ← IO.Process.run { cmd := "nm", args := #["-gjU", obj] }
  return .ok ((names.splitOn "\n").map fun s => (s.dropPrefix "_").toString)

/-- Compile an import with two spaces after the attribute name. Its unused native argument
must still cause a conflict, and omitting its generated declaration must fail coverage. -/
private def formatting (dir : FilePath) : IO Unit := do
  let source := dir / "Binding.lean"
  let ir := dir / "Binding.c"
  IO.FS.writeFile source
    "@[extern  \"ideil_binding\"] opaque binding (path : @& String) : IO Bool\n"
  let _ ← IO.Process.run {
    cmd := ((← IO.appDir) / "lean").toString,
    args := #["-j1", s!"--root={dir}", "-c", ir.toString, source.toString] }
  let names ← writeHeader dir dir ["Binding.lean"]
  unless names == #["ideil_binding"] do throw <| IO.userError "missed formatted binding"
  let wrapper := "LEAN_EXPORT lean_obj_res ideil_binding(b_lean_obj_arg p, lean_obj_arg w) \
    { return lean_io_result_mk_ok(lean_box(0)); }"
  let .error "no generated declaration for ideil_binding" := exports wrapper #[]
    | throw <| IO.userError "missed unbound export"
  let src := dir / "binding_wrapper.c"
  IO.FS.writeFile src wrapper
  let .error msg ← compile dir src #[] | throw <| IO.userError "missed extra native argument"
  unless msg.contains "conflicting types for 'ideil_binding'" do throw <| IO.userError msg

/-- Check type errors by diagnostic and a removed definition by its missing object symbol. -/
private def mutations (dir : FilePath) (file text : String) (flags : Array String) : IO Unit := do
  let cases := #[
    ("ideil_sys.c", "ideil_sys_pipe", "(void)", "(lean_obj_arg w)"),
    ("ideil_sys.c", "ideil_sys_lseek", "(uint64_t fd, uint64_t", "(uint64_t fd, int64_t"),
    ("ideil_sys.c", "ideil_sys_pipe", "(void)", ""),
    ("ideil_gui_nohooks.c", "ideil_gui_webview_query", "(uint32_t", "(uint64_t")]
  for (path, name, before, after) in cases do
    if file != path then continue
    let src := dir / file
    let replacement := if after.isEmpty then "missing" ++ name ++ before else name ++ after
    IO.FS.writeFile src (text.replace (name ++ before) replacement)
    match ← compile dir src flags with
    | .error msg =>
      unless !after.isEmpty && msg.contains s!"conflicting types for '{name}'" do
        throw <| IO.userError msg
    | .ok names =>
      unless after.isEmpty && !names.contains name do
        throw <| IO.userError s!"missed change to {name} in {file}"

/-- Exercise the bounded copy without IOKit. Verify which GUI links the device reader. -/
private def controller (dir build : FilePath) : IO Unit := do
  let path := (dir / "ring").toString
  let _ ← IO.Process.run {
    cmd := "cc", args := #["-Werror", "tests/build/ndof_ring.c", "-o", path] }
  let _ ← IO.Process.run { cmd := path }
  for name in ["ideil-gui", "ideil-gui-product", "ideil-gui-test", "ideil-fuzz"] do
    let binary := (build / "bin" / name).toString
    let imports ← IO.Process.run { cmd := "nm", args := #["-u", binary] }
    unless imports.contains "_IOHID" == (name == "ideil-gui-product") do
      throw <| IO.userError s!"unexpected HID imports in {name}"
    if name == "ideil-gui" then
      let symbols ← IO.Process.run { cmd := "nm", args := #["-gjU", binary] }
      unless symbols.contains "_ideil_gui_ndof" && !symbols.contains "_ideil_ndof" do
        throw <| IO.userError "missing stand-in for the multi-axis reader"
  IO.println "Controller ring and GUI reader links passed"

/-- The names of `names` that the symbols `defined` (one a line, as `nm -gjU` prints them) lack. -/
private def undefinedIn (defined : String) (names : Array String) : Array String :=
  let symbols := defined.splitOn "\n"
  names.filter fun name => !symbols.contains ("_" ++ name)

/-- Check that `libideil_c` defines each native name in the generated C of the modules `files` under
`Ideil/`, and that the test finds a name which only an object of the GUI defines. -/
private def runtimeLibrary (dir build : FilePath) (files : List String) : IO Unit := do
  let names ← writeHeader dir (build / "ir") (files.filter (·.startsWith "Ideil/"))
  let defined ← IO.Process.run {
    cmd := "nm", args := #["-gjU", (build / "lib" / "libideil_c.a").toString] }
  let gui := "ideil_gui_webview_query"
  unless undefinedIn defined (names.push gui) == #[gui] do
    throw <| IO.userError s!"bindings of Ideil/ that libideil_c does not define: \
      {undefinedIn defined names}"
  IO.println s!"Runtime library: {names.size} bindings of Ideil/ defined in libideil_c"

/-- Compare generated prototypes with each implementation in the Lake object tables. -/
private def check (dir build : FilePath) : IO Unit := do
  formatting dir
  controller dir build
  let files ← IO.Process.run { cmd := "git", args := #["ls-files", "--",
    ":(top,glob)*.lean", "Ideil/*.lean", "IdeilGui/*.lean", "LeanTests/*.lean"] }
  runtimeLibrary dir build (files.splitOn "\n")
  let names ← writeHeader dir (build / "ir") (files.splitOn "\n")
  let mut group := ""
  let mut found := #[]
  let mut tested := 0
  for row in (← IO.FS.readFile "lakefile.lean").splitOn "\n" do
    if row.startsWith "c_objects " then group := (row.drop 10).toString
    unless row.startsWith "  | " && row.contains "_o \"" do continue
    let some (file : String) := (row.splitOn "\"")[1]? | throw <| IO.userError row
    let src := FilePath.mk "c" / file
    let text ← IO.FS.readFile src
    if !text.contains "LEAN_EXPORT" || file == "ideil_engine_entry.c" then continue
    let flags ← match group with
      | "leanInc" => pure #[]
      | "leanDepr" => pure #["-Wno-deprecated-declarations"]
      | "objcLean" => pure #["-fobjc-arc"]
      | "objcDeprLean" => pure #["-fobjc-arc", "-Wno-deprecated-declarations"]
      | _ => throw <| IO.userError s!"unknown flags for {file}: {group}"
    let symbols ← IO.ofExcept (← compile dir src flags)
    let obj := build / "c" / (FilePath.mk file).withExtension "o"
    let built ← IO.Process.run { cmd := "nm", args := #["-gjU", obj.toString] }
    for name in ← IO.ofExcept (exports text names) do
      unless symbols.contains name && (built.splitOn "\n").contains ("_" ++ name) do
        throw <| IO.userError s!"missing {name} in temporary or built {obj}"
      found := found.push name
    mutations dir file text flags
    if file == "ideil_sys.c" || file == "ideil_gui_nohooks.c" then tested := tested + 1
  unless tested == 2 do throw <| IO.userError "missing mutation inputs"
  for name in names do
    let expected := if #["ideil_gui_webview_query", "ideil_gui_webview_flood",
        "ideil_gui_ndof"].contains name
      then 2 else 1
    unless found.count name == expected do
      throw <| IO.userError s!"expected {expected} definitions of {name}, got {found.count name}"
  IO.println s!"Native signatures: {names.size} imports, {found.size} definitions"

/-- Check the native objects and generated C in the build directory. The scratch folder holds only
the files that the check writes into it, and they are removed one by one. -/
def main (args : List String) : IO Unit := do
  let dir ← IO.FS.createTempDir
  try check dir (args.headD ".lake/build")
  finally
    for f in ← dir.readDir do IO.FS.removeFile f.path
    IO.FS.removeDir dir
