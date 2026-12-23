/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Reach.Rules

/-!
# What the compiled C and Objective-C may call

The Lean side of the reach gate ends at the `@[extern]` bindings. This module holds the other
side to a record: for every object built from `c/`, the symbols it imports and the symbols it
defines (`nm`), and the names of `IDEIL_` variables that its bytes hold as text (`envNamesIn`),
compared with `scripts/c-symbols.txt`. An import the record does not have fails,
whatever its name, so a start or load function nobody thought to list (`forkpty`, `execvP`,
`wordexp`, a raw `syscall`, a class looked up by name) is seen as soon as it is linked. Since an
Objective-C message is mostly sent through a stub named after its selector, the record also
holds those selectors (a message sent through the plain entry, or to `super`, has its selector
in a string constant only).

The names of variables are recorded because `scripts/product-check.sh static` reads the names of
the test hooks from the record (the names that the C test objects hold, in whatever form the
source gave them: a call of `getenv`, a literal kept in a variable, an Objective-C literal, two
literals that the compiler joins), and requires that no shipped program holds one.

On top of the record, an import that starts a process, looks a function or class up by name,
opens a file or lists a folder (`sensitive`) needs an entry with its reason in `Allow.lean`; the
string constants of every object are scanned for some names such a lookup would be given
(`stringTokens`, a short list); the code of an object must lie in its text section alone
(`knownSections`), and that section may hold no supervisor-call instruction (a system call made
without the C library). The lists of sensitive names and of tokens are what was thought of:
the record is what catches the rest, as a new line someone has to read.

## What this does not see

* Which function of an object uses an import, and how often: the record is per object (every
  file of `c/` is under 100 lines).
* A name handed to an import the object is already allowed, such as `dlsym` in the engine's
  launcher or a message sent with a selector made at run time: a name built at run time
  (characters put together, a string read from a file) is never seen, and a literal one only
  when it is among `stringTokens`.
* Instruction bytes kept as data and called through a pointer.
* A variable's name that the object does not hold as ASCII text: a name built at run time, or one
  held only in UTF-16 (an Objective-C literal with a character outside ASCII).
* Code that is not built from `c/`: the toolchain's runtime and the system frameworks the programs
  link.

## Main definitions

* `Objects.read`: the built objects' imports, definitions, flagged strings and instructions.
* `sensitive`: the class of an imported symbol that needs a reason.
* `Objects.problems`: the comparison with the record and the lists.
-/

open Lean

namespace LeanTests.Reach

/-- The record of the objects' symbols. -/
def recordFile : System.FilePath := "scripts" / "c-symbols.txt"

/-- The sources of `c/` no build of the tree compiles, with the reason. -/
def notBuilt : Array (String × String) := #[
  ("ideil_aeguard.c", "a test-only library the GUI harness compiles itself; never linked"),
  ("ideil_selfquit.c", "a test-only library the `system-quit` GUI flow compiles itself; never \
    linked")]

/-- The imports that start a process. -/
def startSymbols : Array String := #[
  "posix_spawn", "posix_spawnp", "fork", "vfork", "forkpty", "daemon", "execl", "execle",
  "execlp", "execv", "execve", "execvp", "execvP", "execvpe", "fexecve", "system", "popen",
  "wordexp", "syscall", "__syscall", "LSOpenCFURLRef", "LSOpenFromURLSpec", "LSOpenApplication",
  "LSOpenURLsWithRole", "LSOpenItemsWithRole", "xpc_connection_create",
  "xpc_connection_create_mach_service", "SMJobSubmit", "SMJobBless",
  "AuthorizationExecuteWithPrivileges", "OBJC_CLASS_$_NSXPCConnection",
  "OBJC_CLASS_$_NSTask", "OBJC_CLASS_$_NSWorkspace", "OBJC_CLASS_$_NSUserScriptTask",
  "OBJC_CLASS_$_NSUserUnixTask", "OBJC_CLASS_$_NSUserAppleScriptTask",
  "OBJC_CLASS_$_NSUserAutomatorTask", "OBJC_CLASS_$_NSAppleScript",
  "lean_io_process_spawn"]

/-- The imports that find or load code by a name given at run time. -/
def lookupSymbols : Array String := #[
  "dlopen", "dlopen_preflight", "dlsym", "NSClassFromString", "NSSelectorFromString",
  "objc_msgSend", "objc_msgSendSuper", "objc_msgSend_stret", "mmap", "mprotect",
  "objc_getClass", "objc_lookUpClass", "objc_getRequiredClass", "objc_getMetaClass",
  "sel_registerName", "sel_getUid", "method_setImplementation",
  "method_exchangeImplementations", "class_getInstanceMethod", "class_getClassMethod",
  "class_addMethod", "class_replaceMethod", "objc_allocateClassPair",
  "imp_implementationWithBlock", "CFBundleLoadExecutable",
  "CFBundleGetFunctionPointerForName", "NSAddImage", "OBJC_CLASS_$_NSInvocation",
  "lean_load_dynlib", "lean_load_plugin", "lean_dynlib_load", "lean_dynlib_get",
  "lean_dynlib_symbol_run_as_init", "lean_run_init", "lean_run_mod_init_core",
  "lean_eval_const"]

/-- The imports that open a file by path. -/
def readSymbols : Array String := #[
  "open", "openat", "fopen", "freopen", "LoadImage", "LoadImageRaw", "LoadImageAnim",
  "LoadTexture", "LoadFileData", "LoadFileText", "LoadFont", "LoadFontEx", "LoadShader",
  "CGDataProviderCreateWithFilename", "CGDataProviderCreateWithURL",
  "CGImageSourceCreateWithURL", "CTFontManagerRegisterFontsForURL",
  "CTFontManagerCreateFontDescriptorsFromURL", "lean_io_prim_handle_mk"]

/-- The imports that list a folder. -/
def listSymbols : Array String := #[
  "opendir", "fdopendir", "readdir", "readdir_r", "scandir", "nftw", "ftw", "fts_open",
  "fts_read", "getdirentries", "getattrlistbulk", "glob", "lean_io_read_dir"]

/-- Names of raylib (its text, drawing, texture, image, shader and colour functions) that
`isForeignSymbol`'s prefixes do not name. No object may import one: the app links neither raylib nor
the GLFW and OpenGL it builds on (`docs/design/native-view.md`). -/
def raylibSymbols : Array String := #[
  "LoadFont", "LoadFontEx", "LoadFontFromImage", "LoadFontFromMemory", "LoadFontData",
  "GenImageFontAtlas", "UnloadFont", "UnloadFontData", "GetFontDefault", "IsFontValid",
  "ExportFontAsCode", "SetTextLineSpacing", "MeasureText", "MeasureTextEx",
  "MeasureTextCodepoints", "GetGlyphIndex", "GetGlyphInfo", "GetGlyphAtlasRec",
  "InitWindow", "CloseWindow", "WindowShouldClose", "PollInputEvents", "GetWindowHandle",
  "SetConfigFlags", "SetTraceLogLevel", "SetExitKey", "IsKeyDown", "GetMonitorRefreshRate",
  "GetCurrentMonitor", "GetRenderWidth", "GetRenderHeight", "GetScreenWidth", "GetScreenHeight",
  "GetWindowScaleDPI", "SetWindowMinSize", "SetWindowSize", "SetWindowTitle", "SetMouseCursor",
  "GetClipboardText", "SetClipboardText",
  "ClearBackground", "SwapScreenBuffer", "LoadShader", "LoadShaderFromMemory", "IsShaderValid",
  "GetShaderLocation", "GetShaderLocationAttrib", "SetShaderValue", "SetShaderValueV",
  "SetShaderValueMatrix", "SetShaderValueTexture", "UnloadShader", "LoadTexture",
  "LoadTextureFromImage", "LoadTextureCubemap", "LoadRenderTexture", "IsTextureValid",
  "IsRenderTextureValid", "UnloadTexture", "UnloadRenderTexture", "UpdateTexture",
  "UpdateTextureRec", "GenTextureMipmaps", "SetTextureFilter", "SetTextureWrap", "LoadImage",
  "LoadImageRaw", "LoadImageAnim", "LoadImageAnimFromMemory", "LoadImageFromMemory",
  "LoadImageFromTexture", "LoadImageFromScreen", "IsImageValid", "UnloadImage", "ExportImage",
  "ExportImageToMemory", "ExportImageAsCode", "LoadImageColors", "UnloadImageColors",
  "LoadImagePalette", "UnloadImagePalette", "GetImageColor", "GetImageAlphaBorder",
  "GenImageColor", "GenImageGradientLinear", "GenImageGradientRadial", "GenImageGradientSquare",
  "GenImageChecked", "GenImageWhiteNoise", "GenImagePerlinNoise", "GenImageCellular",
  "GenImageText", "GetColor", "ColorToInt", "Fade", "ColorAlpha", "ColorAlphaBlend", "ColorTint",
  "ColorBrightness", "ColorContrast", "ColorLerp", "ColorNormalize", "ColorFromNormalized",
  "ColorToHSV", "ColorFromHSV", "ColorIsEqual", "GetPixelColor", "SetPixelColor",
  "GetPixelDataSize", "SetShapesTexture", "GetShapesTexture", "GetShapesTextureRectangle"]

/-- Whether `sym` (as `nm` prints it) is a symbol of raylib (a name in `raylibSymbols`, or one
beginning `Draw`, `Image`, `Begin` or `End` and a capital: its shapes, textures, images in memory
and drawing modes), of rlgl (`rl` and a capital), of GLFW (`glfw` or `_glfw` and a capital) or of
OpenGL and CGL (`gl` and a capital, `CGL`). No object may import one. -/
def isForeignSymbol (sym : String) : Bool :=
  let s := if sym.startsWith "_" then (sym.drop 1).toString else sym
  let capAfter (p : String) := s.startsWith p && (s.drop p.length).toString.front.isUpper
  raylibSymbols.contains s || #["Draw", "Image", "Begin", "End"].any capAfter ||
    capAfter "rl" || capAfter "glfw" || capAfter "_glfw" || capAfter "gl" || s.startsWith "CGL"

/-- The objects of the drawing backend (`c/ideil_r_metal*`, its 3D pass included): the only ones
that may import a Metal symbol (`isDrawSymbol`). -/
def drawObjects : Array String :=
  #["ideil_r_metal.o", "ideil_r_metal_enc.o", "ideil_r_metal_read.o", "ideil_r_metal_tex.o",
    "ideil_r_metal_rec.o", "ideil_r_metal_prim.o", "ideil_r_metal_msl.o", "ideil_r_metal_msl_3d.o",
    "ideil_r_metal_mesh.o", "ideil_r_metal_pipe3d.o", "ideil_r_metal_3d.o"]

/-- The symbols of the backend that a test object names, by object: the text of the 3D pass's
shaders, which the GPU test replaces with text that does not compile. It is no Metal object. -/
def drawExceptions : Array (String × String) := #[("ideil_gpu_probe.o", "_ideil_m_msl_3d")]

/-- Whether `sym` (as `nm` prints it) is a Metal symbol: a function (`MTL` and a capital), an
Objective-C class of Metal or its layer (`OBJC_CLASS_$_MTL…`, `OBJC_CLASS_$_CAMetalLayer`), or a
function of the backend that gives out its Metal objects (`ideil_m_…`: the device, the queue, the
window's texture), through which a file could message Metal without naming a Metal symbol. Only
`drawObjects` may import one: every other file of the GUI draws through the interface
`c/ideil_r.h`, so the backend is the one place a port replaces. -/
def isDrawSymbol (sym : String) : Bool :=
  let s := (if sym.startsWith "_" then (sym.drop 1).toString else sym).replace "OBJC_CLASS_$_" ""
  (s.startsWith "MTL" && (s.drop 3).toString.front.isUpper) || s == "CAMetalLayer" ||
    s.startsWith "ideil_m_"

/-- The class of an imported symbol that needs a reason (`start`, `lookup`, `read`, `list`), by
its name without the leading underscore; a message's class by its selector. -/
def sensitive (sym : String) : Option String :=
  let s := if sym.startsWith "_" then (sym.drop 1).toString else sym
  let stub := "objc_msgSend$"
  if s.startsWith stub then
    let sel := (s.drop stub.length).toString
    let has := fun (parts : Array String) => parts.any fun p => (sel.splitOn p).length > 1
    if #["launch", "setLaunchPath:", "setExecutableURL:", "openURL", "openApplication",
         "openFile", "executeAndReturnError", "executeAppleEvent"].any (sel.startsWith ·) then
      some "start"
    else if #["performSelector", "valueForKey", "setValue:forKey", "methodForSelector:",
              "instanceMethodForSelector:", "invoke", "loadAndReturnError:",
              "principalClass", "classNamed:"].any (sel.startsWith ·) || sel == "load" then
      some "lookup"
    else if has #["ContentsOfFile", "ContentsOfURL", "contentsAtPath"] then some "read"
    else if has #["contentsOfDirectoryAt", "enumeratorAt", "subpathsAtPath",
                  "subpathsOfDirectoryAtPath"] then some "list"
    else none
  else if startSymbols.contains s then some "start"
  else if lookupSymbols.contains s then some "lookup"
  else if readSymbols.contains s then some "read"
  else if listSymbols.contains s then some "list"
  else none

/-- The texts a string constant must not hold without a reason: what a lookup by name would be
given to start a process or load code. -/
def stringTokens : Array String := #[
  "NSTask", "NSUserScriptTask", "NSUserUnixTask", "NSAppleScript", "NSWorkspace",
  "posix_spawn", "execv", "execl", "fork", "popen", "wordexp", "syscall", "dlopen", "dlsym",
  "/bin/sh", "/bin/bash",
  "/bin/zsh", "/usr/bin/env", "osascript", "launchPath", "launchedTask", "executableURL",
  "launchAndReturnError"]

/-- The sections an object of `c/` may have, as `segment,section`: its code is in `__TEXT,__text`
alone, so that the scan for supervisor calls reads all of it. -/
def knownSections : Array String := #[
  "__TEXT,__text", "__TEXT,__cstring", "__TEXT,__const", "__TEXT,__literal4", "__TEXT,__literal8",
  "__TEXT,__literal16", "__TEXT,__ustring", "__TEXT,__gcc_except_tab", "__TEXT,__objc_methname",
  "__TEXT,__objc_methtype", "__TEXT,__objc_classname", "__LD,__compact_unwind", "__DATA,__bss",
  "__DATA,__const", "__DATA,__data", "__DATA,__common", "__DATA,__cfstring",
  "__DATA,__mod_init_func", "__DATA,__objc_imageinfo", "__DATA,__objc_classrefs",
  "__DATA,__objc_data", "__DATA,__objc_const", "__DATA,__objc_classlist", "__DATA,__objc_selrefs",
  "__DATA,__objc_protolist", "__DATA,__objc_arrayobj", "__DATA,__objc_arraydata",
  "__DATA,__objc_ivar", "__DATA,__objc_superrefs", "__DATA,__objc_intobj",
  "__DATA,__objc_protorefs",
  "__DATA,__objc_catlist", "__DATA,__objc_dictobj", "__DATA,__objc_doubleobj",
  "__DATA,__objc_floatobj"]

/-- A reason for a sensitive import or a flagged string of one object. -/
structure CEntry where
  /-- The object's file name (`ideil_spawn.o`). -/
  object : String
  /-- The imported symbol as `nm` prints it, or the flagged text. -/
  what : String
  /-- Why the object may. -/
  why : String

/-- What was read from one built object. -/
structure CObject where
  /-- The object's file name. -/
  name : String
  /-- The symbols it imports (`nm -u`). -/
  imports : Array String
  /-- The global symbols it defines (`nm -g -U`). -/
  defines : Array String
  /-- The names of `IDEIL_` variables that its bytes hold as text (`envNamesIn`). -/
  envNames : Array String := #[]
  /-- The `stringTokens` its string constants hold. -/
  strings : Array String
  /-- The number of supervisor-call instructions in its code. -/
  svcs : Nat
  /-- Its sections other than the ones a compiled file of `c/` has (`knownSections`). -/
  oddSections : Array String

/-- The built objects. -/
structure Objects where
  /-- One per object, sorted by name. -/
  objs : Array CObject
  /-- Problems met while reading (a tool that failed, a source without a current object). -/
  unread : Array String

/-- The standard output of `cmd args`, or the failure. -/
def toolOutput (cmd : String) (args : Array String) : IO (Except String String) := do
  try
    let out ← IO.Process.output { cmd, args }
    if out.exitCode != 0 then
      return .error s!"{cmd} {" ".intercalate args.toList}: exit {out.exitCode}: {out.stderr}"
    return .ok out.stdout
  catch e => return .error s!"{cmd}: {e}"

/-- Whether `b` can continue the name of a variable: an upper-case ASCII letter, a digit or `_`. -/
def isNameByte (b : UInt8) : Bool :=
  (b ≥ 65 && b ≤ 90) || (b ≥ 48 && b ≤ 57) || b == 95

/-- The names of `IDEIL_` variables that the bytes `bs` hold as ASCII text, as `grep -aoE
'IDEIL_[A-Z0-9_]+'` finds them (`scripts/product-check.sh` reads a program's names so): from the
start, each `IDEIL_` followed by the longest run of upper-case letters, digits and `_` that has at
least one of them, the search going on after the run; sorted and without repeats. -/
def envNamesIn (bs : ByteArray) : Array String := Id.run do
  let pre : Array UInt8 := "IDEIL_".toUTF8.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i + pre.size < bs.size do
    if (List.range pre.size).all fun k => bs.get! (i + k) == pre[k]! then
      let mut j := i + pre.size
      while j < bs.size && isNameByte (bs.get! j) do j := j + 1
      if j > i + pre.size then
        out := out.push (String.fromUTF8! (bs.extract i j))
      i := j
    else i := i + 1
  return (out.qsort (· < ·)).toList.eraseDups.toArray

/-- Reads one object file as `name`: its imports, definitions, flagged strings, the names of
variables that it holds and its supervisor-call instructions (`nm`, `strings`, `otool`, its
bytes). -/
def readObject (file : System.FilePath) (name : String) : IO (Except String CObject) := do
  let lines := fun (s : String) => (s.splitOn "\n").toArray.filter (· != "")
  let .ok u ← toolOutput "/usr/bin/nm" #["-u", file.toString] | return .error s!"nm -u {file}"
  let .ok d ← toolOutput "/usr/bin/nm" #["-g", "-U", file.toString]
    | return .error s!"nm -g -U {file}"
  let .ok s ← toolOutput "/usr/bin/strings" #[file.toString] | return .error s!"strings {file}"
  let .ok t ← toolOutput "/usr/bin/otool" #["-tv", file.toString] | return .error s!"otool {file}"
  let .ok l ← toolOutput "/usr/bin/otool" #["-l", file.toString] | return .error s!"otool {file}"
  -- the load commands name each section: `sectname X` then `segname Y`
  let words := fun (s : String) => (s.splitOn " ").filter (· != "")
  let mut sections : Array String := #[]
  let mut sect := ""
  for line in lines l do
    match words line with
    | ["sectname", s] => sect := s
    | ["segname", g] => if sect != "" then sections := sections.push s!"{g},{sect}"; sect := ""
    | _ => pure ()
  let oddSections := sections.filter (!knownSections.contains ·)
  let defines := (lines d).filterMap fun l => (l.splitOn " ").getLast?
  let strings := stringTokens.filter fun tok => (s.splitOn tok).length > 1
  let svcs := ((lines t).filter fun l =>
    (l.splitOn "\t").any fun w => w == "svc" || w == "syscall" || w == "sysenter").size
  let envNames := envNamesIn (← IO.FS.readBinFile file)
  return .ok { name, imports := (lines u).qsort (· < ·), defines := defines.qsort (· < ·),
               envNames, strings, svcs, oddSections }

/-- Reads every object built from `root/c`: a source without an object is a problem. Whether an
object is current is Lake's to say: the gates build every target before they run this. -/
def Objects.read (root : System.FilePath) : IO Objects := do
  let mut objs := #[]
  let mut problems := #[]
  let srcs := (← (root / "c").readDir).filter fun e =>
    e.fileName.endsWith ".c" || e.fileName.endsWith ".m"
  for e in srcs.qsort (·.fileName < ·.fileName) do
    if notBuilt.any (·.1 == e.fileName) then continue
    let name := (System.FilePath.mk e.fileName).withExtension "o" |>.toString
    let obj := root / ".lake" / "build" / "c" / name
    unless ← obj.pathExists do
      problems := problems.push s!"c/{e.fileName}: no built object {obj} (build every target first)"
      continue
    match ← readObject obj name with
    | .ok o => objs := objs.push o
    | .error err => problems := problems.push s!"c/{e.fileName}: {err}"
  return { objs, unread := problems }

/-- The record's lines for the objects: `object`, `U` or `D` and the symbol, or `E` and the name
of a variable that the object holds, tab-separated. -/
def Objects.record (o : Objects) : Array String :=
  o.objs.flatMap fun x =>
    x.imports.map (s!"{x.name}\tU\t{·}") ++ x.defines.map (s!"{x.name}\tD\t{·}") ++
      x.envNames.map (s!"{x.name}\tE\t{·}")

/-- The header of the record file. -/
def recordHeader : String :=
  "# Released under Apache 2.0 license as described in the file LICENSE.\n\
   # Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)\n\
   # The symbols every object built from c/ imports (U) and defines (D), as `nm` prints them, and\n\
   # the names of IDEIL_ variables that its bytes hold as text (E): the record the reach gate\n\
   # compares the built objects with (LeanTests/Reach/CObjects.lean), and from which\n\
   # scripts/product-check.sh reads the test hooks' names that the C test objects hold. A new\n\
   # import, definition or name fails the gate until this file has it; `lake exe ideil-reach\n\
   # c-record` rewrites it from the built objects, and the change is read in review like code.\n\
   # Data, not Lean: one line per symbol, so two branches' additions merge.\n"

/-- The problems of the built objects against the record's `lines` and the lists: a symbol the
record lacks, a recorded symbol that is gone, a sensitive import or flagged string without a
reason, a reason that names nothing any more, a supervisor call, an import of raylib, GLFW or
OpenGL (`isForeignSymbol`), a Metal symbol imported outside the backend (`isDrawSymbol`). -/
def Objects.problems (o : Objects) (lines : Array String) (sites strs : Array CEntry) :
    Array String := Id.run do
  let mut out := o.unread
  let recorded : Std.HashSet String := lines.foldl (·.insert ·) {}
  let live := o.record
  let liveSet : Std.HashSet String := live.foldl (·.insert ·) {}
  for l in live do
    unless recorded.contains l do
      match l.splitOn "\t" with
      | [obj, "U", sym] =>
        out := out.push s!"c: {obj} imports {sym}, which {recordFile} does not record for it \
          (a new call out of the object: add it with `ideil-reach c-record` after reading it)"
      | [obj, "E", n] =>
        out := out.push s!"c: {obj} holds the name of the variable {n}, which {recordFile} does \
          not record for it (a test hook's name or a variable the product reads: add it with \
          `ideil-reach c-record` after reading it)"
      | [obj, _, sym] =>
        out := out.push s!"c: {obj} defines {sym}, which {recordFile} does not record for it"
      | _ => pure ()
  for l in lines do
    unless liveSet.contains l do
      out := out.push s!"c: {recordFile} records `{l.replace "\t" " "}`, which the built object \
        no longer has (remove the line)"
  for x in o.objs do
    for sym in x.imports do
      if isForeignSymbol sym then
        out := out.push s!"c: {x.name} imports {sym}, a symbol of raylib, GLFW or OpenGL: the \
          app draws with Metal and takes its window and input from AppKit (c/ideil_r.h, \
          c/ideil_native.h)"
      if isDrawSymbol sym && !drawObjects.contains x.name &&
          !drawExceptions.contains (x.name, sym) then
        out := out.push s!"c: {x.name} imports {sym}, a Metal symbol: only the backend \
          (c/ideil_r_metal*) draws; this file draws through c/ideil_r.h"
      if let some cls := sensitive sym then
        unless sites.any fun e => e.object == x.name && e.what == sym do
          out := out.push s!"c: {x.name} imports {sym} ({cls}) and LeanTests/Reach/Allow.lean \
            gives no reason for it"
    for tok in x.strings do
      unless strs.any fun e => e.object == x.name && e.what == tok do
        out := out.push s!"c: {x.name} holds the text `{tok}` in a string constant and \
          LeanTests/Reach/Allow.lean gives no reason for it"
    for s in x.oddSections do
      out := out.push s!"c: {x.name} has the section {s}, which no file of c/ has: code outside \
        __TEXT,__text is not read by the scan for supervisor calls"
    if x.svcs > 0 then
      out := out.push s!"c: {x.name} holds {x.svcs} supervisor-call instruction(s): a system \
        call made without the C library"
  for e in sites do
    unless o.objs.any fun x => x.name == e.object && x.imports.contains e.what do
      out := out.push s!"c: LeanTests/Reach/Allow.lean gives a reason for {e.what} in \
        {e.object}, which does not import it (remove the entry)"
  for e in strs do
    unless o.objs.any fun x => x.name == e.object && x.strings.contains e.what do
      out := out.push s!"c: LeanTests/Reach/Allow.lean gives a reason for the text `{e.what}` \
        in {e.object}, which does not hold it (remove the entry)"
  return out

end LeanTests.Reach
