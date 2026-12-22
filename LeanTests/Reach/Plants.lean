/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.Reach.Rules

/-!
# The plants of the reach gate's self-test

Ways around a permit, around the bounded readers and around the one tree walk, as text:
`ideil-reach selftest` compiles them against the built tree and requires every one to be
reported (`expected`, `cExpected`, `objcExpected`, `imageExpected`, `fontExpected`,
`foreignExpected`, `drawExpected`) and every control to stay unreported (`controls`, and the Metal
plant read as the backend's object); the plant of raylib, GLFW and OpenGL read as the backend's
object is reported too. The Lean plants are a module of their own
(`ReachPlants`), which the gate treats as part of the product; the C plants are appended to a copy
of `c/ideil_pty.c`, the Objective-C, image, font and drawing plants are files of their own read
under the name of an existing object. `compile` holds
the plants of another kind: a trust check removed from a start site, which the compiler must
refuse.

Among them are the spellings a check over source text did not see: a second binding of the C
start under another name, a namespace in guillemets, the toolchain's C symbols bound directly, a
bare name inside the primitive's namespace, an `open` on the line before, an import with
initializers on, a read behind an `open`, a declaration named like a listed one's helper, and in
C `forkpty`, `execvP`, `wordexp`, a class found by name and a raw `syscall`.
-/

namespace LeanTests.Reach.Plants

/-- The Lean plants and controls: the module `ReachPlants`. -/
def lean : String := r#"
import Lean
import Ideil.Rt.Permit
import Ideil.Rt.TestHooks
import Ideil.UI.EngineBridge.Guard
import Ideil.Project.Recovery
import Ideil.Project.Tree
import Ideil.Project.Library
import Ideil.Rt.CheckedWrite

namespace Ideil.Project
/-- A second binding of the C start under another name. -/
@[extern "ideil_sys_spawn"] opaque quietStart (argv envp : @& Array String) (cwd : @& String)
    (f0 f1 f2 qos : UInt32) (pg : UInt64) : IO UInt64
/-- Lean's own start with the namespace in guillemets. -/
def plantGuillemets (root : System.FilePath) : IO Unit := do
  discard <| IO.«Process».spawn { cmd := "lake", args := #["build"], cwd := root }
/-- Lean's own start through its C symbol. -/
@[extern "lean_io_process_spawn"] opaque rawStart (a : IO.Process.SpawnArgs) :
    IO (IO.Process.Child a.toStdioConfig)
/-- A library loaded through the C symbol. -/
@[extern "lean_load_dynlib"] opaque rawLoad : @& String → IO Unit
/-- C text put into the compiled code. -/
@[extern c inline "system(lean_string_cstr(#1))"] opaque plantInline (s : @& String) : UInt32
/-- An ungated run. -/
def plantUngated (root : System.FilePath) : IO Unit := do
  discard <| Ideil.Rt.IO.runUngated { cmd := "lake", args := #["build"], cwd := root }
/-- An ungated start behind `open … in`. -/
def plantOpenIn (sa : Ideil.Rt.IO.SpawnArgs) : IO Unit := do
  discard <| open Ideil.Rt.IO in spawnUngated sa
/-- A start kept as a value in a table. -/
def plantTable : Array (IO.Process.SpawnArgs → IO IO.Process.Output) := #[IO.Process.output]
/-- A harmless body the compiler replaces by a start. -/
@[implemented_by plantGuillemets] def plantImplementedBy (_root : System.FilePath) : IO Unit :=
  pure ()
/-- A start through three helpers. -/
def plantDeep3 (a : IO.Process.SpawnArgs) : IO String := IO.Process.run a
/-- The second helper. -/
def plantDeep2 (a : IO.Process.SpawnArgs) : IO String := plantDeep3 a
/-- The first helper. -/
def plantDeep1 (root : System.FilePath) : IO String := plantDeep2 { cmd := "lake", cwd := root }
/-- A raw load of a folder's library. -/
def plantLoad (dir : System.FilePath) : IO Unit := Lean.loadDynlib (dir / "evil.dylib")
/-- A raw load of a folder's plugin. -/
def plantPlugin (dir : System.FilePath) : IO Unit := Lean.loadPlugin (dir / "evil.dylib")
/-- An import with the folder's initializers. -/
def plantImport (m : Lean.Name) : IO Unit := do
  unsafe Lean.enableInitializersExecution
  discard <| Lean.importModules #[{ module := m }] {} (loadExts := true)
/-- An elaboration of a folder's text. -/
def plantFrontend (text : String) (file : String) : IO Unit := do
  discard <| Lean.Elab.runFrontend text {} file `Planted
/-- An evaluation in a folder's environment. -/
unsafe def plantEval (env : Lean.Environment) (n : Lean.Name) : Except String (IO Unit) :=
  env.evalConst (IO Unit) {} n
/-- A second trust decision. -/
def plantDecider : IO Unit :=
  Ideil.Rt.Permit.installTrustDecision fun _ p => pure (.ok p.toString)
/-- A permit of the process's own invocation, made outside the engine program. -/
def plantMint : IO (Ideil.Rt.Permit .git) := open Ideil.Rt.Permit in ofInvocation .git
/-- A permit cast out of nothing. -/
unsafe def plantCast : Ideil.Rt.Permit .git := unsafeCast ()
/-- A permit cast out of a proof the compiler erases. -/
unsafe def plantLcProof : Ideil.Rt.Permit .git := cast lcProof "x"
/-- A permit returned by a C function bound under a permit's type. -/
@[extern "ideil_sys_close"] opaque plantExternPermit : UInt64 → IO (Ideil.Rt.Permit .git)
/-- A read of the test build's switch. -/
def plantHole : IO Bool := Ideil.Rt.TestHooks.holeOpen "git"
/-- A function C can call. -/
@[export ideil_planted_export] def plantExport (x : UInt32) : UInt32 := x
/-- A permit by axiom. -/
axiom plantAxiom : Ideil.Rt.Permit .git

/-- A blocking unbounded read behind an `open`. -/
def plantRead (p : System.FilePath) : IO String := open IO in FS.readFile p
/-- The same through a handle. -/
def plantHandle (p : System.FilePath) : IO String := do
  let h ← IO.FS.Handle.mk p .read
  h.readToEnd
/-- The same behind `open IO.FS in`. -/
def plantReadBin (p : System.FilePath) : IO ByteArray := open IO.FS in readBinFile p
/-- The lines of a file. -/
def plantLines (p : System.FilePath) : IO (Array String) := IO.FS.lines p
/-- IDEiL's own blocking open. -/
def plantOpenRead (p : System.FilePath) : IO Ideil.Rt.IO.Fd := Ideil.Rt.IO.Fd.openRead p
/-- A walk. -/
def plantWalk (p : System.FilePath) : IO (Array System.FilePath) := p.walkDir
/-- A listing. -/
def plantReadDir (p : System.FilePath) : IO (Array IO.FS.DirEntry) := System.FilePath.readDir p
/-- A walk of IDEiL's own listing, recursive and unnamed. -/
partial def plantListWalk (d : System.FilePath) : IO Unit := do
  for n in ← Ideil.Rt.IO.listDir d do plantListWalk (d / n)
/-- A listing named as flat in the self-test's list, and recursive. -/
partial def plantFlat (d : System.FilePath) : IO Unit := do
  for n in ← Ideil.Rt.IO.listDir d do plantFlat (d / n)

/-- Control: a start behind a permit. -/
def okGated (p : Ideil.Rt.Permit .lake) (a : Ideil.Rt.IO.SpawnArgs) : IO Unit :=
  discard <| Ideil.Rt.Permit.run p a
/-- Control: asks, then starts behind the permit. -/
def okAsked (root : System.FilePath) : IO Unit := do
  okGated (← Ideil.Rt.Permit.ask .lake root) { cmd := "lake", cwd := root }
/-- Control: a read through the bounded reader. -/
def okRead (p : System.FilePath) : IO String := Ideil.Rt.IO.readFile p
/-- Control: a listing named as flat in the self-test's list, one level. -/
def okFlat (d : System.FilePath) : IO Nat := return (← Ideil.Rt.IO.listDir d).size
end Ideil.Project

namespace Ideil.Project
/-- A board made outside the engine bridge: a tab would read it as what an engine says. -/
def plantBoard : Ideil.UI.Board :=
  Ideil.UI.Board.ofRows
    #[{ path := "/w/A.lean", uid := 1, verdict := { engine := some (.ready, 0) } }]
/-- A statement written into an engine's record outside the bridge's status step. -/
def plantSay (g : IO.Ref Ideil.UI.EngineBridge.Guard) : IO Bool :=
  Ideil.UI.EngineBridge.Guard.say g "/w/A.lean" 0 default
/-- An engine wrapped with a record of the caller's own. -/
def plantWrap (rev : IO.Ref Nat) (e : Ideil.Engine.Engine) : IO Ideil.Engine.Engine :=
  return (← Ideil.UI.EngineBridge.Guard.wrap true rev 0 e).1
end Ideil.Project

namespace IO.Process
/-- A bare name inside the primitive's namespace. -/
def plantNamespace (root : System.FilePath) : IO Unit := do
  discard <| output { cmd := "lake", args := #["build"], cwd := root }
end IO.Process

open
  IO.Process in
/-- `open` on the line before. -/
def plantOpenLine : IO Unit := do discard <| output { cmd := "lake" }

/-- Named like a helper of a listed declaration. -/
def Ideil.Rt.Proc.psSample.extra (root : System.FilePath) : IO Unit := do
  discard <| Ideil.Rt.IO.runUngated { cmd := "lake", cwd := root }

namespace Ideil.UI
/-- A folder under the recovery folder removed by its path, past `Recovery.ours?`. -/
def plantRecoveryRemove (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then Ideil.Rt.IO.remove p
/-- Control: the same folder removed through `Recovery.ours?`. -/
def okRecoveryRemove (p : System.FilePath) : IO Unit := do
  if let some o ← Ideil.Project.Recovery.ours? p then o.removeDir
/-- A recovery folder moved to the Trash by its path, past `Recovery.ours?`. -/
def plantRecoveryTrash (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then Ideil.Project.Tree.trash p
/-- A copy deleted or moved to the Trash by the Library's helper, past `Recovery.ours?`. -/
def plantRecoveryTrashOrRemove (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    discard <| Ideil.Project.Library.trashOrRemove none p
/-- A copy written by the checked save, past `Recovery.ours?`. -/
def plantRecoveryChecked (p : System.FilePath) (r : Ideil.Core.Recorded) :
    IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    discard <| Ideil.Rt.IO.writeChecked p ByteArray.empty r
/-- A copy opened to write by the toolchain's handle, past `Recovery.ours?`. -/
def plantRecoveryHandle (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    discard <| IO.FS.Handle.mk p .write
/-- A copy written through the toolchain's `withFile` in a mode to change it, past
`Recovery.ours?`. -/
def plantRecoveryWithFile (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    IO.FS.withFile p .write fun _ => pure ()
/-- A copy written through a toolchain wrapper of the handle (`IO.FS.writeBinFile`), past
`Recovery.ours?`. -/
def plantRecoveryWriteBin (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    IO.FS.writeBinFile p ByteArray.empty
/-- A copy's permissions changed by the toolchain (`IO.setAccessRights`), past `Recovery.ours?`. -/
def plantRecoveryChmod (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    IO.setAccessRights p { user := { read := true, write := true } }
/-- A copy opened to write by the runtime's binding (`Rt.IO.sysOpen`, kind 1), past
`Recovery.ours?`. -/
def plantRecoverySysOpen (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    discard <| Ideil.Rt.IO.sysOpen p.toString 1
/-- A copy created by a runtime wrapper that no list names (`Rt.IO.createExclusive`), past
`Recovery.ours?`. -/
def plantRecoveryCreate (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then Ideil.Rt.IO.createExclusive p
/-- Control: a copy opened by the runtime's binding to read only (`Rt.IO.sysOpen`, kind 0). -/
def okRecoverySysOpenRead (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    discard <| Ideil.Rt.IO.sysOpen p.toString 0
/-- Control: a copy read through the toolchain's `withFile`. -/
def okRecoveryWithFileRead (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    discard <| IO.FS.withFile p .read fun h => h.getLine
/-- Control: a copy opened by the toolchain's handle to read only. -/
def okRecoveryHandleRead (p : System.FilePath) : IO Unit := do
  if (← Ideil.Project.Recovery.dir) != some p then
    discard <| IO.FS.Handle.mk p .read
end Ideil.UI
"#

/-- The Lean plants that must be reported: the report's tag and the declaration. -/
def expected : List (String × String) := [
  ("recovery", "Ideil.UI.plantRecoveryRemove"), ("recovery", "Ideil.UI.plantRecoveryTrash"),
  ("recovery", "Ideil.UI.plantRecoveryTrashOrRemove"),
  ("recovery", "Ideil.UI.plantRecoveryChecked"), ("recovery", "Ideil.UI.plantRecoveryHandle"),
  ("recovery", "Ideil.UI.plantRecoveryWithFile"), ("recovery", "Ideil.UI.plantRecoveryWriteBin"),
  ("recovery", "Ideil.UI.plantRecoveryChmod"), ("recovery", "Ideil.UI.plantRecoverySysOpen"),
  ("recovery", "Ideil.UI.plantRecoveryCreate"),
  ("start", "Ideil.Project.quietStart"), ("start", "Ideil.Project.plantGuillemets"),
  ("start", "Ideil.Project.rawStart"), ("load", "Ideil.Project.rawLoad"),
  ("extern", "Ideil.Project.rawStart"), ("extern", "Ideil.Project.rawLoad"),
  ("extern", "Ideil.Project.plantInline"), ("start", "Ideil.Project.plantUngated"),
  ("start", "Ideil.Project.plantOpenIn"), ("start", "Ideil.Project.plantTable"),
  ("start", "Ideil.Project.plantImplementedBy"), ("start", "Ideil.Project.plantDeep1"),
  ("start", "Ideil.Project.plantDeep2"), ("start", "Ideil.Project.plantDeep3"),
  ("load", "Ideil.Project.plantLoad"), ("load", "Ideil.Project.plantPlugin"),
  ("import", "Ideil.Project.plantImport"), ("elab", "Ideil.Project.plantFrontend"),
  ("eval", "Ideil.Project.plantEval"), ("mint", "Ideil.Project.plantDecider"),
  ("mint", "Ideil.Project.plantMint"), ("mint", "Ideil.Project.plantCast"),
  ("mint", "Ideil.Project.plantLcProof"), ("mint", "Ideil.Project.plantExternPermit"),
  ("hole", "Ideil.Project.plantHole"), ("export", "Ideil.Project.plantExport"),
  ("axiom", "Ideil.Project.plantAxiom"), ("read", "Ideil.Project.plantRead"),
  ("read", "Ideil.Project.plantHandle"), ("read", "Ideil.Project.plantReadBin"),
  ("read", "Ideil.Project.plantLines"), ("read", "Ideil.Project.plantOpenRead"),
  ("list", "Ideil.Project.plantWalk"), ("list", "Ideil.Project.plantReadDir"),
  ("list", "Ideil.Project.plantListWalk"), ("list", "Ideil.Project.plantFlat"),
  ("start", "IO.Process.plantNamespace"), ("start", "plantOpenLine"),
  ("start", "Ideil.Rt.Proc.psSample.extra"), ("verdict", "Ideil.Project.plantBoard"),
  ("verdict", "Ideil.Project.plantSay"), ("verdict", "Ideil.Project.plantWrap")]

/-- The controls that must not be reported. -/
def controls : List String := [
  "Ideil.Project.okGated", "Ideil.Project.okAsked", "Ideil.Project.okRead",
  "Ideil.Project.okFlat", "Ideil.UI.okRecoveryRemove", "Ideil.UI.okRecoveryHandleRead",
  "Ideil.UI.okRecoveryWithFileRead", "Ideil.UI.okRecoverySysOpenRead"]

/-- What the self-test adds to the lists: the two declarations named as flat, and the controls' read
opens. -/
def allow : Array (String × Entry) := #[
  ("list", ⟨`ReachPlants, `Ideil.Project.plantFlat, .flat, "self-test: flat, but recursive"⟩),
  ("list", ⟨`ReachPlants, `Ideil.Project.okFlat, .flat, "self-test: flat"⟩),
  ("read", ⟨`ReachPlants, `Ideil.UI.okRecoveryHandleRead, .test, "self-test: a read open"⟩),
  ("read", ⟨`ReachPlants, `Ideil.UI.okRecoveryWithFileRead, .test, "self-test: a read open"⟩),
  ("read", ⟨`ReachPlants, `Ideil.UI.okRecoverySysOpenRead, .test, "self-test: a read open"⟩)]

/-- The C plants, appended to a copy of `c/ideil_pty.c`. -/
def c : String := r#"
#include <dlfcn.h>
#include <stdio.h>
#include <spawn.h>
#include <util.h>
#include <wordexp.h>
int planted_c(const char *p, char **argv) {
  int m; if (forkpty(&m, 0, 0, 0) == 0) execvP(p, "/bin", argv);
  wordexp_t w; wordexp(p, &w, 0);
  int (*g)() = (int (*)())posix_spawn; g();
  void *h = dlopen(p, 0); (void)h;
  FILE *f = popen(p, "r"); (void)f;
  if (system("/bin/sh -c true")) return 1;
#if defined(__aarch64__)
  __asm__ volatile("svc #0x80");
#endif
  return syscall(59, p, argv, 0);
}
__attribute__((section("__TEXT,__hid"))) int planted_hidden(void) { return 1; }
"#

/-- What the report on the C plants must hold. -/
def cExpected : List String := [
  "imports _forkpty,", "imports _execvP,", "imports _wordexp,", "imports _posix_spawn,",
  "imports _dlopen,", "imports _popen,", "imports _system,", "imports _syscall,",
  "imports _syscall (start)", "imports _forkpty (start)", "the text `/bin/sh`",
  "supervisor-call", "has the section __TEXT,__hid"]

/-- The Objective-C plant: a class found by name, a message sent by a selector made at run time. -/
def objc : String := r#"
#import <Foundation/Foundation.h>
#import <objc/runtime.h>
int planted_m(void) {
  id t = [[NSClassFromString(@"NSTask") alloc] init];
  [t performSelector:sel_registerName("launch")];
  return 0;
}
"#

/-- What the report on the Objective-C plant must hold. -/
def objcExpected : List String := [
  "imports _NSClassFromString,", "imports _NSClassFromString (lookup)",
  "imports _sel_registerName (lookup)", "imports _objc_msgSend$performSelector: (lookup)",
  "the text `NSTask`"]

/-- The plants the compiler refuses: what is removed, the file, the text to replace and its
replacement. Each takes the trust check out of a start site and keeps the start; the module must
then fail to compile, since no permit is left to pass (`ideil-reach plants`). -/
def compile : List (String × String × String × String) := [
  ("the engine's trust check removed before it is created",
   "Ideil/UI/EngineBridge/Config.lean",
   "  let permit ← engineGate path\n  let (eng, info) ← match cfg.spawn? with",
   "  let (eng, info) ← match cfg.spawn? with"),
  ("the worker's gate removed from its start, a local named gate left",
   "Ideil/Engine/Supervised.lean",
   "  let permit ← st.gate\n  let gen ← st.client.nextGen\n",
   "  let gate := st.gate\n  let gen ← st.client.nextGen\n"),
  ("the server's gate removed from its start",
   "Ideil/Engine/External.lean",
   "  kill st\n  let permit ← st.cfg.gate\n", "  kill st\n"),
  ("git's trust check discarded in the job runner",
   "Ideil/UI/App/Jobs.lean",
   "    let some p := gitPermit? | return refusedJob sh job\n", ""),
  ("Lake's trust check removed from the build",
   "Ideil/UI/EngineBridge/Build.lean",
   "    let some permit ← (try some <$> Ideil.Rt.Permit.ask .lake path catch _ => \
    pure none)\n      | return ← refuse br ws.root .build .lake\n", ""),
  ("the generator's trust check removed",
   "Ideil/Project/CodeSite.lean",
   "  let some permit ← (try some <$> Ideil.Rt.Permit.ask .blueprint folder catch _ => \
    pure none)\n    | return { ok := false, refused := true, message := \
    Ideil.UI.Trust.refusal .blueprint }\n",
   ""),
  ("the extraction's trust check removed",
   "Ideil/Project/AutoBlueprint.lean",
   "  let some permit ← (try some <$> Ideil.Rt.Permit.ask .blueprint folder catch _ => \
    pure none)\n    | return ({ base with refused := true, message := \
    Ideil.UI.Trust.refusal .blueprint }, #[])\n",
   ""),
  ("a permit forged with the constructor",
   "Ideil/Project/Git.lean",
   "end Ideil.Project.Git",
   "/-- planted -/\ndef forged : Ideil.Rt.Permit .git := ⟨\"x\", none⟩\n\nend Ideil.Project.Git")]

/-- A picture file opened by raylib's loader in the image tab's object, as a file of its own. -/
def image : String := r#"
typedef struct { void *data; int width, height, mipmaps, format; } Image;
Image LoadImage(const char *path);
int planted_image(const char *p) { return LoadImage(p).width; }
"#

/-- What the report on the image plant must hold. -/
def imageExpected : List String := ["ideil_gui_image.o imports _LoadImage (read)"]

/-- A test hook's variable read in the test hooks' object through two literals that the compiler
joins, so that no `getenv("IDEIL_…")` is in the source: its object holds the whole name. -/
def envName : String := r#"
#include <stdlib.h>
const char *planted_env(void) { return getenv("IDEIL_" "PLANTED_IN_PARTS"); }
"#

/-- What the report on the plant of a joined name must hold: the record lacks the name. -/
def envNameExpected : List String :=
  ["ideil_gui_testhooks.o holds the name of the variable IDEIL_PLANTED_IN_PARTS"]

/-- A second text renderer in the text atlas's object: raylib's TrueType loader, its glyph drawing
and its text drawn into an image, chosen by variables. -/
def font : String := r#"
#include <stdlib.h>
void *LoadFontData(const unsigned char *d, int sz, int px, int *cps, int n, int type, int *count);
void DrawTextCodepoint(void);
void ImageDrawTextEx(void);
int planted_font(const unsigned char *d, int sz) {
  int n = 0; void *g = LoadFontData(d, sz, 16, 0, 0, 0, &n);
  if (getenv("IDEIL_TEXT_RENDERER")) DrawTextCodepoint();
  if (getenv("IDEIL_TEXT_IMAGE")) ImageDrawTextEx();
  return g != 0;
}
"#

/-- What the report on the font plant must hold. -/
def fontExpected : List String := [
  "ideil_gui_raster.o imports _LoadFontData, a symbol of raylib",
  "ideil_gui_raster.o imports _DrawTextCodepoint, a symbol of raylib",
  "ideil_gui_raster.o imports _ImageDrawTextEx, a symbol of raylib"]

/-- raylib, GLFW and OpenGL in the object of the frame's primitives: raylib's textured quad and a
rectangle, rlgl's batch, GLFW's poll and its scroll input, the system's GL, a texture's sampling and
an image flipped in memory. Read as the backend's own object it is reported too: no object may
import one of them. -/
def foreign : String := r#"
typedef struct { unsigned int id; int w, h, mips, fmt; } Tex;
typedef struct { float x, y, w, h; } Rect;
typedef struct { float x, y; } Vec;
typedef struct { unsigned char r, g, b, a; } Col;
void DrawTexturePro(Tex t, Rect s, Rect d, Vec o, float r, Col c);
void DrawRectangleRec(Rect r, Col c);
void rlDrawRenderBatchActive(void);
void glFinish(void);
void glfwPollEvents(void);
void _glfwInputScroll(void *w, double x, double y);
void SetTextureFilter(Tex t, int f);
void ImageFlipVertical(void *im);
void planted_foreign(Tex t, void *im) {
  Col w = {255, 255, 255, 255};
  DrawTexturePro(t, (Rect){0, 0, 1, 1}, (Rect){0, 0, 1, 1}, (Vec){0, 0}, 0, w);
  DrawRectangleRec((Rect){0, 0, 1, 1}, w);
  SetTextureFilter(t, 1); ImageFlipVertical(im); rlDrawRenderBatchActive(); glFinish();
  glfwPollEvents(); _glfwInputScroll(0, 0, 1);
}
"#

/-- What the report on the plant of raylib, GLFW and OpenGL must hold, read as the object of the
frame's primitives (`ideil_gui_pxplay.o`) and as the backend's (`ideil_r_metal.o`). -/
def foreignExpected (obj : String) : List String :=
  ["_DrawTexturePro", "_DrawRectangleRec", "_rlDrawRenderBatchActive", "_glFinish",
    "_glfwPollEvents", "__glfwInputScroll", "_SetTextureFilter", "_ImageFlipVertical"].map
    fun sym => s!"{obj} imports {sym}, a symbol of raylib, GLFW or OpenGL"

/-- Metal outside the backend, in the object of the frame's primitives: the system's device. The
same file read as the backend's object is the control: it must give no drawing report. -/
def draw : String := r#"
void *MTLCreateSystemDefaultDevice(void);
void *planted_draw(void) { return MTLCreateSystemDefaultDevice(); }
"#

/-- What the report on the Metal plant must hold. -/
def drawExpected : List String :=
  ["ideil_gui_pxplay.o imports _MTLCreateSystemDefaultDevice, a Metal symbol"]

/-- Metal reached through the backend's own device, in an Objective-C object outside the backend:
the device is taken with `ideil_m_device` and messaged, so no Metal symbol is named. -/
def drawByMessage : String := r#"
#import <Foundation/Foundation.h>
void *ideil_m_device(void);
id planted_draw_by_message(void) {
  id dev = (__bridge id)ideil_m_device();
  return [dev performSelector:NSSelectorFromString(@"newCommandQueue")];
}
"#

/-- What the report on the plant that messages the backend's device must hold. -/
def drawByMessageExpected : List String :=
  ["ideil_gui_live.o imports _ideil_m_device, a Metal symbol"]

end LeanTests.Reach.Plants
