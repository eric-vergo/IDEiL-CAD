/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.WebTabs
import IdeilGui.Menu
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.Project.BuildVerify
import Ideil.UI.Panel

/-!
# Help: Verify This Build

Checks of Verify This Build (`Ideil.Project.BuildVerify`, `Ideil/UI/RunVerify.lean`,
`docs/design/build-manifests.md`), run from `LeanTests/Gui.lean`'s `main`:

1. the command: its title, in the palette in both UIs, in the Help menu before About IDEiL (the
   macOS bar's id runs it);
2. the reducer, in the app and in the terminal: the command opens the dialog with Cancel and asks
   for the check; progress shows in it; the report replaces it with one line per group and the
   first problem; Cancel (Esc) ends the check and its late answer is dropped; a second start
   cancels the first; answers of another check are dropped;
3. the pure parts: the normalisation of a program (two signatures of one program hash the same, a
   changed byte does not, a restamped identity slot is not a difference, two slots are refused),
   the memmem search against its Lean specification, the path and name rules, the bounds of the
   manifest reader (depth, numbers, size), the identity in `Info.plist`, src/MANIFEST;
4. the check on a test app made by `tests/build/verify-build.sh fixture` (BUILD-OUTPUTS.json written
   by the reference, `scripts/build-manifest.py`): a fresh app matches in every group; a flipped
   byte in a copy is reported with the file; a missing and an extra file are reported; a damaged
   manifest and a path outside the app give a clear message; the app is found from a program in
   it or from the terminal editor beside it; the app named `IDEiL-CAD.app/`, `IDEiL-CAD.app/.` or
   `IDEiL-CAD.app//` is the same app (the terminal editor beside it is checked, the report names its
   real path); a folder that cannot be read and an exception of the job give a report with the
   reason, never an exception.

`tests/build/verify-build.sh` runs the printed command (`ideil --verify-build`) on more changed
copies; `tests/pty/test_verify_build.py` runs the command in the terminal editor beside a test app.
-/

namespace BuildVerifyTests

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open Ideil.UI.VerifyBuild
open LeanTests.Support (Check cmd evs keys)

private def tui : State :=
  { docs := #[{ buf := Buffer.ofString "a\n", doc := { path := "/w/f.lean" } }], cols := 80,
    rows := 24 }

/-- A report of a check that found the other files changed. -/
private def differs : Report :=
  { app := "/A/IDEiL-CAD.app", identity := "0.0.1 (commit c, source s, inputs i, Lean 4.36.0, d)",
    groups := #[{ name := "Programs", verdict := .matches, detail := "5 files" },
      ({ name := "Other files", verdict := .matches, detail := "2,000 files" } : Group).add
        "Contents/Resources/other.css: changed" |>.add "Contents/Resources/b.css: changed"] }

/-- A report of a check that found nothing wrong. -/
private def okReport : Report :=
  { app := "/A/IDEiL-CAD.app", identity := "0.0.1 (x)",
    groups := #[{ name := "Source", verdict := .matches, detail := "1 file" }] }

/-- The checks of the command and the menu. -/
private def command (check : Check) : IO Unit := do
  check "command: Help: Verify This Build, in the palette in both UIs"
    (Command.helpVerifyBuild.title == "Help: Verify This Build" &&
      Command.all.contains .helpVerifyBuild && !Command.helpVerifyBuild.guiOnly &&
      !Command.helpVerifyBuild.hidden) ""
  let help := (MenuTree.entries "Help").map (·.title)
  let iv := help.findIdx? (· == "Verify This Build")
  let ia := help.findIdx? (· == "About IDEiL")
  check "menu: Help ▸ Verify This Build, before About IDEiL"
    (iv.isSome && iv.map (· + 1) == ia) s!"{help}"
  let ids := Menu.flatWithMenu.zipIdx.filterMap fun ((m, e), i) =>
      if m == "Help" && e.title == "Verify This Build" then some i else none
  check "menu: the macOS bar's entry runs the command"
    ((ids[0]?.bind Menu.eventOf) == some (.app (.command .helpVerifyBuild))) s!"{ids}"

/-- The checks of the reducer in state `s0` (the app or the terminal), named with `ui`. -/
private def reducer (check : Check) (ui : String) (s0 : State) : IO Unit := do
  let (s1, c1) := cmd s0 .helpVerifyBuild
  let d1 := s1.dialog?
  check s!"reducer: the command opens the dialog with Cancel and asks for check 1 ({ui})"
    ((d1.map (·.title)) == some VerifyBuild.title && c1.contains (.io (.verifyBuild 1)) &&
      !c1.any (· matches .io (.verifyCancel _)) &&
      (d1.map (·.buttons.map (·.1))) == some #["Cancel"] && s1.verify.active &&
      s1.message == "Verifying this build…") s!"{repr c1}"
  let p : Progress := { done := 3, total := 1200, bytesDone := 5000000, bytesTotal := 700000000 }
  let (s2, _) := evs s1 [.app (.verifyProgress 1 p)]
  let body2 := (s2.dialog?.map (·.body)).getD #[]
  check s!"reducer: progress shows files and megabytes in the dialog ({ui})"
    (body2.contains "Checking the files: 3 of 1,200 files · 5 MB of 700 MB" &&
      body2.any (·.startsWith "The Lean toolchain's runtime")) s!"{body2}"
  let (s2b, _) := evs s2 [.app (.verifyProgress 7 { p with done := 9 })]
  check s!"reducer: progress of another check is dropped ({ui})"
    ((s2b.dialog?.map (·.body)) == some body2) ""
  let (s3, _) := evs s2 [.app (.verifyDone 1 okReport)]
  let body3 := (s3.dialog?.map (·.body)).getD #[]
  check s!"reducer: the report replaces it: the verdict, the identity, the group, Close ({ui})"
    (body3[0]? == some "This build matches its build manifests." &&
      body3[1]? == some "Identity: 0.0.1 (x)" &&
      body3.any (·.startsWith "Source          matches     1 file") &&
      body3.any (·.startsWith "The Lean toolchain's runtime") &&
      (s3.dialog?.map (·.buttons.map (·.1))) == some #["Close"] &&
      !s3.verify.active && s3.message == "Verify This Build: matches") s!"{body3}"
  let (s4, c4) := keys s3 [.esc]
  check s!"reducer: Esc closes the report, nothing to cancel ({ui})"
    (s4.dialog?.isNone && c4.isEmpty) s!"{repr c4}"
  let (s5, _) := evs s1 [.app (.verifyDone 1 differs)]
  let body5 := (s5.dialog?.map (·.body)).getD #[]
  check s!"reducer: a report that differs names the first problem of its group ({ui})"
    (body5[0]? == some "This build differs from its build manifests: 2 problems." &&
      body5.contains "  first: Contents/Resources/other.css: changed (and 1 more)" &&
      s5.message == "Verify This Build: differs (2)") s!"{body5}"
  let (c, cc) := keys s1 [.esc]
  check s!"reducer: Esc on the running dialog cancels check 1 ({ui})"
    (c.dialog?.isNone && cc == #[.io (.verifyCancel 1)] && !c.verify.active &&
      c.message == "Verify This Build: cancelled") s!"{repr cc}"
  let (c2, _) := evs c [.app (.verifyDone 1 { cancelled := true })]
  check s!"reducer: the cancelled check's answer is dropped ({ui})" (c2.dialog?.isNone) ""
  let (r2, rc) := cmd s1 .helpVerifyBuild
  check s!"reducer: a second start cancels the first ({ui})"
    (rc.contains (.io (.verifyCancel 1)) && rc.contains (.io (.verifyBuild 2)) &&
      r2.verify.run == 2) s!"{repr rc}"
  let (r3, _) := evs r2 [.app (.verifyDone 1 okReport)]
  check s!"reducer: the first check's late answer is dropped ({ui})"
    (r3.verify.active && (r3.dialog?.map (·.buttons.map (·.1))) == some #["Cancel"]) ""
  let w := s5.verifyWidth
  check s!"reducer: the dialog fits the window ({s0.cols} columns) ({ui})"
    (body5.all (·.length ≤ w) &&
      (s5.dialog?.map fun d => decide ((d.rect s5.cols s5.rows).w ≤ s5.cols))
      == some true) s!"{w}"

/-- A thin 64-bit Mach-O as `scripts/build-manifest.py`'s self-test makes one: a header, a
`__LINKEDIT` segment and `LC_CODE_SIGNATURE`, then `code` and a signature of `sig` bytes. -/
private def fakeMacho (code : ByteArray) (sig : Nat) : ByteArray := Id.run do
  let u32 (n : Nat) : List UInt8 := (List.range 4).map fun i => (n >>> (8 * i)).toUInt8
  let u64 (n : Nat) : List UInt8 := u32 (n % 2 ^ 32) ++ u32 (n / 2 ^ 32)
  let seg := 72
  let sc := 16
  let dataoff := 32 + seg + sc + code.size
  let hdr := u32 0xFEEDFACF ++ u32 0x0100000C ++ u32 0 ++ u32 2 ++ u32 2 ++ u32 (seg + sc) ++
    u32 0 ++ u32 0
  let name := "__LINKEDIT".toUTF8.toList ++ List.replicate 6 0
  let lk := u32 0x19 ++ u32 seg ++ name ++ u64 0 ++ u64 (0x4000 + sig) ++ u64 0 ++
    u64 (code.size + sig) ++ u32 1 ++ u32 1 ++ u32 0 ++ u32 0
  let cs := u32 0x1D ++ u32 sc ++ u32 dataoff ++ u32 sig
  return ByteArray.mk (hdr ++ lk ++ cs).toArray ++ code ++
    ByteArray.mk (List.replicate sig 83).toArray

open Ideil.Project.BuildVerify in
/-- The checks of the pure parts. -/
private def pure_ (check : Check) : IO Unit := do
  -- a match with a group that could not be checked here (no `codesign`) names it
  let sig : Group :=
    { name := "Signature", verdict := .notChecked, detail := "no codesign on this system" }
  let nc : Report := { okReport with groups := okReport.groups.push sig }
  check "Verify: a match with a group not checked names it; never a plain \"matches\""
    (nc.ok && nc.headline == "This build matches its build manifests in what was checked; \
      not checked here: Signature." &&
      nc.short == "Verify This Build: 1 not checked, the rest matches" &&
      okReport.short == "Verify This Build: matches") s!"{nc.headline} | {nc.short}"
  let slot := marker ++ ByteArray.mk (List.replicate slotBytes 35).toArray
  let code := "code".toUTF8 ++ slot ++ "tail".toUTF8
  let n (b : ByteArray) := (normalise b).toOption.map (·.toList)
  check "normalise: two signatures of one program hash the same"
    (n (fakeMacho code 40) == n (fakeMacho code 72) && (n (fakeMacho code 40)).isSome) ""
  check "normalise: a changed byte of the code is a difference"
    (n (fakeMacho ("cod2".toUTF8 ++ slot ++ "tail".toUTF8) 40) != n (fakeMacho code 40)) ""
  let stamped := "code".toUTF8 ++ marker ++
    ("0.0.1 (commit x)".toUTF8 ++ ByteArray.mk (List.replicate (slotBytes - 16) 35).toArray) ++
    "tail".toUTF8
  check "normalise: a stamped identity slot hashes as an empty one"
    (n (fakeMacho stamped 40) == n (fakeMacho code 40)) ""
  check "normalise: two identity slots are refused"
    ((normalise (slot ++ slot)).toOption.isNone) ""
  check "normalise: the marker is the program's own slot's, 16 bytes"
    (marker.size == 16 && String.fromUTF8? marker == some ("@ideil-" ++ "identity@")) ""
  let hay := "abcabcabd".toUTF8
  let cases := [("abd", 0), ("abc", 1), ("abc", 4), ("", 3), ("x", 0), ("abd", 7), ("d", 9),
    ("d", 8), ("", 9), ("", 10), ("abcabcabdx", 0), ("bd", 6), ("abcabcabd", 0), ("ca", 0)]
  check "bytesFind: memmem agrees with the Lean search"
    (cases.all fun (nd, st) => find? hay nd.toUTF8 st == findSpec? hay nd.toUTF8 st) ""
  check "findSpec?: the specification's own answers"
    (findSpec? hay "abd".toUTF8 == some 6 && findSpec? hay "abc".toUTF8 1 == some 3 &&
      findSpec? hay "x".toUTF8 == none && findSpec? hay "".toUTF8 10 == none &&
      findSpec? hay "abcabcabdx".toUTF8 == none) ""
  -- a planted fault: a search that answers one byte late is caught by the same comparison
  let late (h n : ByteArray) (st : Nat) : Option Nat := (find? h n st).map (· + 1)
  check "bytesFind: the comparison catches a planted fault (an answer one byte late)"
    (!cases.all fun (nd, st) => late hay nd.toUTF8 st == findSpec? hay nd.toUTF8 st) ""
  check "relOk: relative paths inside the app only"
    (relOk "Contents/MacOS/IDEiL" && !relOk "../x" && !relOk "a/../b" && !relOk "/etc/passwd" &&
      !relOk "a//b" && !relOk "./a" && !relOk "a\\b" && !relOk "" && !relOk "a\nb" &&
      !relOk (String.ofList (List.replicate 1025 'a'))) ""
  check "nameOk: the terminal editor's name is a plain file name"
    (nameOk "ideil" && !nameOk "../ideil" && !nameOk "a/b" && !nameOk ".." && !nameOk "") ""
  let deep := String.join (List.replicate 17 "[") ++ String.join (List.replicate 17 "]")
  check "scanJson: nesting, numbers and size are bounded before parsing"
    ((scanJson deep.toUTF8).toOption.isNone &&
      (scanJson "[[[[1]]]]".toUTF8).toOption.isSome &&
      (scanJson "{\"a\": 1e999999999}".toUTF8).toOption.isNone &&
      (scanJson "{\"a\": 1.5}".toUTF8).toOption.isNone &&
      (scanJson "{\"a\": 123456789012345678901}".toUTF8).toOption.isNone &&
      (scanJson "{\"a\": \"[[[[[[[[[[[[[[[[[[[[1e9\"}".toUTF8).toOption.isSome) ""
  let plist := "<dict>\n\t<key>IDEiLBuildIdentity</key>\n\t<string>0.0.1 (a &amp; b)</string>\n"
  check "plistIdentity: the identity, unescaped; none without the key"
    (plistIdentity plist == some "0.0.1 (a & b)" && plistIdentity "<dict></dict>" == none) ""
  let hex := String.ofList (List.replicate 64 'a')
  let man := s!"# identity: x\n{hex}  3  Ideil/A.lean\n{hex}  4  b c.lean\n"
  check "parseManifest: the entry lines after the identity, paths with spaces"
    (match parseManifest man.toUTF8 with
      | .ok (body, es) => body == s!"{hex}  3  Ideil/A.lean\n{hex}  4  b c.lean\n".toUTF8 &&
          es.map (·.2.2) == #["Ideil/A.lean", "b c.lean"]
      | .error _ => false) ""
  check "parseManifest: a path out of the source is refused"
    ((parseManifest s!"# identity: x\n{hex}  3  ../A.lean\n".toUTF8).toOption.isNone) ""
  -- the terminal editor, outside the app's seal: the parts the normalisation leaves out
  let ident := "0.0.1 (commit x)"
  let ed := fakeMacho ("code".toUTF8 ++ marker ++ stampedSlot ident) 40
  check "Verify editor: a stamped, signed editor has no problem" (editorProblems ed ident).isEmpty
    s!"{editorProblems ed ident}"
  check "Verify editor: bytes after its signature are a problem"
    (editorProblems (ed ++ ByteArray.mk (List.replicate 8 0).toArray) ident ==
      #["8 bytes follow its code signature"]) ""
  let forged := editorProblems ed "0.0.9-FORGED"
  check "Verify editor: another identity in its slot is a problem, naming what it says"
    (forged.size == 1 && forged[0]!.startsWith "its identity is not this build's (it says \"0.0.1")
    s!"{forged}"
  check "Verify editor: an unstamped editor, and one without a signature, are problems"
    (editorProblems (fakeMacho code 40) ident ==
        #["its identity is not this build's (it says \"\")"] &&
      (editorProblems (fakeMacho code 40 |>.extract 0 (32 + 72 + 16 + code.size)) ident).contains
        "its code signature runs past the end of the file") ""
  check "Verify editor: a file that is not a program has none of these parts"
    (editorProblems "plain text".toUTF8 ident).isEmpty ""
  -- the printed report is safe for a terminal: paths, the app and the identity come from outside
  let evil := "x\x1b]0;PWNED\x07\x1b[2J\x1b[31mred\u0085\u202Egnp.exe"
  let g : Group := { name := "Other files", verdict := .matches, detail := "1 file" }
  let r : Report :=
    { app := s!"/A/{evil}.app", identity := s!"0.0.1 {evil}",
      groups := #[g.add s!"Contents/Resources/{evil}: not in BUILD-OUTPUTS.json"] }
  let t := r.text
  check "Verify text: no control, C1 or bidirectional character reaches the terminal"
    (t.all fun c => c == '\n' || (c.toNat ≥ 0x20 && c.toNat != 0x7f &&
      !(0x80 ≤ c.toNat && c.toNat < 0xa0) && Ideil.Core.Invisible.kind? c == none)) t
  check "Verify text: the planted name still reads, its controls as pictures"
    ((t.splitOn "Contents/Resources/x␛]0;PWNED␇␛[2J␛[31mred").length == 2) t
  check "Verify text: what a match shows and what it does not is said"
    ((t.splitOn VerifyBuild.scopeLine).length == 2 &&
      (okReport.lines.any (·.startsWith "It finds damage and any change made without signing"))) t

/-- `ideil --verify-build`'s check, run as the job runs it, on `app`. -/
private def checkApp (app : System.FilePath) : IO Report :=
  Ideil.Project.BuildVerify.check app

/-- The group named `g` of `r`. -/
private def group (r : Report) (g : String) : Option Group := r.groups.find? (·.name == g)

/-- Flip one bit of the byte at `off` of the file at `p`. -/
private def flip (p : System.FilePath) (off : Nat) : IO Unit := do
  let b ← IO.FS.readBinFile p
  IO.FS.writeBinFile p (b.set! off (b[off]! ^^^ 1))

/-- A copy of the test app in `t` (APFS clone) named `v`. -/
private def variant (t : System.FilePath) (v : String) : IO System.FilePath := do
  discard <| IO.Process.output { cmd := "cp", args := #["-c", "-R", (t / "fresh").toString,
    (t / v).toString] }
  return t / v

/-- The checks of the check itself on test apps. -/
private def onApps (check : Check) : IO Unit := do
  let t ← IO.FS.createTempDir
  try
    let o ← IO.Process.output { cmd := "bash", args := #["tests/build/verify-build.sh", "fixture",
      (t / "fresh").toString] }
    check "test app: made by tests/build/verify-build.sh fixture" (o.exitCode == 0) o.stderr
    let r ← checkApp (t / "fresh" / "IDEiL-CAD.app")
    check "a fresh test app matches in every group"
      (r.ok && r.groups.map (·.name) == #["Source", "Build record", "Programs", "Other files",
        "Manual", "Terminal editor", "Signature"] &&
        r.groups.all (·.verdict == .matches)) r.text
    let res := "IDEiL-CAD.app/Contents/Resources"
    let f ← variant t "flip"
    flip (f / res / "other.css") 3
    let r ← checkApp (f / "IDEiL-CAD.app")
    check "a flipped byte in a copy is reported with the file"
      (!r.ok && ((group r "Other files").bind (·.problems[0]?)) ==
        some "Contents/Resources/other.css: changed") r.text
    let p ← variant t "prog"
    flip (p / "IDEiL-CAD.app/Contents/Frameworks/libideil_engine.dylib") 20000
    let r ← checkApp (p / "IDEiL-CAD.app")
    check "a flipped byte in a program is reported under Programs"
      (((group r "Programs").bind (·.problems[0]?)) ==
        some "Contents/Frameworks/libideil_engine.dylib: changed") r.text
    let m ← variant t "missing"
    IO.FS.removeFile (m / res / "src/b.c")
    let r ← checkApp (m / "IDEiL-CAD.app")
    check "a missing file is reported (under Source, once)"
      (((group r "Source").map (·.problems)) ==
        some #["Contents/Resources/src/b.c: missing from the app"]) r.text
    let e ← variant t "extra"
    IO.FS.writeFile (e / res / "added.txt") "new\n"
    let r ← checkApp (e / "IDEiL-CAD.app")
    check "an extra file is reported"
      (((group r "Other files").bind (·.problems[0]?)) ==
        some "Contents/Resources/added.txt: not in BUILD-OUTPUTS.json") r.text
    let d ← variant t "damaged"
    IO.FS.writeFile (d / res / "BUILD-OUTPUTS.json") "{\"schema\": \"ideil-build-outputs/1\", "
    let r ← checkApp (d / "IDEiL-CAD.app")
    check "a damaged manifest gives a clear message"
      ((r.error?.getD "").startsWith "BUILD-OUTPUTS.json is damaged: " &&
        r.lines[0]!.startsWith "This build could not be verified: BUILD-OUTPUTS.json is damaged")
      r.text
    let x ← variant t "escape"
    let txt ← IO.FS.readFile (x / res / "BUILD-OUTPUTS.json")
    IO.FS.writeFile (x / res / "BUILD-OUTPUTS.json")
      (txt.replace "\"Contents/Resources/other.css\"" "\"../../../etc/hosts\"")
    let r ← checkApp (x / "IDEiL-CAD.app")
    check "a path outside the app in the manifest is refused, naming it"
      ((r.error?.getD "").endsWith "leaves the app or is malformed: \"../../../etc/hosts\"") r.text
    let exe := t / "fresh/IDEiL-CAD.app/Contents/MacOS/IDEiL"
    let a1 ← Ideil.Project.BuildVerify.appOf exe
    let a2 ← Ideil.Project.BuildVerify.appOf (t / "fresh/ideil")
    let a3 ← Ideil.Project.BuildVerify.appOf (t / "ideil")
    check "the app is found from a program in it and from the terminal editor beside it"
      (a1 == some (t / "fresh/IDEiL-CAD.app") && a2 == some (t / "fresh/IDEiL-CAD.app") &&
        a3.isNone)
      s!"{a1} {a2} {a3}"
    let r ← checkApp (t / "nothing.app")
    check "no app at the path: a clear message" (r.error?.isSome && !r.ok) r.text
    -- the app named with a trailing slash (shell completion of a folder): the same app, and the
    -- terminal editor is looked for beside it, not inside it
    let r ← checkApp ((t / "fresh/IDEiL-CAD.app").toString ++ "/")
    check "a fresh test app named with a trailing slash: the terminal editor matches"
      (r.ok && ((group r "Terminal editor").map (·.verdict)) == some .matches) r.text
    let te ← variant t "term"
    flip (te / "ideil") 20000
    for form in ["/", "/.", "//"] do
      let r ← checkApp ((te / "IDEiL-CAD.app").toString ++ form)
      check s!"a changed terminal editor is reported with the app named IDEiL-CAD.app{form}"
        (!r.ok && ((group r "Terminal editor").map (·.verdict)) == some .differs &&
          ((group r "Terminal editor").bind (·.problems[0]?)) ==
            some "ideil (beside the app): changed") r.text
    -- the editor's identity overwritten and signed again; bytes appended after its signature
    let fo ← variant t "forged"
    let eb ← IO.FS.readBinFile (fo / "ideil")
    let some at_ := Ideil.Project.BuildVerify.find? eb Ideil.Project.BuildVerify.marker
      | check "Verify editor: the test editor has an identity slot" false ""
    let forgedB := (List.range 12).foldl (fun b i =>
      b.set! (at_ + 16 + i) ("0.0.9-FORGED".toUTF8[i]!)) eb
    IO.FS.writeBinFile (fo / "ideil") forgedB
    discard <| IO.Process.output { cmd := "codesign", args := #["--force", "--sign", "-",
      (fo / "ideil").toString] }
    let r ← checkApp (fo / "IDEiL-CAD.app")
    check "Verify editor: an identity overwritten and signed again: the editor differs"
      (!r.ok && ((group r "Terminal editor").map (·.problems.any
        (·.startsWith "ideil (beside the app): its identity is not this build's"))) == some true)
      r.text
    let ap ← variant t "appended"
    IO.FS.writeBinFile (ap / "ideil") (eb ++ ByteArray.mk (List.replicate 8 0).toArray)
    let r ← checkApp (ap / "IDEiL-CAD.app")
    check "Verify editor: bytes appended after its signature: the editor differs"
      (!r.ok && ((group r "Terminal editor").map (·.problems.contains
        "ideil (beside the app): 8 bytes follow its code signature")) == some true) r.text
    let real ← IO.FS.realPath (te / "IDEiL-CAD.app")
    let r ← checkApp ((te / "IDEiL-CAD.app").toString ++ "/.")
    check "the report names the app's real path" (r.app == real.toString) r.app
    -- a folder of the manual that cannot be listed: a report with the reason, from the check and
    -- from the job, never an exception
    let lk ← variant t "locked"
    let locked := lk / res / "docs/html-multi/locked"
    IO.FS.createDir locked
    discard <| IO.Process.output { cmd := "chmod", args := #["000", locked.toString] }
    let r ← try checkApp (lk / "IDEiL-CAD.app") catch e => pure { error? := some s!"THROWN {e}" }
    let j ← Ideil.Project.BuildVerify.job (pure (some (lk / "IDEiL-CAD.app")))
    discard <| IO.Process.output { cmd := "chmod", args := #["755", locked.toString] }
    check "a manual folder that cannot be read: the check reports why, it does not throw"
      (!r.ok && r.lines[0]!.startsWith "This build could not be verified: permission denied" &&
        !(r.error?.getD "").startsWith "THROWN") r.text
    check "a manual folder that cannot be read: the job's report says why"
      (!j.ok && j.lines[0]!.startsWith "This build could not be verified: permission denied") j.text
    let j ← Ideil.Project.BuildVerify.job (throw (IO.userError "no executable path"))
    check "an exception of the job itself is the report's error (the dialog's answer)"
      (j.error? == some "no executable path") j.text
  finally
    try Ideil.Rt.IO.removeAll t catch _ => pure ()

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  command check
  reducer check "app" (WebTabs.gui)
  reducer check "terminal" tui
  pure_ check
  onApps check

end BuildVerifyTests
