/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilArt.Sheets
import IdeilArt.IconCheck
import Ideil.Core.Version
import PILean.Trust.Sha256

/-!
# `ideil-art`: IDEiL's pictures

The command-line program that draws IDEiL's own pictures with PILean, at build time. No IDEiL
executable links it.

```
ideil-art logo OUT.png              the Welcome mark (256 px), also the manual's logo
ideil-art icons OUT.bin             the drawn file icons, the store the GUI reads
ideil-art iconset DIR               DIR/icon_16x16.png … icon_512x512@2x.png (iconutil packs them)
ideil-art dmg DIR [--version V] [--arch A]
                                    DIR/dmg-background.png (72 dpi) and @2x (144 dpi)
ideil-art check [--record]          the pictures' SHA-256 against tests/art/hashes.txt, the plates'
                                    contrast and rows, glyphs, icon rim, faces and pixel steps
                                    --record writes the file
ideil-art check --selftest          plant hash, picture and glyph errors, marks on and beyond
                                    the rim, swapped tones, a missing row and a blended pixel
ideil-art contact OUT.png           the file icons' contact sheet
ideil-art compare OLD DIR APPS.png  sheets of the old pictures in OLD (logo.png, icon_*.png,
                                    dmg-background.png) beside the new, into DIR
```

The output is deterministic: the same sources give the same bytes (PILean's rasteriser works in
integers after a few basic floating-point operations, and its PNG writer is a function of its
input), so the build's pictures can be checked against recorded hashes.
-/

namespace IdeilArt.Main

open PILean IdeilArt

/-- Writes PNG bytes of `im` to `path` with a pixel density of `dpi` (none: no `pHYs`). -/
def writePng (path : System.FilePath) (im : Image) (dpi : Option Nat := none) : IO Unit := do
  let md : Png.Metadata := { pixelsPerMetre := dpi.bind Png.Metadata.dpi }
  match im.writePng md with
  | .ok b => IO.FS.writeBinFile path b
  | .error e => throw (IO.userError s!"ideil-art: {path}: {e.toString}")

/-- The PNG bytes of `im` (the check hashes these). -/
def pngBytes (im : Image) (dpi : Option Nat := none) : ByteArray :=
  (im.writePng { pixelsPerMetre := dpi.bind Png.Metadata.dpi }).toOption.getD .empty

/-- The 1× and 2× disk-image backgrounds' file names. -/
def dmgFiles : String × String := ("dmg-background.png", "dmg-background@2x.png")

/-- Every picture the build makes, by name, as the bytes the build writes: the Welcome mark, the
iconset, the disk-image backgrounds for the current version and `arm64`, and the file-icon
store. -/
def pictures (logo : Image := Icon.render Icon.logoSize) : Array (String × ByteArray) :=
  #[("logo.png", pngBytes logo)] ++
    (Icon.iconset.map fun (f, n) => (s!"iconset/{f}", pngBytes (Icon.render n))) ++
    #[(dmgFiles.1, pngBytes (Dmg.background 1 Ideil.version) (some 72)),
      (dmgFiles.2, pngBytes (Dmg.background 2 Ideil.version) (some 144)),
      ("file-icons.bin", FileIcons.store FileIcons.bitmaps)]

/-- The recorded hashes' file, from the repository root. -/
def hashFile : System.FilePath := "tests" / "art" / "hashes.txt"

/-- `name  sha256` lines of the pictures. -/
def hashLines (ps : Array (String × ByteArray)) : Array String :=
  ps.map fun (n, b) => s!"{Sha256.hex (Sha256.hash b)}  {n}"

/-- The problems of a check: a picture whose hash is not the recorded one (or has none), a
recorded name the build no longer makes, plates under 4.5 to 1, plates off the label rows, text
without glyphs, a mark on or beyond the rim, wrong face tones or depth, or blended steps. -/
def problems (ps : Array (String × ByteArray)) (recorded : Array String) (b1 : Image) :
    Array String := Id.run do
  let mut out := #[]
  let drawn := hashLines ps
  for l in drawn do
    if !recorded.contains l then
      out := out.push s!"not the recorded hash: {l}"
  for l in recorded do
    let name := (l.splitOn "  ").getLast!
    if !(ps.any (·.1 == name)) then out := out.push s!"recorded but not drawn: {name}"
  for (f, n) in Icon.iconset do
    let some (_, bytes) := ps.find? (·.1 == s!"iconset/{f}") | continue
    let .ok im := Image.readPng bytes | out := out.push s!"{f}: invalid PNG"; continue
    for err in Icon.problems n im do out := out.push s!"{f}: {err}"
  let (cw, cb) := Dmg.plateContrast
  if min cw cb < 4.5 then out := out.push s!"plate contrast below 4.5:1 (white {cw}, black {cb})"
  if !Dmg.platesAtRows b1 then out := out.push "the label plates are not at the label rows"
  for t in Dmg.fixedText ++ #[Ideil.version, Dmg.defaultArch] do
    if !(Dmg.missing t).isEmpty then out := out.push s!"no glyph for {Dmg.missing t} in {t}"
  return out

/-- The recorded lines (blank lines and `#` comments skipped). -/
def readRecorded : IO (Array String) := do
  let t ← IO.FS.readFile hashFile
  return ((t.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#").toArray

/-- `check`: exit 1 on any problem. -/
def check (record : Bool) : IO UInt32 := do
  let ps := pictures
  let b1 := Dmg.background 1 Ideil.version
  if record then
    let head := "# SHA-256 of the pictures `ideil-art` draws " ++
      "(`ideil-art check --record` writes it)."
    IO.FS.writeFile hashFile ("\n".intercalate (head :: (hashLines ps).toList) ++ "\n")
    IO.println s!"art-sync: recorded {ps.size} pictures in {hashFile}"
    return 0
  let probs := problems ps (← readRecorded) b1
  let (cw, cb) := Dmg.plateContrast
  IO.println s!"art-sync: plate {Dmg.plateFill.hex}: white label {cw}:1, black label {cb}:1"
  for p in probs do IO.println s!"art-sync: {p}"
  IO.println s!"art-sync: {if probs.isEmpty then "PASS" else
    "FAIL (after a deliberate change: lake exe ideil-art check --record)"}"
  return if probs.isEmpty then 0 else 1

/-- `check --selftest`: the check must find a changed pixel of the Welcome mark, a changed
recorded hash, a missing picture, a text without glyphs, marks on and beyond the rim, swapped
tone fractions, a missing top row and a blended pixel. -/
def selftest : IO UInt32 := do
  let recorded := (← readRecorded).filter (·.endsWith "  logo.png")
  let b1 := Dmg.background 1 Ideil.version
  let logo := Icon.render Icon.logoSize
  let px := logo.getpixel 128 128
  let planted := logo.putpixel 128 128 { px with r := px.r + 1 }
  let ps := #[("logo.png", pngBytes logo)]
  let cases : Array (String × Bool) :=
    #[("a changed pixel of the Welcome mark",
        (problems (ps.set! 0 ("logo.png", pngBytes planted)) recorded b1).any
          (·.endsWith "  logo.png")),
      ("a changed recorded hash",
        (problems ps (recorded.map fun l =>
          if l.endsWith "  logo.png" then "bad" ++ l else l) b1).any (·.endsWith "  logo.png")),
      ("a picture the build no longer makes",
        (problems (ps.filter (·.1 != "logo.png")) recorded b1).contains
          "recorded but not drawn: logo.png"),
      ("a text without glyphs", !(Dmg.missing "☃").isEmpty)] ++ Icon.plants
  let mut ok := true
  for (n, found) in cases do
    IO.println s!"art-sync selftest: {if found then "caught" else "MISSED"}: {n}"
    ok := ok && found
  IO.println s!"art-sync selftest: {if ok then "PASS" else "FAIL"}"
  return if ok then 0 else 1

/-- The value after `flag` in `args`, if any. -/
def flag? (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => some v
  | _ => none

/-- Reads a PNG file. -/
def readPng (path : System.FilePath) : IO Image := do
  match Image.readPng (← IO.FS.readBinFile path) with
  | .ok im => return im
  | .error e => throw (IO.userError s!"ideil-art: {path}: {e.toString}")

/-- `compare OLD DIR APPS`: the comparison sheets and `DIR/differences.txt`. -/
def compare (old dir : System.FilePath) (apps : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let appsIm ← readPng apps
  let mut lines : Array String := #[]
  -- the Welcome mark
  let oldLogo ← readPng (old / "logo.png")
  let newLogo := Icon.render Icon.logoSize
  writePng (dir / "logo-compare.png") (Sheets.compare "Welcome mark, 256 px" oldLogo newLogo)
  for (g, name) in [(Sheets.lightPanel.1, "light"), (Sheets.darkPanel.1, "dark")] do
    if let some d := Sheets.diff oldLogo newLogo g then
      lines := lines.push s!"logo.png over the {name} panel: {d.line}"
  -- every icon size
  let mut olds : Array (Nat × Image) := #[]
  for (f, n) in Icon.iconset do
    let p := old / f
    if ← p.pathExists then
      let im ← readPng p
      if !(olds.any (·.1 == n)) then olds := olds.push (n, im)
      if let some d := Sheets.diff im (Icon.render n) Sheets.lightPanel.1 then
        lines := lines.push s!"{f} ({n} px) over the light panel: {d.line}"
  writePng (dir / "icon-sizes-compare.png")
    (Sheets.iconSizes (fun n => (olds.find? (·.1 == n)).map (·.2)) Icon.render)
  -- the disk-image window
  let oldArt ← readPng (old / dmgFiles.1)
  let newArt := Dmg.background 1 Ideil.version
  if let some d := Sheets.diff oldArt newArt (rgb 0 0 0) then
    lines := lines.push s!"{dmgFiles.1}: {d.line}"
  let oldArt2 ← readPng (old / dmgFiles.2)
  if let some d := Sheets.diff oldArt2 (Dmg.background 2 Ideil.version) (rgb 0 0 0) then
    lines := lines.push s!"{dmgFiles.2}: {d.line}"
  let oldIcon := (olds.find? (·.1 == 128)).map (·.2) |>.getD (Icon.render 128)
  for (darkBar, name) in [(false, "light"), (true, "dark")] do
    writePng (dir / s!"dmg-window-{name}.png")
      (Sheets.windows oldArt newArt oldIcon (Icon.render 128) appsIm darkBar)
  IO.FS.writeFile (dir / "differences.txt") ("\n".intercalate lines.toList ++ "\n")
  for l in lines do IO.println l

/-- The usage text. -/
def usage : String :=
  "usage: ideil-art logo OUT.png | icons OUT.bin | iconset DIR | dmg DIR [--version V] \
    [--arch A] | check [--record | --selftest] | contact OUT.png | compare OLD DIR APPS.png"

/-- Runs one command (see the module docstring). -/
def run (args : List String) : IO UInt32 := do
  match args with
  | ["logo", out] => writePng out (Icon.render Icon.logoSize); return 0
  | ["icons", out] => IO.FS.writeBinFile out (FileIcons.store FileIcons.bitmaps); return 0
  | ["iconset", dir] =>
    IO.FS.createDirAll dir
    for (f, n) in Icon.iconset do writePng (System.FilePath.mk dir / f) (Icon.render n)
    return 0
  | "dmg" :: dir :: rest =>
    let version := (flag? rest "--version").getD Ideil.version
    let arch := (flag? rest "--arch").getD Dmg.defaultArch
    for t in [version, arch] do
      if !(Dmg.missing t).isEmpty then
        IO.eprintln s!"ideil-art: no glyph for {Dmg.missing t} in {t}"; return 1
    IO.FS.createDirAll dir
    writePng (System.FilePath.mk dir / dmgFiles.1) (Dmg.background 1 version arch) (some 72)
    writePng (System.FilePath.mk dir / dmgFiles.2) (Dmg.background 2 version arch) (some 144)
    let (cw, cb) := Dmg.plateContrast
    IO.println s!"plate {Dmg.plateFill.hex}: white label {cw}:1, black label {cb}:1"
    return 0
  | ["check"] => check false
  | ["check", "--record"] => check true
  | ["check", "--selftest"] => selftest
  | ["contact", out] => writePng out Sheets.contactSheet; return 0
  | ["compare", old, dir, apps] => compare old dir apps; return 0
  | ["--help"] => IO.println usage; return 0
  | _ => IO.eprintln usage; return 2

end IdeilArt.Main

/-- The entry point: `IdeilArt.Main.run`. -/
def main (args : List String) : IO UInt32 := IdeilArt.Main.run args
