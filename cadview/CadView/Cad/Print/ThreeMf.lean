/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Print.Stl
import LeanKernel.Draw

/-!
# 3MF files

`threeMf` writes named shells as one 3MF file: a zip archive with a list of the content types, a
relationship that says which part is the model, and the model in XML. The unit is the millimetre,
each body is an object with its name, and each object is an item to build at the place where it is.
A body with a color refers to a base material of that color, which programs use to show it.

The parts of the archive are stored without compression, which the format allows, so a file is about
as long as its text.

## References

* 3D Manufacturing Format, Core Specification and Reference Guide, version 1.4.0
  (<https://github.com/3MFConsortium/spec_core>), chapters 2 to 5 and appendix C.
* APPNOTE.TXT, .ZIP File Format Specification (PKWARE), sections 4.3 and 4.4.

## Tags

CAD, 3D printing, 3MF, zip
-/

namespace CadView.Cad.Print

open LeanKernel

/-! ### The archive -/

/-- The largest file of this writer in bytes, below the 32 bits that a plain archive has for a
length. -/
def maxArchive : Nat := 2 ^ 31

/-- The date of all entries, 1 January 1980, as an archive writes it: the format has no other word
for "no date", and the same part gives the same file. -/
private def zipDate : UInt16 := 0x21

/-- What the header of an entry and its line in the directory have in common: the version, the flag
for names in UTF-8, no compression, no time, the check sum, the length twice, and the length of the
name with no extra field. -/
private def entryFields (b : ByteArray) (name data : ByteArray) (sum : UInt32) : ByteArray :=
  let b := push16 (push16 (push16 (push16 (push16 b 20) 0x800) 0) 0) zipDate
  let b := push32 (push32 (push32 b sum) data.size.toUInt32) data.size.toUInt32
  push16 (push16 b name.size.toUInt16) 0

/-- A zip archive of `entries`, each a name and its bytes, stored without compression. An archive
that would be longer than `maxArchive` is an error. -/
def zip (entries : Array (String × ByteArray)) : Except String ByteArray := do
  let long := entries.foldl (fun n (name, data) => n + data.size + 2 * name.utf8ByteSize + 200) 200
  if long > maxArchive || entries.size ≥ 2 ^ 16 then
    throw "the file would be longer than two gigabytes. Choose a coarser accuracy"
  let mut out := ByteArray.emptyWithCapacity long
  let mut directory := ByteArray.empty
  for (name, data) in entries do
    let name := name.toUTF8
    let sum := Draw.crc data
    let at_ := out.size
    out := entryFields (push32 out 0x04034b50) name data sum ++ name ++ data
    directory := entryFields (push16 (push32 directory 0x02014b50) 20) name data sum
    -- No comment, the first disk, no attributes, and where the entry starts.
    directory := push32 (push16 (push16 (push16 directory 0) 0) 0) 0
    directory := push32 directory at_.toUInt32 ++ name
  let start := out.size
  out := out ++ directory
  let n := entries.size.toUInt16
  out := push16 (push16 (push16 (push16 (push32 out 0x06054b50) 0) 0) n) n
  return push16 (push32 (push32 out directory.size.toUInt32) start.toUInt32) 0

/-! ### The model -/

/-- `t` as the value of an attribute of XML. A character that XML 1.0 does not allow becomes `?`. -/
def xmlText (t : String) : String :=
  t.foldl (init := "") fun out c =>
    if c == '&' then out ++ "&amp;" else if c == '<' then out ++ "&lt;"
    else if c == '>' then out ++ "&gt;" else if c == '"' then out ++ "&quot;"
    else if c.toNat < 32 || c.toNat == 0xFFFE || c.toNat == 0xFFFF then out.push '?'
    else out.push c

/-- The number `x`, whose size is 0 or from a millionth to a million, in decimals: nine digits that
count, which tell every number of 32 bits from its neighbors, without zeros at the end. -/
def decimalText (x : Float) : String := Id.run do
  let y := x.abs
  if y == 0 then return "0"
  let mut places := 2
  let mut scale := 100.0
  while places < 15 && y * scale < 1e8 do
    places := places + 1
    scale := scale * 10
  let digits := toString (y * scale).round.toUInt64
  let digits := "".pushn '0' (places + 1 - digits.length) ++ digits
  let whole := (digits.dropEnd places).toString
  let tail := ((digits.takeEnd places).dropEndWhile (· == '0')).toString
  let sign := if x < 0 then "-" else ""
  return if tail.isEmpty then sign ++ whole else s!"{sign}{whole}.{tail}"

/-- The six hexadecimal digits of a color `0x00RRGGBB`. -/
private def hex (c : UInt32) : String :=
  let ds := (Nat.toDigits 16 (c.toNat % 2 ^ 24)).map Char.toUpper
  String.ofList (List.replicate (6 - ds.length) '0' ++ ds)

/-- A shell with the name and the color of its body. -/
structure Named where
  /-- The name. -/
  name : String
  /-- The color, `0x00RRGGBB`, where the body has one. -/
  color : Option UInt32 := none
  /-- The shell. -/
  shell : Shell
  deriving Inhabited

/-- The part of the archive with the bodies `l`. `title` names the whole, and `note` says how
accurate it is. -/
def modelPart (title note : String) (l : Array Named) : ByteArray := Id.run do
  let colored := l.filter (·.color.isSome)
  let mut b := ByteArray.empty
  let line (b : ByteArray) (t : String) : ByteArray := (b ++ t.toUTF8).push 10
  b := line b "<?xml version=\"1.0\" encoding=\"UTF-8\"?>"
  b := line b "<model unit=\"millimeter\" xml:lang=\"en-US\" \
    xmlns=\"http://schemas.microsoft.com/3dmanufacturing/core/2015/02\">"
  b := line b s!"<metadata name=\"Title\">{xmlText title}</metadata>"
  b := line b s!"<metadata name=\"Description\">{xmlText note}</metadata>"
  b := line b "<metadata name=\"Application\">IDEiL-CAD</metadata>"
  b := line b "<resources>"
  -- The materials have the number after those of the objects.
  let group := l.size + 1
  if !colored.isEmpty then
    b := line b s!"<basematerials id=\"{group}\">"
    for x in colored do
      b := line b s!"<base name=\"{xmlText x.name}\" displaycolor=\"#{hex (x.color.getD 0)}\"/>"
    b := line b "</basematerials>"
  let mut material := 0
  for i in [0:l.size] do
    let x := l[i]!
    let of_ := if x.color.isNone then "" else s!" pid=\"{group}\" pindex=\"{material}\""
    if x.color.isSome then material := material + 1
    b := line b s!"<object id=\"{i + 1}\" type=\"model\" name=\"{xmlText x.name}\"{of_}>"
    b := line b "<mesh>\n<vertices>"
    for p in x.shell.points do
      b := line b s!"<vertex x=\"{decimalText p.x}\" y=\"{decimalText p.y}\" \
        z=\"{decimalText p.z}\"/>"
    b := line b "</vertices>\n<triangles>"
    for (p, q, r) in x.shell.tris do
      b := line b s!"<triangle v1=\"{p}\" v2=\"{q}\" v3=\"{r}\"/>"
    b := line b "</triangles>\n</mesh>\n</object>"
  b := line b "</resources>\n<build>"
  for i in [0:l.size] do b := line b s!"<item objectid=\"{i + 1}\"/>"
  return line b "</build>\n</model>"

/-- The 3MF file of the bodies `l` with the title `title` and the description `note`. -/
def threeMf (title note : String) (l : Array Named) : Except String ByteArray :=
  let types := "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
    <Types xmlns=\"http://schemas.openxmlformats.org/package/2006/content-types\">\n\
    <Default Extension=\"rels\" \
    ContentType=\"application/vnd.openxmlformats-package.relationships+xml\"/>\n\
    <Default Extension=\"model\" \
    ContentType=\"application/vnd.ms-package.3dmanufacturing-3dmodel+xml\"/>\n</Types>\n"
  let links := "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
    <Relationships xmlns=\"http://schemas.openxmlformats.org/package/2006/relationships\">\n\
    <Relationship Target=\"/3D/3dmodel.model\" Id=\"rel0\" \
    Type=\"http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel\"/>\n</Relationships>\n"
  zip #[("[Content_Types].xml", types.toUTF8), ("_rels/.rels", links.toUTF8),
    ("3D/3dmodel.model", modelPart title note l)]

end CadView.Cad.Print
