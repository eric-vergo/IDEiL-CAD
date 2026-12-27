/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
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

/-- A terminating decimal, in units of `10 ^ (-places)`. -/
structure Decimal where
  /-- Signed number of units. -/
  coeff : Int
  /-- Number of digits after the decimal point, before removing trailing zeros. -/
  places : Nat

/-- Equality in the whole units used by the exact triangle tests. -/
def Decimal.represents (d : Decimal) (x : Float) : Prop :=
  d.coeff * 2 ^ 1074 = whole x * 10 ^ d.places

/-- Low bits that can be omitted when a whole number has at most 24 significant bits. -/
private def lowBits (w : Int) : Nat :=
  if w == 0 then 1074 else w.natAbs.log2 - 23

/-- Express the binary value in decimals without rounding. A Float32 has at most 24
significant bits. Drop the low zero bits first, retaining all bits if dropping them
would lose information. Multiplication by `5 ^ n` changes units of `2 ^ (-n)` to
units of `10 ^ (-n)`. -/
def exactDecimal (x : Float) : Decimal :=
  let w := whole x
  let k := min 1074 (lowBits w)
  let m := w >>> k
  if m * 2 ^ k = w then ⟨m * 5 ^ (1074 - k), 1074 - k⟩ else ⟨w * 5 ^ 1074, 1074⟩

/-- Decimal conversion preserves the value used for exact plane tests. -/
theorem exactDecimal_represents (x : Float) : (exactDecimal x).represents x := by
  have encode (m : Int) (k : Nat) (hk : k ≤ 1074) (hm : m * 2 ^ k = whole x) :
      m * 5 ^ (1074 - k) * 2 ^ 1074 = whole x * 10 ^ (1074 - k) := by
    have h : (2 : Int) ^ 1074 = 2 ^ k * 2 ^ (1074 - k) := by
      rw [← Int.pow_add, Nat.add_sub_of_le hk]
    have five : (5 : Int) * 2 = 10 := by decide
    rw [h, Int.mul_assoc, Int.mul_left_comm (5 ^ (1074 - k)), ← Int.mul_pow,
      five, ← Int.mul_assoc, hm]
  simp only [Decimal.represents, exactDecimal]
  split
  · rename_i hm
    exact encode _ _ (Nat.min_le_left _ _) hm
  · exact encode (whole x) 0 (Nat.zero_le _) (by simp)

/-- Place the decimal point and omit trailing zeros in the fractional part. -/
def Decimal.text (d : Decimal) : String :=
  let digits := toString d.coeff.natAbs
  let digits := "".pushn '0' (d.places + 1 - digits.length) ++ digits
  let front := (digits.dropEnd d.places).toString
  let tail := ((digits.takeEnd d.places).dropEndWhile (· == '0')).toString
  let sign := if d.coeff < 0 then "-" else ""
  if tail.isEmpty then sign ++ front else s!"{sign}{front}.{tail}"

/-- The exact decimal expansion of the file coordinate `x`. -/
def decimalText (x : Float) : String := (exactDecimal x).text

/-- One vertex in the model part, in the same order as the checked points. -/
def vertexLine (p : F3) : String :=
  let q := liftPoint (writtenPoint p)
  s!"<vertex x=\"{decimalText q.x}\" y=\"{decimalText q.y}\" z=\"{decimalText q.z}\"/>"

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
      b := line b (vertexLine p)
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
