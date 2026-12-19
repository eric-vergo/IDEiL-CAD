/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean.Data.Json
import Ideil.Core.Version
import Ideil.Project.ConfigDir
import Ideil.Rt.IO
import Ideil.Rt.SharedRuntime
import Ideil.UI.VerifyBuild

/-!
# Verify This Build: an app checked against its build manifests

**Help: Verify This Build** (and `ideil --verify-build`) calculates the hashes of an IDEiL app
again. It compares them with the two manifests that `scripts/bundle-app.sh` put into the app
(`docs/design/build-manifests.md`):

* `Contents/Resources/BUILD-INPUTS.json`: what went into the build (the hash of the source, the
  toolchain, the flavor (`flavour`), …);
* `Contents/Resources/BUILD-OUTPUTS.json`: the sha256 and size of each file of the app. It also
  has the manual as one tree hash, and the terminal editor next to the app (`extra.ideil`). The
  files of the signature, the manual and the manifest itself are not in the file list.

The rules are those of `scripts/build-manifest.py check`, the reference that the build runs:

* **Source**: the sha256 of the entry lines of `src/MANIFEST` is the `source.manifest_sha256` of
  BUILD-INPUTS.json. Its first twelve digits are the `source` of the identity. Each file that the
  MANIFEST lists has its hash and size.
* **Build record**: the sha256 of BUILD-INPUTS.json is the `inputs_sha256` of BUILD-OUTPUTS.json,
  and its first twelve digits are the `inputs` of the identity. The component flags must agree
  with the app. Only the first input schema can omit them.
* **Files**: each file has the hash and size that its `files` entry records, after `normalise`. For
  a Mach-O program, `normalise` cuts off the code signature, sets the fields that describe it to
  zero and resets the identity slot. No file is missing or extra.
* **Manual**: the sha256 of the sorted lines `<sha256>  <path>` of its files is the recorded tree
  hash.
* **Signature**: `codesign --verify --deep --strict` accepts the app.
* **Terminal editor** (the program next to the app, outside its seal): its normalized bytes have
  the recorded hash. The parts that the normalization does not include are checked separately
  (`editorProblems`):
  * the identity slot holds exactly the identity of the app and its `#` padding;
  * nothing follows the code signature;
  * `codesign --verify --strict` accepts the signature of the editor itself.

## What it protects against

The check finds accidental damage. It also finds any change by a person who does not sign the
app (or the terminal editor) again. It does not protect against a person who can write the app
and sign it again. The signature is ad hoc, with no signer to check. Thus a person who changes a
file can record its new hash in BUILD-OUTPUTS.json and sign the app again. The check then reports
a match (`Ideil.UI.VerifyBuild.scopeLine` says so in the report).

## Untrusted input

The manifests are read as untrusted input, with these limits:

* at most `maxManifestBytes`;
* nesting at most `maxDepth` deep;
* whole numbers only (`scanJson`, before the JSON parser of Lean sees the text);
* at most `maxFiles` entries;
* each path relative and inside the app (`relOk`: no `..`, no absolute path, no empty part);
* each hash 64 hex digits.

The check reports a manifest that breaks a rule as damaged, with the rule. The check never opens
a path that a manifest names. It walks the app and does not follow a symbolic link (`walk`, which
reports a link but does not read it). Then it finds the walked paths in the manifest. Thus a
manifest cannot make the check read anything outside the app. The check reads the terminal editor
from the folder of the app, by its recorded name. That name must be a plain file name (`nameOk`).

The check reads only the app (and the terminal editor next to it). It uses no network and no
settings folder.
-/

namespace Ideil.Project.BuildVerify

open Lean Ideil.Rt.IO Ideil.UI.VerifyBuild

/-! ## Limits and paths -/

/-- The largest manifest read (BUILD-OUTPUTS.json of a bundle with the Language Reference is
about 300 KB). -/
def maxManifestBytes : Nat := 64 * 1024 * 1024

/-- The deepest nesting of arrays and objects that a manifest can have (the manifests use four
levels). -/
def maxDepth : Nat := 16

/-- The most entries that a manifest can list, and the most files that the walk of an app visits. -/
def maxFiles : Nat := 200000

/-- The longest path that a manifest can name, in bytes. -/
def maxPathBytes : Nat := 1024

/-- The deepest folder the walk of an app descends into. -/
def maxWalkDepth : Nat := 32

/-- The largest file size that a manifest can record (2⁴⁰ bytes). -/
def maxFileBytes : Nat := 2 ^ 40

/-- The input manifest's path in the app. -/
def inputsName : String := "Contents/Resources/BUILD-INPUTS.json"

/-- The output manifest's path in the app. -/
def outputsName : String := "Contents/Resources/BUILD-OUTPUTS.json"

/-- The manual's folder in the app, recorded as one tree hash. -/
def manualName : String := "Contents/Resources/docs/html-multi"

/-- The shipped source's folder in the app. -/
def srcName : String := "Contents/Resources/src"

/-- The folders whose files BUILD-OUTPUTS.json does not list: the signature's own and the manual. -/
def skipped : Array String := #["Contents/_CodeSignature", manualName]

/-- True if `p` is a path that a manifest can name. Such a path is relative, at most `maxPathBytes`,
and has no empty, `.` or `..` part. It has no backslash, NUL or other control character. -/
def relOk (p : String) : Bool :=
  !p.isEmpty && p.utf8ByteSize ≤ maxPathBytes && !p.startsWith "/" &&
    !p.any (fun c => c == '\\' || c.toNat < 0x20 || c.toNat == 0x7f) &&
    (p.splitOn "/").all (fun s => !s.isEmpty && s != "." && s != "..")

/-- True if `n` is a name that the terminal editor can have next to the app. Such a name has only
letters, digits, `.`, `_` and `-`, it is not `.` or `..`, and it has at most 64 characters. -/
def nameOk (n : String) : Bool :=
  !n.isEmpty && n.length ≤ 64 && n != "." && n != ".." &&
    n.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-')

/-- True if `s` is a sha256 as the manifests write it: 64 lowercase hex digits. -/
def hexOk (s : String) : Bool :=
  s.length == 64 && s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

/-! ## Reading the manifests -/

/-- The bounds that the text of a manifest must keep before it is parsed:

* at most `maxManifestBytes`;
* nesting at most `maxDepth` deep;
* each number a whole number of at most 20 digits, with no fraction and no exponent.

A manifest holds whole numbers only, so the check refuses all other numbers before the parse. -/
def scanJson (b : ByteArray) : Except String Unit := Id.run do
  if b.size > maxManifestBytes then
    return .error s!"it is larger than {maxManifestBytes / 1048576} MiB"
  let mut depth := 0
  let mut inStr := false
  let mut esc := false
  let mut num := 0
  for h : i in [0:b.size] do
    let c := b[i]
    if inStr then
      if esc then esc := false
      else if c == 92 then esc := true  -- a backslash
      else if c == 34 then inStr := false  -- a quote
      continue
    let isNumByte := (48 ≤ c && c ≤ 57) || c == 45  -- a digit or `-`
    if isNumByte then
      num := num + 1
      if num > 20 then return .error "it holds a number longer than 20 digits"
      continue
    if num > 0 && (c == 46 || c == 101 || c == 69 || c == 43) then  -- `.`, `e`, `E`, `+`
      return .error "it holds a number that is not a whole number"
    num := 0
    if c == 34 then inStr := true
    else if c == 91 || c == 123 then  -- `[`, `{`
      depth := depth + 1
      if depth > maxDepth then return .error s!"it is nested more than {maxDepth} levels deep"
    else if c == 93 || c == 125 then depth := depth - min depth 1  -- `]`, `}`
  return .ok ()

/-- The JSON value of the bytes of a manifest, inside the bounds of `scanJson`. -/
def parseJson (b : ByteArray) : Except String Json := do
  scanJson b
  let some s := String.fromUTF8? b | throw "it is not UTF-8 text"
  Json.parse s

/-- A string field of `j`. -/
def str (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k >>= (·.getStr?) with
  | .ok s => .ok s
  | .error _ => .error s!"no string `{k}`"

/-- One file as BUILD-OUTPUTS.json records it. -/
structure Entry where
  /-- The sha256 of its (normalized) bytes. -/
  sha256 : String
  /-- The size of its (normalized) bytes. -/
  bytes : Nat
  /-- True if the file is a Mach-O program (hashed after normalization). -/
  macho : Bool
deriving Repr, BEq, Inhabited

/-- What BUILD-OUTPUTS.json records. -/
structure Outputs where
  /-- The sha256 of BUILD-INPUTS.json. -/
  inputsSha : String
  /-- Every file of the app it lists, by path, in path order. -/
  files : Std.TreeMap String Entry
  /-- The manual: its file count and tree hash. The result is `none` when the app has no manual. -/
  manual? : Option (Nat × String)
  /-- The files beside the app (the terminal editor), by name. -/
  extra : Array (String × Entry)

/-- An `Entry` from its JSON object. -/
def entryOfJson (j : Json) : Except String Entry := do
  let sha256 ← str j "sha256"
  unless hexOk sha256 do throw s!"`sha256` is not 64 hex digits"
  let bytes ← (j.getObjVal? "bytes" >>= (·.getNat?)) |>.mapError fun _ => "no whole `bytes`"
  unless bytes ≤ maxFileBytes do throw "`bytes` is too large"
  let macho ← (j.getObjVal? "macho" >>= (·.getBool?)) |>.mapError fun _ => "no `macho` flag"
  return { sha256, bytes, macho }

/-- The schema BUILD-OUTPUTS.json names. -/
def outputsSchema : String := "ideil-build-outputs/1"

/-- The schema BUILD-INPUTS.json names. -/
def inputsSchema : String := "ideil-build-inputs/2"

/-- The fields of an object, or why there are none. -/
def objFields (j : Json) (what : String) : Except String (Array (String × Json)) :=
  match j with
  | .obj kvs => .ok (kvs.foldl (fun a k v => a.push (k, v)) #[])
  | _ => .error s!"`{what}` is not an object"

/-- BUILD-OUTPUTS.json's record, from its bytes (the bounds of the module docstring). -/
def parseOutputs (b : ByteArray) : Except String Outputs := do
  let j ← parseJson b
  let schema ← str j "schema"
  unless schema == outputsSchema do throw s!"its schema is not {outputsSchema}"
  let inputsSha ← str j "inputs_sha256"
  unless hexOk inputsSha do throw "`inputs_sha256` is not 64 hex digits"
  let fs ← objFields (← j.getObjVal? "files" |>.mapError fun _ => "no `files`") "files"
  if fs.size > maxFiles then throw s!"it lists more than {maxFiles} files"
  let mut files : Std.TreeMap String Entry := {}
  for (p, e) in fs do
    unless relOk p do throw s!"it names a path that leaves the app or is malformed: {repr p}"
    files := files.insert p (← (entryOfJson e).mapError fun m => s!"{p}: {m}")
  let manual? ← match j.getObjVal? "manual" with
    | .error _ | .ok .null => pure none
    | .ok m => do
      unless (← str m "path") == manualName do throw s!"`manual.path` is not {manualName}"
      let n ← (m.getObjVal? "files" >>= (·.getNat?)) |>.mapError fun _ => "no whole `manual.files`"
      let h ← str m "tree_sha256"
      unless hexOk h do throw "`manual.tree_sha256` is not 64 hex digits"
      pure (some (n, h))
  let extra ← match j.getObjVal? "extra" with
    | .error _ | .ok .null => pure #[]
    | .ok x => do
      let xs ← objFields x "extra"
      if xs.size > 16 then throw "it names more than 16 extra files"
      xs.mapM fun (n, e) => do
        unless nameOk n do throw s!"it names an extra file that is not a plain name: {repr n}"
        pure (n, ← (entryOfJson e).mapError fun m => s!"extra {n}: {m}")
  return { inputsSha, files, manual?, extra }

/-- What Verify This Build reads from BUILD-INPUTS.json. -/
structure Inputs where
  /-- `product` or `test`. -/
  flavour : String
  /-- The sha256 of src/MANIFEST's entry lines. -/
  sourceSha : String
  /-- The git commit the app was built from. -/
  commit : String
  /-- True if files of that commit were changed. -/
  dirty : Bool
  /-- Selected components, absent only for legacy records without a selection. -/
  components? : Option (Array String) := none
deriving Repr, BEq, Inhabited

/-- The fields of BUILD-INPUTS.json that the check uses, from its bytes. -/
def parseInputs (b : ByteArray) : Except String Inputs := do
  let j ← parseJson b
  let schema ← str j "schema"
  let legacy := schema == "ideil-build-inputs/1"
  unless legacy || schema == inputsSchema do throw "unsupported input schema"
  let components? ← match j.getObjVal? "components" with
    | .error _ =>
      unless legacy do throw "no `components`"
      pure none
    | .ok flags =>
      unless (← objFields flags "components").size == 3 do throw "expected three components"
      let mut selected := #[]
      for name in #["generator", "books", "manual"] do
        let enabled ← (flags.getObjVal? name >>= (·.getBool?)).mapError fun _ =>
          s!"no boolean `components.{name}`"
        if enabled then selected := selected.push name
      match j.getObjVal? "manual" with
      | .ok (.obj _) => unless selected.contains "manual" do throw "unexpected manual record"
      | .ok .null =>
        if selected.contains "manual" || selected.contains "books" then
          throw "missing manual record"
      | _ => throw "invalid manual record"
      pure (some selected)
  let flavour ← str j "flavour"
  unless flavour == "product" || flavour == "test" do throw "`flavour` is not product or test"
  let src ← j.getObjVal? "source" |>.mapError fun _ => "no `source`"
  let sourceSha ← str src "manifest_sha256"
  unless hexOk sourceSha do throw "`source.manifest_sha256` is not 64 hex digits"
  let commit ← str src "commit"
  let dirty ← (src.getObjVal? "dirty" >>= (·.getBool?)) |>.mapError fun _ => "no `source.dirty`"
  return { flavour, sourceSha, commit := (commit.take 64).toString, dirty, components? }

/-- The build identity that an `Info.plist` (XML) names under `IDEiLBuildIdentity`, at most 240
characters. The result is `none` when it names none. -/
def plistIdentity (text : String) : Option String := do
  let key := "<key>IDEiLBuildIdentity</key>"
  let rest := (text.splitOn key)[1]?
  let rest ← rest
  let rest := rest.trimAsciiStart.toString
  guard (rest.startsWith "<string>")
  let v := ((rest.drop 8).toString.splitOn "</string>")[0]!
  guard (v.length ≤ 240)
  return (v.replace "&lt;" "<" |>.replace "&gt;" ">" |>.replace "&amp;" "&")

/-- One line of src/MANIFEST after its first: `<sha256>  <bytes>  <path>`. -/
def manifestLine (l : String) : Except String (String × Nat × String) := do
  match l.splitOn "  " with
  | sha :: n :: rest@(_ :: _) =>
    let p := "  ".intercalate rest
    unless hexOk sha do throw s!"a line's hash is not 64 hex digits"
    let some bytes := n.toNat? | throw s!"a line's size is not a whole number"
    unless relOk p do throw s!"it names a path that leaves the source or is malformed: {repr p}"
    return (sha, bytes, p)
  | _ => throw "a line is not `<sha256>  <bytes>  <path>`"

/-- The index of the first newline of `b`. -/
def firstNewline (b : ByteArray) : Option Nat := Id.run do
  for h : i in [0:b.size] do
    if b[i] == 10 then return some i
  return none

/-- src/MANIFEST read: the bytes of its entry lines (all after the first line, which names the
identity) and the entries. -/
def parseManifest (b : ByteArray) : Except String (ByteArray × Array (String × Nat × String)) := do
  if b.size > maxManifestBytes then throw "it is too large"
  let some nl := firstNewline b | throw "it has no entry lines"
  let body := b.extract (nl + 1) b.size
  let some s := String.fromUTF8? body | throw "it is not UTF-8 text"
  let ls := (s.splitOn "\n").filter (!·.isEmpty)
  if ls.length > maxFiles then throw s!"it lists more than {maxFiles} files"
  let es ← ls.toArray.mapM manifestLine
  return (body, es)

/-! ## The normalization of a program -/

/-- The little-endian 32-bit word at `o` (0 past the end). -/
def u32 (b : ByteArray) (o : Nat) : Nat :=
  if o + 4 > b.size then 0 else
  b[o]!.toNat ||| (b[o + 1]!.toNat <<< 8) ||| (b[o + 2]!.toNat <<< 16) ||| (b[o + 3]!.toNat <<< 24)

/-- True if `b` begins as a thin 64-bit Mach-O file (at least its 32-byte header). -/
def isMacho (b : ByteArray) : Bool := b.size ≥ 32 && u32 b 0 == 0xFEEDFACF

/-- The offsets of the `__LINKEDIT` segment's and `LC_CODE_SIGNATURE`'s load commands of a Mach-O
file (`none` for each that is absent). A command that runs past the end or is shorter than eight
bytes ends the walk. -/
def loadCommands (b : ByteArray) : Option Nat × Option Nat := Id.run do
  let ncmds := u32 b 16
  let mut off := 32
  let mut linkedit := none
  let mut sig := none
  let linkName := "__LINKEDIT".toUTF8
  for _ in [0:ncmds] do
    if off + 8 > b.size then break
    let cmd := u32 b off
    let size := u32 b (off + 4)
    if cmd == 0x19 && off + 24 ≤ b.size then
      let name := b.extract (off + 8) (off + 24)
      let n := (List.range 16).find? (name[·]! == 0) |>.getD 16
      if name.extract 0 n == linkName then linkedit := some off
      else pure ()
    else if cmd == 0x1D then sig := some off
    if size < 8 then break
    off := off + size
  return (linkedit, sig)

/-- `b` with the `n` bytes from `o` set to `v` (those inside `b`). -/
def fill (b : ByteArray) (o n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut b := b
  for i in [o:min (o + n) b.size] do b := b.set! i v
  return b

/-- The first index at or after `start` where `needle` occurs in `hay` (`Ideil.Rt.bytesFind`). -/
def find? (hay needle : ByteArray) (start : Nat := 0) : Option Nat :=
  if start + needle.size > hay.size then none else
  if needle.size == 0 then some start else
  let i := (Ideil.Rt.bytesFind hay needle start.toUSize).toNat
  if i + needle.size ≤ hay.size then some i else none

/-- True if `needle` occurs in `hay` at index `i`. Each byte of `needle` is equal to the byte of
`hay` that it is over. A byte after the end of `hay` is no match. -/
def occursAt (hay needle : ByteArray) (i : Nat) : Bool :=
  (List.range needle.size).all fun j => hay[i + j]? == needle[j]?

/-- The same search as `find?`, in Lean: the specification that `find?` is tested against. The
result is the first index from `start` on at which `needle` occurs (`occursAt`), of the indices
where `needle` fits in `hay`. An empty `needle` is found at `start` when `start` is inside `hay`
or at its end. -/
def findSpec? (hay needle : ByteArray) (start : Nat := 0) : Option Nat :=
  if needle.size == 0 then (if start ≤ hay.size then some start else none) else
  ((List.range (hay.size + 1 - needle.size - start)).map (start + ·)).find? (occursAt hay needle)

/-- The marker of the identity slot, taken from the slot of this program. One literal of the marker
here makes a second slot in the binary, so this module does not write one. -/
def marker : ByteArray := Ideil.identitySlot.toUTF8.extract 0 16

/-- The identity slot's size after the marker. -/
def slotBytes : Nat := 240

/-- The normalized bytes of a file, as `scripts/build-manifest.py` makes them. For a Mach-O file
with a code signature, these are the bytes before the signature. In them, these fields are set to
zero: the `dataoff` and `datasize` of `LC_CODE_SIGNATURE`, and the `vmsize` and `filesize` of
`__LINKEDIT`. Then the 240 bytes after the identity marker are set to `#`. Two identity slots are
an error. -/
def normalise (b : ByteArray) : Except String ByteArray := do
  let mut d := b
  if isMacho b then
    if let (linkedit?, some sig) := loadCommands b then
      let dataoff := u32 b (sig + 8)
      d := (d.extract 0 dataoff)
      d := fill d (sig + 8) 8 0
      if let some l := linkedit? then
        d := fill (fill d (l + 32) 8 0) (l + 48) 8 0
  match find? d marker with
  | none => return d
  | some at_ =>
    if (find? d marker (at_ + 1)).isSome then throw "it holds two identity slots"
    return fill d (at_ + marker.size) slotBytes 35  -- `#`

/-- The offset and size of the code signature that `LC_CODE_SIGNATURE` (at offset `sig`)
describes. -/
def signatureSpan (b : ByteArray) (sig : Nat) : Nat × Nat := (u32 b (sig + 8), u32 b (sig + 12))

/-- The identity slot's bytes for `identity`, as `scripts/identity.sh stamp` writes them: the
identity, then `#` up to `slotBytes`. -/
def stampedSlot (identity : String) : ByteArray :=
  let id := identity.toUTF8
  id ++ ByteArray.mk (Array.replicate (slotBytes - min slotBytes id.size) 35)

/-- `b` as text to show in a problem: decoded with bad bytes replaced, at most 80 characters. -/
def shownBytes (b : ByteArray) : String :=
  let t := Ideil.Rt.IO.decodeLossy b
  if t.length ≤ 80 then t else (t.take 79).toString ++ "…"

/-- The problems in the bytes `b` of the terminal editor next to an app whose identity is
`identity`. These are problems in the parts that the normalization does not include. The result
is empty when there is no problem. These are the rules for a Mach-O program:

* it must carry a code signature that ends the file (nothing can follow it, and it cannot go past
  the end);
* its identity slot must hold exactly `stampedSlot identity`.

A file that is not a Mach-O program has none of these parts. -/
def editorProblems (b : ByteArray) (identity : String) : Array String := Id.run do
  if !isMacho b then return #[]
  let mut out := #[]
  match (loadCommands b).2 with
  | none => out := out.push "it carries no code signature"
  | some sig =>
    let (off, size) := signatureSpan b sig
    if b.size > off + size then
      out := out.push s!"{commas (b.size - (off + size))} bytes follow its code signature"
    else if b.size < off + size then
      out := out.push "its code signature runs past the end of the file"
  match find? b marker with
  | none => out := out.push "it holds no identity slot"
  | some at_ =>
    let slot := b.extract (at_ + marker.size) (at_ + marker.size + slotBytes)
    if slot != stampedSlot identity then
      let said := (Ideil.Rt.IO.decodeLossy slot).splitOn "#" |>.headD ""
      out := out.push s!"its identity is not this build's (it says {repr (shownBytes said.toUTF8)})"
  return out

/-! ## Reading the app -/

/-- The largest program file that a check reads fully (2 GiB). The check reads the executables of
the app into memory to normalize them and calculate their hashes. -/
def programMax : Nat := 2 * 1024 * 1024 * 1024

/-- The entry of a file as it is now: its normalized hash and size, and if it is a program. -/
def entryOf (p : System.FilePath) : IO Entry := do
  let head ← match ← readUser p 32 (truncate := true) with
    | .ok b _ => pure b
    | .absent => throw (IO.userError s!"{p}: no such file or directory")
    | .refused r => throw (IO.userError s!"{p} {r.text}")
  if isMacho head then
    match normalise (← readBytes p programMax) with
    | .ok n => return { sha256 := Ideil.Rt.sha256Bytes n, bytes := n.size, macho := true }
    | .error e => throw (IO.userError e)
  else
    let size := (← lstat p).size
    return { sha256 := ← Ideil.Rt.sha256File p.toString, bytes := size, macho := false }

/-- What a walk of a folder found: its regular files, and the paths that it did not read. Each path
that it did not read (a symbolic link, a special file, a folder too deep) has the reason. -/
structure Walk where
  /-- The regular files, relative to the walked folder, in path order. -/
  files : Array String := #[]
  /-- The regular files' sizes, in all. -/
  bytes : Nat := 0
  /-- The paths not read, with why. -/
  odd : Array (String × String) := #[]
  /-- The entries looked at so far: files, folders and the others (bounded by `maxFiles`). -/
  seen : Nat := 0

/-- Walks the folder `rel` of `root` (`""` for `root` itself) and does not follow a symbolic link.
It does not include the paths that `skip` names (and what is below them). It examines at most
`maxFiles` entries in total (folders and excluded entries count). It refuses a bundle with more. -/
def walk (root : System.FilePath) (skip : String → Bool) (rel : String := "")
    (depth : Nat := 0) (acc : Walk := {}) : IO Walk := do
  let mut acc := acc
  let dir := if rel.isEmpty then root else root / rel
  -- a folder's listing reads no more names than are left of the budget
  let (names, more) ← listDirMax dir (maxFiles - min maxFiles acc.seen)
  if more then throw (IO.userError s!"the app holds more than {maxFiles} entries")
  for e in names do
    let r := if rel.isEmpty then e else s!"{rel}/{e}"
    acc := { acc with seen := acc.seen + 1 }
    if skip r then continue
    let st ← try some <$> lstat (root / r) catch _ => pure none
    match (st.map (·.kind) : Option Kind) with
    | some .file =>
      acc := { acc with files := acc.files.push r, bytes := acc.bytes + ((st.map (·.size)).getD 0) }
    | some .dir =>
      if h : depth + 1 > maxWalkDepth then
        acc := { acc with odd := acc.odd.push (r, "a folder nested too deep (not read)") }
      else acc ← walk root skip r (depth + 1) acc
    | some .link => acc := { acc with odd := acc.odd.push (r, "a symbolic link (not followed)") }
    | some .other => acc := { acc with odd := acc.odd.push (r, "not a regular file") }
    | none => acc := { acc with odd := acc.odd.push (r, "cannot be read") }
  return acc
termination_by maxWalkDepth - depth
decreasing_by omega

/-- The manual's tree hash of `files` (path, sha256): the sha256 of the lines `<sha256>  <path>`
sorted by path, each ending in a newline. -/
def treeHash (files : Array (String × String)) : String :=
  let ls := (files.qsort (·.1 < ·.1)).map fun (p, h) => s!"{h}  {p}\n"
  Ideil.Rt.sha256Bytes (String.join ls.toList).toUTF8

/-- The app around a program at `exe`: `X.app` for `X.app/Contents/MacOS/<exe>`, else the app
bundle `Ideil.AppIdentity.bundle` beside `exe` (the terminal editor beside the app it was built
with). -/
def appOf (exe : System.FilePath) : IO (Option System.FilePath) := do
  let dir := exe.parent.getD "."
  if dir.fileName == some "MacOS" then
    if let some c := dir.parent then
      if c.fileName == some "Contents" then
        if let some a := c.parent then
          if a.extension == some "app" then return some a
  let beside := dir / Ideil.AppIdentity.bundle
  if ← isRealDir beside then return some beside
  return none

/-- What the check says when this program is not part of an app. -/
def noApp : String :=
  "this program is not part of an app (a development build has no build manifests)"

/-- The app that this program belongs to (`appOf` the executable that runs), if there is one. -/
def locate : IO (Option System.FilePath) := do
  let some exe ← (try some <$> IO.appPath catch _ => pure none) | return none
  appOf exe

/-! ## The check -/

/-- The ids of the checks that were canceled (`cancel`). -/
initialize cancelled : IO.Ref (Array Nat) ← IO.mkRef #[]

/-- Cancel check `run` (it ends at its next file). -/
def cancel (run : Nat) : IO Unit :=
  cancelled.modify fun a => if a.contains run then a else a.push run

/-- True if check `run` was canceled. -/
def isCancelled (run : Nat) : IO Bool := return (← cancelled.get).contains run

/-- The group a path of BUILD-OUTPUTS.json belongs to: 0 source, 1 build record, 2 programs,
3 other files. -/
def groupOf (p : String) (macho : Bool) : Nat :=
  if p.startsWith (srcName ++ "/") then 0
  else if p == inputsName then 1
  else if macho then 2
  else 3

/-- `codesign --verify --deep --strict` of `app`, with the `/usr/bin/codesign` of the system. When
`deep` is false (for a single program), it runs without `--deep`. It stops when `cancelled` says
so. The result is one of these:

* `none` when it did not run or was stopped;
* `some none` when it passed;
* else its first line of complaint. -/
def verifySignature (app : System.FilePath) (cancelled : IO Bool) (deep : Bool := true) :
    IO (Option (Option String)) := do
  let cs := "/usr/bin/codesign"
  unless ← fileExists cs do return none
  let args := (if deep then #["--verify", "--deep", "--strict"] else #["--verify", "--strict"])
  let c ← spawnUngated { cmd := cs, args := args.push app.toString,
                         stdout := .null, stderr := .piped }
  let errT ← drainTask c.stderr?
  let mut exit? := none
  repeat
    if let some s ← c.tryWait then
      exit? := some s
      break
    if ← cancelled then
      c.kill
      discard c.wait
      break
    IO.sleep 20
  let some code := exit? | return none
  let err := match ← IO.wait errT with | .ok s => s | .error _ => ""
  if code == 0 then return some none
  let line := ((err.splitOn "\n").filter (!·.trimAscii.isEmpty)).headD s!"exit {code}"
  return some (some (line.replace (app.toString ++ ": ") ""))

/-- `s` on one line, for the error of the report. Its lines are trimmed and joined by a space (an IO
error names its file on a second line). -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty))

/-- What the progress callback gets, and how often: every file. -/
abbrev OnProgress := Progress → IO Unit

/-- Read a manifest file of the app (at most `maxManifestBytes`, not through a link). -/
def readManifest (app : System.FilePath) (rel : String) : IO (Except String ByteArray) := do
  let p := app / rel
  let st ← try some <$> lstat p catch _ => pure none
  match st with
  | none => return .error "missing"
  | some st =>
    if st.kind != .file then return .error "not a regular file"
    if st.size > maxManifestBytes then return .error "too large"
    try return .ok (← readBytes p) catch e => return .error s!"cannot be read: {e}"

/-- The check of the app at `app`, a real path (`check`). The result is the report, or an exception
from a read that failed (`check` changes it into the error of the report). -/
def checkReal (app : System.FilePath) (onProgress : OnProgress) (cancelled : IO Bool) :
    IO Report := do
  let base : Report := { app := app.toString }
  let plist ← readManifest app "Contents/Info.plist"
  let identity := match plist with
    | .ok b => (String.fromUTF8? (b.extract 0 1048576)).bind plistIdentity |>.getD ""
    | .error _ => ""
  let base := { base with identity }
  let damaged (name m : String) : Report :=
    { base with error? := some s!"{name} is damaged: {m}" }
  let inB ← match ← readManifest app inputsName with
    | .ok b => pure b
    | .error m => return damaged "BUILD-INPUTS.json" m
  let outB ← match ← readManifest app outputsName with
    | .ok b => pure b
    | .error m => return damaged "BUILD-OUTPUTS.json" m
  let inputs ← match parseInputs inB with
    | .ok i => pure i
    | .error m => return damaged "BUILD-INPUTS.json" m
  let outputs ← match parseOutputs outB with
    | .ok o => pure o
    | .error m => return damaged "BUILD-OUTPUTS.json" m
  -- the walk: every file the manifest lists or the app holds (never through a link)
  let skip (r : String) := r == outputsName || skipped.contains r
  let w ← try walk app skip catch e => return { base with error? := some (oneLine (toString e)) }
  let onDisk : Std.TreeMap String Unit := w.files.foldl (fun m p => m.insert p ()) {}
  let toHash := w.files.filter outputs.files.contains
  let manualDir := app / manualName
  let mw ← if ← isRealDir manualDir then some <$> walk manualDir (fun _ => false) else pure none
  -- the folder the app lies in: `app` is a real path, so its parent is that folder
  let beside := app.parent.getD app
  let extraPaths := outputs.extra.map fun (n, _) => beside / n
  let total := toHash.size + (mw.map (·.files.size)).getD 0 + extraPaths.size
  let bytesTotal := toHash.foldl (fun n p => n + ((outputs.files.get? p).map (·.bytes)).getD 0)
    ((mw.map (·.bytes)).getD 0 + outputs.extra.foldl (fun n (_, e) => n + e.bytes) 0)
  let mut prog : Progress := { total, bytesTotal }
  onProgress prog
  -- hash the listed files
  let mut now : Std.TreeMap String (Except String Entry) := {}
  for p in toHash do
    if ← cancelled then return { base with cancelled := true }
    let e ← try .ok <$> entryOf (app / p) catch e => pure (.error s!"cannot be read: {e}")
    now := now.insert p e
    let b := match e with | .ok e => e.bytes | .error _ => 0
    prog := { prog with done := prog.done + 1, bytesDone := prog.bytesDone + b }
    onProgress prog
  let mut gs : Array Group := #[
    { name := "Source", verdict := .matches, detail := "src/MANIFEST not read" },
    { name := "Build record", verdict := .matches, detail := "" },
    { name := "Programs", verdict := .matches, detail := "" },
    { name := "Other files", verdict := .matches, detail := "" }]
  let mut counts := #[0, 0, 0, 0]
  -- every path of the manifest and of the app, in path order
  let all := (outputs.files.foldl (fun m p _ => m.insert p ()) onDisk).keys
  for p in all do
    let recd := outputs.files.get? p
    let cur := now.get? p
    let macho := (recd.map (·.macho)).getD false ||
      (match cur with | some (.ok e) => e.macho | _ => false)
    let g := groupOf p macho
    counts := counts.modify g (· + 1)
    let problem? : Option String := match recd, onDisk.contains p, cur with
      | none, _, _ => some s!"{p}: not in BUILD-OUTPUTS.json"
      | some _, false, _ =>
        if w.odd.any (·.1 == p) then none else some s!"{p}: missing from the app"
      | some r, true, some (.ok e) => if r == e then none else some s!"{p}: changed"
      | some _, true, some (.error m) => some s!"{p}: {m}"
      | some _, true, none => some s!"{p}: not checked"
    if let some m := problem? then gs := gs.modify g (·.add m)
  for (p, why) in w.odd do
    gs := gs.modify (groupOf p false) (·.add s!"{p}: {why}")
  -- the source: the MANIFEST's hash, the identity's `source`, each listed file
  let srcMan := s!"{srcName}/MANIFEST"
  let h12 (h : String) := (h.take 12).toString
  match ← readManifest app srcMan with
  | .error m => gs := gs.modify 0 (·.add s!"{srcMan}: {m}")
  | .ok mb =>
    match parseManifest mb with
    | .error m => gs := gs.modify 0 (·.add s!"{srcMan}: damaged: {m}")
    | .ok (body, es) =>
      let h := Ideil.Rt.sha256Bytes body
      if h != inputs.sourceSha then
        gs := gs.modify 0 (·.add s!"{srcMan}: its hash is not the one BUILD-INPUTS.json records")
      if !identity.isEmpty && (identity.splitOn s!"source {h12 h},").length ≤ 1 then
        gs := gs.modify 0 (·.add s!"Info.plist: the identity does not name source {h12 h}")
      let listed := gs[0]!.problems
      for (sha, n, rel) in es do
        let p := s!"{srcName}/{rel}"
        let ok := match now.get? p with
          | some (.ok e) => e.sha256 == sha && e.bytes == n
          | _ => false
        -- a file the outputs check already named is not named twice
        if !ok && !listed.any (·.startsWith s!"{p}: ") then
          gs := gs.modify 0 (·.add s!"{p}: differs from src/MANIFEST")
      gs := gs.modify 0 fun g => { g with detail := s!"{files es.size}, source {h12 h}" }
  -- the build record: the inputs' hash in the outputs and in the identity
  let ih := Ideil.Rt.sha256Bytes inB
  if ih != outputs.inputsSha then
    gs := gs.modify 1
      (·.add "BUILD-OUTPUTS.json: inputs_sha256 is not the hash of BUILD-INPUTS.json")
  if identity.isEmpty then
    gs := gs.modify 1 (·.add "Info.plist: names no build identity")
  else if (identity.splitOn s!"inputs {h12 ih},").length ≤ 1 then
    gs := gs.modify 1 (·.add s!"Info.plist: the identity does not name inputs {h12 ih}")
  if let some selected := inputs.components? then
    let present := #[("generator", onDisk.contains "Contents/Frameworks/libideil_vbp.dylib"),
      ("books", onDisk.contains "Contents/Resources/books/reference/index.html"),
      ("manual", mw.isSome)]
    for (name, found) in present do
      if selected.contains name != found then
        gs := gs.modify 1 (·.add s!"BUILD-INPUTS.json: components.{name} differs from the app")
    if let some pages := mw then
      unless pages.files.contains "index.html" do
        gs := gs.modify 1 (·.add "BUILD-INPUTS.json: manual without an index")
  let dirty := if inputs.dirty then ", with uncommitted changes" else ""
  let note := if inputs.components?.isNone then ", components not recorded" else ""
  gs := gs.modify 1 fun g =>
    { g with
      detail := s!"inputs {h12 ih}, the {inputs.flavour} build of \
        {h12 inputs.commit}{dirty}{note}" }
  gs := gs.modify 2 fun g => { g with detail := files counts[2]! }
  gs := gs.modify 3 fun g => { g with detail := files counts[3]! }
  -- the manual
  let mut manual : Group := { name := "Manual", verdict := .matches, detail := "" }
  match outputs.manual?, mw with
  | none, none => manual := { manual with verdict := .absent, detail := "not in this app" }
  | none, some _ => manual := manual.add s!"{manualName}: not in BUILD-OUTPUTS.json"
  | some _, none => manual := manual.add s!"{manualName}: missing from the app"
  | some (n, h), some mw =>
    let mut hs := #[]
    for p in mw.files do
      if ← cancelled then return { base with cancelled := true }
      let size := ((← try some <$> lstat (manualDir / p) catch _ => pure none).map (·.size)).getD 0
      hs := hs.push (p, ← try Ideil.Rt.sha256File (manualDir / p).toString catch _ => pure "")
      prog := { prog with done := prog.done + 1, bytesDone := prog.bytesDone + size }
      onProgress prog
    for (p, why) in mw.odd do manual := manual.add s!"{manualName}/{p}: {why}"
    if hs.size != n || treeHash hs != h then
      manual := manual.add s!"{manualName}: differs ({files hs.size} now, {files n} recorded; \
        the manual is recorded as one tree hash, so no file is named)"
    manual := { manual with detail := files hs.size }
  -- the terminal editor beside the app
  let mut term : Group := { name := "Terminal editor", verdict := .matches, detail := "" }
  -- what was said of the editor's own signature (`codesign` may be missing)
  let mut sigWord := "its signature valid"
  if outputs.extra.isEmpty then
    term := { term with verdict := .absent, detail := "none recorded" }
  for ((n, r), p) in outputs.extra.zip extraPaths do
    let st ← try some <$> lstat p catch _ => pure none
    match (st.map (·.kind) : Option Kind) with
    | none => term := { term with verdict := .absent, detail := s!"{n} is not beside the app" }
    | some .file =>
      let e : Except String Entry ←
        try .ok <$> entryOf p catch e => pure (.error s!"cannot be read: {e}")
      prog := { prog with done := prog.done + 1, bytesDone := prog.bytesDone + r.bytes }
      onProgress prog
      match e with
      | .ok e =>
        if e != r then term := term.add s!"{n} (beside the app): changed"
        -- outside the app's seal: the slot, the end of the file and its own signature too
        if e.macho then
          let b ← readBytes p programMax
          for m in editorProblems b identity do term := term.add s!"{n} (beside the app): {m}"
          match ← verifySignature p cancelled (deep := false) with
          | none =>
            if ← cancelled then return { base with cancelled := true }
            sigWord := "its signature not checked (no codesign)"
          | some none => pure ()
          | some (some m) => term := term.add s!"{n} (beside the app): its signature: {m}"
      | .error m => term := term.add s!"{n} (beside the app): {m}"
      if term.verdict == .matches then
        term := { term with detail := s!"{n} beside the app, {sigWord}" }
    | some _ => term := term.add s!"{n} (beside the app): not a regular file (not read)"
  -- the signature
  onProgress { prog with phase := "the signature" }
  let mut sig : Group := { name := "Signature", verdict := .matches, detail := "valid" }
  match ← verifySignature app cancelled with
  | none =>
    if ← cancelled then return { base with cancelled := true }
    sig := { sig with verdict := .notChecked, detail := "codesign is not on this system" }
  | some none => pure ()
  | some (some m) => sig := { sig.add s!"the signature: {m}" with detail := "not valid" }
  return { base with groups := gs ++ #[manual, term, sig] }

/-- Checks `app` against its manifests (see the module docstring). It calls `onProgress` when it
calculates the hashes of files, and it stops early when `cancelled` says so.

The check takes the app by its real path (`realpath(3)`, `Ideil.Project.ConfigDir.realPath?`). It
finds the real path one time, before it reads anything. Thus `X.app/`, `X.app/.`, `X.app//`, `.`
inside the app and a symbolic link to the app all check that app. The report names its real
path, and the check looks for the terminal editor in the folder of that app. Nothing is thrown.
A failure during a read is the `error?` of the report, with its reason. Examples are a folder
that cannot be listed, or a `codesign` that cannot start. -/
def check (app : System.FilePath) (onProgress : OnProgress := fun _ => pure ())
    (cancelled : IO Bool := pure false) : IO Report := do
  let base : Report := { app := app.toString }
  let some r ← Ideil.Project.ConfigDir.realPath? app.toString
    | return { base with error? := some "there is no app at this path" }
  let real : System.FilePath := r
  let base := { base with app := r }
  unless ← isRealDir real do return { base with error? := some "there is no app at this path" }
  try checkReal real onProgress cancelled
  catch e => return { base with error? := some (oneLine (toString e)) }

/-- Verify This Build as the job of the shell runs it. It finds the app with `app?` (`locate` for
the program that runs), then checks it (`check`). Nothing is thrown. An exception of `app?`
itself is the `error?` of the report, so the dialog always gets an answer. -/
def job (app? : IO (Option System.FilePath)) (onProgress : OnProgress := fun _ => pure ())
    (cancelled : IO Bool := pure false) : IO Report := do
  try
    match ← app? with
    | some a => check a onProgress cancelled
    | none => return { error? := some noApp }
  catch e => return { error? := some (oneLine (toString e)) }

end Ideil.Project.BuildVerify
