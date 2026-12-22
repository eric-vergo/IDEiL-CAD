/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Ignore
import Ideil.Project.Library
import Ideil.Project.Workspace
import Ideil.Project.Recovery
import Ideil.Project.Build
import Ideil.Project.DefaultTarget
import Ideil.UI.Git
import Ideil.UI.Image
import Ideil.UI.ImageManifest
import Ideil.UI.Config
import Ideil.UI.SessionText
import Ideil.UI.BackupText
import Ideil.UI.ThemeSpec
import Ideil.UI.ThemeRecipe
import Ideil.Project.ThemeFile
import Ideil.Edit.Diff
import LeanTests.Fuzz.Harness
import Ideil.Lang.Toml

/-!
# Fuzz targets: an opened project's files and its tools' output

An opened repository's own files (`.gitignore`, `lean-toolchain`, the lakefile, images) and the
output of `git` and `lake` on it are written by whoever wrote the repository; IDEiL's own
settings files are read back after any edit by hand.

* `ignore-glob`: the linear `.gitignore` glob agrees with the backtracking definition it
  replaced, on short patterns and names; the rules parser and matcher are total.
* `git-status`: porcelain records written as `git status --porcelain=v1 -z -b` writes them (any
  bytes in the path but NUL) come back as the same paths, renames once, the branch named.
* `git-hunks`: `@@` headers among other lines come back as the same hunks.
* `toolchain`: a `lean-toolchain` text gives a directory that is one path component, or none.
* `recovery-name`: a recovery copy's name is one safe path component for any path.
* `recovery-copy`: a recovery copy read back (`Backup.decode`) is refused or valid, and a copy it
  reads writes and reads back the same, while one with a number over `Backup.maxDigits` digits is
  refused. Its generator (`copyGen`) draws copies with random fields, encoded, mutated or not, so
  most inputs reach the round trip (`Target.reaches`).
* `build-output`: `lake` diagnostic lines come back as the same file, place and message.
* `settings-config`, `settings-session`, `settings-theme`, `settings-recipe`: the settings, session
  and theme files and the theme file's `#@` recipe lines read, written and read again give the
  same value; hostile `#@` lines (oversized, control and direction-changing characters, truncated,
  wrong keys) are reported by number and never read; a digest line IDEiL writes reads back, and
  no other digest line (not two words of 16 hex digits, hostile) is taken.
  `settings-session`'s generator (`sessionGen`) draws structured session files, mutated or not, so
  most inputs reach the round trip (`Target.reaches`).
* `settings-theme-file`: a whole theme file with a recipe (`ThemeFile.ofText`, `toText`) read,
  written and read again gives the same slot lines and recipe, with nothing reported; a recipe
  line added by hand after the write makes no override, and when it changes the recipe the theme
  is the one the recipe derives.
* `library-record`: the Library's record of a download (`Library.parseRecord`, `recordText`): any
  text reads as values within their rules (a commit of 40 hex digits or none, no control,
  bidirectional or invisible character in any value), and what it reads writes five lines and
  reads back the same; a download with hostile values (line breaks, a second `commit = …` line in
  its toolchain) still writes exactly five lines.
* `trust-records`: a trust file's or a remembered **Stay restricted** file's text (`TrustStore`,
  written by whoever can write the settings folder) reads as absolute records without a trailing
  `/`; a remembered record matches exactly its own path, never one below it; a recordable path
  added reads back and is removed again, the other records kept.
* `image-probe`: the image header probe is total and never gives a zero size.
* `image-manifest`: the reader of the manifest beside a generated image is total; a manifest it
  accepts lists every path once, each a safe relative path with hashes of 64 hexadecimal digits,
  and "matches its manifest" is said only of an entry that lists that path with that hash.
* `lakefile-noise`: a `lakefile.lean` with comments, documentation comments and definitions with
  string and character literals put in at random (brackets, `--`, quotes and whole declarations in
  their text, and a random text as a quoted string, as a line comment and as a block comment)
  gives the default targets of the file without them (`DefaultTarget.parseLean`).
* `diff`: every line of both sides is in the side-by-side rows once, in order; equal rows hold
  equal lines; without the cap the equal rows are a longest common subsequence.
-/

namespace LeanTests.Fuzz.Project

open Ideil.Project Ideil.UI
open LeanTests.Fuzz

/-- A short pattern and name over `ab*?` (the reference backtracks, so both stay short). -/
private def ignoreGlob : Target := .pure "ignore-glob"
  "Ignore.globName = the backtracking globNameRef on patterns ≤ 8 and names ≤ 10; parse total"
  (Gen.withParams 1 (Gen.bytesOver "ab*?/!#\n ".toUTF8.data 24)) fun b =>
    Reader.run b do
    let cut ← Reader.byte
    let s := text (← Reader.rest)
    let cs := s.toList
    let k := cut % (cs.length + 1)
    let p := (cs.take (min k 8)).filter (· != '\n')
    let n := ((cs.drop k).take 10).filter (· ∉ ['*', '?', '\n'])
    let rules := Ignore.parse s
    let _ := Ignore.ignored rules (String.ofList n) (cut % 2 == 0)
    let fast := Ignore.globName p n
    let ref := Ignore.globNameRef (p.length + n.length + 1) p n
    return expect (fast == ref) fun _ =>
      s!"pattern {(String.ofList p).quote} name {(String.ofList n).quote}: {fast} vs {ref}"

/-- The bytes a path in `git status -z` may hold: anything but NUL; spaces, quotes, newlines,
arrows, non-ASCII. -/
private def pathToks : Array String :=
  chars "ab/. -\"'\n\t\\>#|" ++ #["é", "😀", " -> ", "## ", "?? ", "R  ", "\u202e"]

/-- Porcelain records round trip through `parseStatus`. -/
private def gitStatus : Target := .pure "git-status"
  "Git.parseStatus: -z porcelain records (any path bytes) come back as the same paths"
  (Gen.withParams 7 (Gen.tokens pathToks 40)) fun b => Reader.run b do
    let codes := #["M ", " M", "A ", "D ", " D", "R ", "RM", "C ", "??", "!!", "UU", "AA", "MM"]
    let nRec ← Reader.below 6
    let mut idx := #[]
    for _ in [0:6] do idx := idx.push (← Reader.below codes.size)
    -- the paths: the text cut at `|`, NUL dropped (a path cannot hold one)
    let body := String.ofList ((text (← Reader.rest)).toList.filter (· != '\x00'))
    let parts := (body.splitOn "|").toArray
    let mut recs : Array (String × Option String) := #[]
    let mut expected : Array String := #[]
    for i in [0:nRec] do
      let code := codes[idx[i]!]!
      let path := parts.getD i ""
      let path := if path.isEmpty || path == "/" then s!"p{i}" else path
      let old := if code.startsWith "R" || code.startsWith "C" then some s!"old{i}" else none
      recs := recs.push (code ++ " " ++ path, old)
      let cs := code.toList
      if (GitMark.ofXY cs[0]! cs[1]!).isSome then
        expected := expected.push (if path.endsWith "/" then (path.dropEnd 1).toString else path)
    let out := "## main...origin/main [ahead 1]\x00" ++ String.join (recs.toList.map fun (r, o) =>
      r ++ "\x00" ++ (o.map (· ++ "\x00")).getD "")
    let (branch, entries) := Git.parseStatus out
    return firstFail [
      fun _ => expect (branch == some "main") fun _ => s!"branch {branch}",
      fun _ => expect (entries.map (·.1) == expected) fun _ =>
        s!"paths {entries.map (·.1)} vs {expected} from {out.quote}"]

/-- Hunk headers among other diff lines round trip through `parseHunks`. -/
private def gitHunks : Target := .pure "git-hunks"
  "Git.parseHunks: @@ headers among other lines come back as the same hunks"
  (Gen.bytesOver allBytes 60) fun b => Reader.run b do
    let n ← Reader.below 6
    let mut lines : Array String := #["diff --git a/x b/x", "--- a/x", "+++ b/x"]
    let mut hs : Array Hunk := #[]
    for _ in [0:n] do
      let oa ← Reader.byte
      let oc ← Reader.below 4
      let ns ← Reader.byte
      let nc ← Reader.below 4
      let style ← Reader.below 4
      let o := if oc == 1 && style % 2 == 0 then s!"-{oa}" else s!"-{oa},{oc}"
      let nn := if nc == 1 && style / 2 == 0 then s!"+{ns}" else s!"+{ns},{nc}"
      lines := lines.push s!"@@ {o} {nn} @@ def f :=" |>.push "+x @@ -9,9 +9,9 @@" |>.push "-y"
      hs := hs.push { newStart := ns, newCount := nc, oldCount := oc }
    let got := Git.parseHunks ("\n".intercalate lines.toList)
    return expect (got == hs) fun _ => s!"{repr got} vs {repr hs}"

/-- A toolchain text never names a directory outside `toolchains/`; the package name of a short
`lakefile.toml` is the string `name` of the table that the TOML reader reads, and none without one;
a `lakefile.lean`'s name has no line break. -/
private def toolchain : Target := .pure "toolchain"
  "toolchainDir?: one path component or none; parsePackageName: the TOML reader's name"
  (Gen.tokens (chars "./:-+_ \nav4" ++ #["..", "leanprover/lean4:", "v4.35.0", "\x00", "~",
    "/..", "../", ":..", "--", "name = ", "\"p\"", "'q'", "package "]) 20) fun b =>
    let t := text b
    let fromToml := (Ideil.Lang.Toml.read? t).bind fun root =>
      (Ideil.Lang.Toml.find? root "name").bind (·.str?)
    let tomlName := parsePackageName "lakefile.toml" t
    let leanName := parsePackageName "lakefile.lean" t
    if tomlName != fromToml then
      some s!"lakefile.toml name {repr tomlName}, the reader's {repr fromToml}"
    else if leanName.any (·.contains '\n') then some s!"lakefile.lean name {repr leanName}"
    else
    match toolchainDir? t with
    | some d => expect (isOneComponent d && !d.startsWith "." && !d.contains '\\')
      fun _ => s!"directory {d.quote}"
    | none => none

/-- The trust records' text: absolute, no trailing `/`; `remembers` exact; `add` and `remove`. -/
private def trustRecords : Target := .pure "trust-records"
  "TrustStore.parse: absolute records without a trailing /; remembers exact; add/remove round trip"
  (Gen.tokens (chars "/ab. \n\t#" ++ #["/a", "/a/b", "//", "\r", "\x00", "\x85", "é", "\u202e",
    "../", "/a/b/"]) 40) fun b =>
    let t := text b
    let es := TrustStore.parse t
    let shape := es.all fun e => (e.isEmpty || e.startsWith "/") && !e.endsWith "/" &&
      !e.contains '\n'
    let exact := es.all fun e =>
      TrustStore.remembers es e && (TrustStore.remembers es (e ++ "/x") == es.contains (e ++ "/x"))
    let p := "/a/b"
    let added := TrustStore.parse (TrustStore.add t p)
    let removed := TrustStore.parse (TrustStore.remove (TrustStore.add t p) p)
    expect (shape && exact && added.contains p &&
        !removed.contains p && removed == es.filter (· != p)) fun _ =>
      s!"text {t.quote}: {es}"

/-- A recovery copy's name is one safe component: hex, `-`, then `nameChar`s only. -/
private def recoveryName : Target := .pure "recovery-name"
  "Recovery.fileName: 16 hex digits, `-`, at most 64 safe characters; one path component"
  (Gen.tokens (chars "/a.-_ \\~" ++ #["..", "é", "😀", "\x00", "\n", "/tmp/", "\u202e"]) 40)
    fun b =>
    let n := Recovery.fileName (text b)
    let cs := n.toList
    expect (cs.length ≤ 16 + 1 + Recovery.maxNameChars && cs.length ≥ 17 &&
        (cs.take 16).all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) && cs[16]! == '-' &&
        (cs.drop 17).all Recovery.nameChar && isOneComponent n) fun _ =>
      s!"name {n.quote}"

/-- The pieces of a recovery copy: its first line, header lines good and bad, the blank line,
text. -/
private def copyToks : Array String :=
  #[Backup.magic ++ "\n", "kind = file\n", "kind = untitled\n", "kind = scratch\n",
    "kind = dir\n", "path = /a/b.lean\n", "path = untitled-1.lean\n", "path = a/../b\n",
    "path = /a/./b\n", "root = /a\n", "root = \n", "place = /b/c.lean\n", "place = x\n",
    "time = 5\n", "time = -5\n", "mtime = none\n",
    "mtime = 1 2\n", "tab = 0 1\n", "tab = 2 0\n", "cursor = 1 1\n", "bytes = 0\n",
    "bytes = 1\n", "bytes = 2\n", "bytes = 3\n", "bytes = 99999999999999999999999\n",
    "colour = blue\n", "\n", "x", "é", "=", " ", "\x00", "\r", "\u202e"]

/-- A header number of up to 21 digits: now and then one more than a header reads
(`Backup.maxDigits`), so a copy whose numbers do not `fits` is drawn too. -/
private def copyNum : Gen Nat := do
  let long ← Gen.below 60
  let digits ← if long == 0 then pure (Backup.maxDigits + 1) else Gen.below (Backup.maxDigits + 1)
  let mut n := 0
  for _ in [0:digits] do
    n := n * 10 + (← Gen.below 10)
  return n

/-- `good` mostly, one time in 25 `bad`: the fields a copy may hold and, rarely, ones it refuses. -/
private def mostly (good bad : Array String) : Gen String := do
  if (← Gen.below 25) == 0 then Gen.pick bad else Gen.pick good

/-- An absolute path of up to four components: plain, with blanks, non-ASCII and `=`, and now and
then one a normalised path refuses (`..`, `.`, an empty one, a blank at the start). -/
private def copyPath : Gen String := do
  let mut p := ""
  for _ in [0:(← Gen.below 4) + 1] do
    p := p ++ "/" ++ (← mostly #["a", "B.lean", "x y", "é", "😀", "a=b", "untitled-1.lean", "\u202e"]
      #["..", ".", "", " t", "a\x01"])
  return p

/-- A copy's text: lines with both line ends, non-ASCII, NUL, direction marks, or nothing. -/
private def copyText : Gen String := do
  let toks := #["def a := 1", "\n", "\r\n", "\r", "é", "😀", "⟨⟩", "\x00", " ", "\t", "-- ",
    "\u202e", "\n\n", "IDEiL recovery copy 1\n"]
  let mut t := ""
  for _ in [0:← Gen.len 12] do t := t ++ (← Gen.pick toks)
  return t

/-- A copy with random fields: a kind and a path that mostly fit it, a root, numbers of up to 21
digits, the group mostly 0 or 1, a text. Most such copies are valid; the others are refused. -/
private def copyValue : Gen Backup := do
  let kind := #[BackupKind.file, .untitled, .scratch][← Gen.below 3]!
  let path ← match kind with
    | .file => copyPath
    | .untitled =>
      mostly #["untitled-1.lean", "notes", "x y.lean", "é.lean"] #["a/b", " t", "", ".."]
    | .scratch => do
      let odd ← Gen.below 8
      pure (if odd == 0 then "x" else "")
  let root ← do if (← Gen.below 3) == 0 then pure "" else copyPath
  let mtime ← do
    if (← Gen.below 3) == 0 then pure none else pure (some (← copyNum, ← copyNum))
  let place ← do
    if (← Gen.below 3) == 0 then pure none else pure (some (← mostly #[← copyPath, "/"] #["x", ""]))
  let group ← do if (← Gen.below 25) == 0 then pure 2 else Gen.below 2
  return { kind, path, root, time := ← copyNum, mtime, place, group,
           index := ← copyNum, line := ← copyNum, col := ← copyNum, text := ← copyText }

/-- A recovery copy's bytes: five times in eight a copy with random fields encoded (`copyValue`),
twice in eight such a copy with byte mutations (`Gen.mutate`), else the token stream; so the round
trip is checked on many accepted copies and the refusals stay covered. -/
def copyGen : Gen ByteArray := do
  match ← Gen.below 8 with
  | 0 | 1 | 2 | 3 | 4 => return (← copyValue).encode.toUTF8
  | 5 | 6 => Gen.mutate (← copyValue).encode.toUTF8
  | _ => Gen.tokens copyToks 30

/-- The recovery copy oracle with the writer `enc`: a copy `decode` accepts is valid, its numbers
`fits`, and `enc` writes it so that it reads back the same; the same copy with a number one digit
too long is refused (`Backup.encode`'s contract). -/
def copyOracle (enc : Backup → String) (b : ByteArray) : Option String :=
  match Backup.decode b with
  | .ok c =>
    let big := 10 ^ Backup.maxDigits
    let long := match c.time % 4 with
      | 0 => { c with time := c.time + big } | 1 => { c with line := c.line + big }
      | 2 => { c with index := c.index + big } | _ => { c with col := c.col + big }
    firstFail [
      fun _ => expect (c.valid && c.fits) fun _ => s!"copy not valid or not fitting {repr c}",
      fun _ => expect ((Backup.decode (enc c).toUTF8).toOption == some c) fun _ =>
        s!"copy {repr c} reads back as {repr (Backup.decode (enc c).toUTF8).toOption}",
      fun _ => expect ((Backup.decode long.encode.toUTF8).toOption.isNone) fun _ =>
        s!"a number of {Backup.maxDigits + 1} digits was read back: {repr long}"]
  | .error _ => none

/-- A recovery copy read back: refused, or a valid copy that writes and reads back the same. -/
private def recoveryCopy : Target := { (Target.pure "recovery-copy"
  ("Backup.decode: total; a copy it reads is valid and fits, decode (encode b) = ok b, and a " ++
    "number over maxDigits digits is refused")
  copyGen (copyOracle Backup.encode)) with
  reaches := fun b => (Backup.decode b).toOption.isSome, minReachPct := 35 }

/-- Diagnostic lines of `lake build` round trip through `parseOutput`. -/
private def buildOutput : Target := .pure "build-output"
  "parseOutput: a diagnostic line gives back its file, line, column, severity, message"
  (Gen.withParams 6 (Gen.tokens (chars "abC:/\\._-" ++ #["é", ".lean", "error", ": ", "warning",
    "\t"]) 16)) fun b => Reader.run b do
    let line ← Reader.byte
    let col ← Reader.byte
    let isError := (← Reader.below 2) == 0
    let prefixed := (← Reader.below 2) == 0
    let msgN ← Reader.below 4
    let _ ← Reader.byte
    let stem := (text (← Reader.rest)).toList.filter (!·.isWhitespace)
    let file := String.ofList stem ++ ".lean"
    if (file.splitOn ".lean:").length > 1 || (file.splitOn ".lean").length > 2 then return none
    let msg := #["unknown identifier 'x'", "a: b", "", "type mismatch\tat .lean:1:2:"][msgN]!
    let sev := if isError then "error" else "warning"
    let l := if prefixed then s!"{sev}: {file}:{line}:{col}: {msg}"
      else s!"{file}:{line}:{col}: {sev}: {msg}"
    let got := parseOutput #["✔ [3/9] Built X", l, "info: x"]
    return expect (got.size == 1 && got[0]!.file == file && got[0]!.line == line &&
        got[0]!.col == col && got[0]!.isError == isError &&
        got[0]!.message == msg.trimAscii.toString && got[0]!.outLine == 1) fun _ =>
      s!"{l.quote} gave {repr got}"

/-- The settings files' words: their keys, values, comments, separators. -/
private def settingsToks : Array String :=
  chars "= \n#\t.:,/0123456789-" ++ #["version", "sidebar", "sidebarWidthPt", "infoview",
    "infoWidthPt", "panelHeightPt", "splitWidthPt", "chrome", "mathPreview", "webFrame", "window",
    "active", "root", "tab", "panelTab", "panelVisible", "name", "radius", "editor.background",
    "keyword", "#ff00ff", "bold", "italic", "true", "false", "on", "off", "\r\n", "\uFEFF", "é",
    "\t", "999999999999999999999", "-1",
    -- a session's ratio and the old form's cell keys
    "splitRatio", "sidebarWidth", "infoWidth", "panelRows", "splitWidth", "auto"]

/-- Read, write, read: the same settings. -/
private def settingsConfig : Target := .pure "settings-config"
  "UIConfig: ofText (toText (ofText t)) = ofText t"
  (Gen.tokens settingsToks 60) fun b =>
    let c := UIConfig.ofText (text b)
    expect (UIConfig.ofText c.toText == c) fun _ => s!"config {c.toText.quote}"

/-- Lines, keys and values of the Library's record, good and hostile. -/
private def recordToks : Array String :=
  #["commit = ", "ref = ", "toolchain = ", "bytes = ", "id = ", "\n", "\r", " = ", "=",
    String.ofList (List.replicate 40 'a'), String.ofList (List.replicate 40 'B'), "1234",
    "v4.35.0", "leanprover/lean4:v4.35.0", "--upload-pack=x", "a..b", "\u202e", "\u200b", "\x1b",
    "\x00", "\t", " ", "#", "é", "99999999999999999999999", "\u0085"]

/-- The Library's record: within its rules, five lines, a round trip. -/
private def libraryRecord : Target := .pure "library-record"
  "Library.parseRecord: values within their rules; recordText five lines; a round trip"
  (Gen.tokens recordToks 40) fun b =>
    let t := text b
    let i := Ideil.Project.Library.parseRecord "book" "/l/book" t
    let ok (v : String) := v.isEmpty || Ideil.Project.Library.recordValueOk v
    let inRules := (i.commit.isEmpty || Ideil.Project.Library.commitOk i.commit) &&
      ok i.commit && ok i.ref && ok i.toolchain && Catalogue.refOk i.ref
    let r := Ideil.Project.Library.recordText i
    let back := Ideil.Project.Library.parseRecord "book" "/l/book" r
    -- the same text as values of a download: still five lines
    let h := Ideil.Project.Library.recordText { i with toolchain := t, ref := t, commit := t }
    expect (inRules && back == i && (r.splitOn "\n").length == 6 &&
        (h.splitOn "\n").length == 6) fun _ =>
      s!"text {t.quote}: read {repr i}, written {r.quote}, hostile {h.quote}"

/-- Session values, good and odd: numbers, words, paths with blanks, `=`, `#`, tabs. -/
private def sessionVals : Array String :=
  #["0", "1", "7", "223", "999999999999999999999", "-1", "on", "off", "true", "auto", "x", "",
    "terminal", "640 512", "0 5", "1440 900", "50 50", " spaced ", "a=b", "#not a comment", "é"]

/-- The keys a session file holds, and a few it does not. -/
private def sessionKeys : Array String :=
  #["active", "sidebar", "infoview", "sidebarWidthPt", "infoWidthPt", "panelHeightPt",
    "splitWidthPt", "panelVisible", "panelTab", "splitRatio", "window", "sidebarWidth", "infoWidth",
    "panelRows", "splitWidth", "colour", "root", "version"]

/-- A tab line's path: absolute or not, with blanks, `=`, non-ASCII. -/
private def sessionPath : Gen String := do
  let comps := #["a", "B.lean", "x y", "é", "a=b", "untitled-1.lean", " t", "#c"]
  let mut p := if (← Gen.below 4) == 0 then "" else "/"
  for _ in [0:(← Gen.below 3) + 1] do p := p ++ (← Gen.pick comps) ++ "/"
  return p ++ (← Gen.pick comps)

/-- A tab line's number below `k`, or now and then a word that is not one. -/
private def sessionNum (k : Nat) : Gen String := do
  let odd ← Gen.below 6
  let n ← Gen.below k
  return if odd == 0 then "x" else toString n

/-- A session file: `version = 1` and a root (mostly), then random keys with good and odd values,
tab lines, comments and blank lines, with `\n` or `\r\n` line ends and sometimes a byte-order
mark. -/
private def sessionValue : Gen String := do
  let mut ls : Array String := #[]
  if (← Gen.below 10) != 0 then ls := ls.push "version = 1"
  if (← Gen.below 10) != 0 then ls := ls.push s!"root = {← sessionPath}"
  for _ in [0:← Gen.len 14] do
    match ← Gen.below 5 with
    | 0 | 1 => ls := ls.push s!"{← Gen.pick sessionKeys} = {← Gen.pick sessionVals}"
    | 2 =>
      let path ← sessionPath
      let line ← sessionNum 500
      let col ← sessionNum 80
      let scroll ← sessionNum 500
      let withGroup ← Gen.below 2
      let group ← sessionNum 3
      let group := if withGroup == 0 then "" else s!"\t{group}"
      ls := ls.push s!"tab = {path}\t{line}\t{col}\t{scroll}{group}"
    | 3 => ls := ls.push (← Gen.pick #["# a comment", "", "   ", "=", "tab =", "no equals"])
    | _ => ls := ls.push s!"{← Gen.pick sessionKeys}={← Gen.pick sessionVals}"
  let nl := if (← Gen.below 4) == 0 then "\r\n" else "\n"
  let bom := if (← Gen.below 8) == 0 then "\uFEFF" else ""
  return bom ++ nl.intercalate ls.toList

/-- A session file's bytes: half of the time a structured file (`sessionValue`), a quarter of the
time one with byte mutations (`Gen.mutate`), else the token stream. -/
def sessionGen : Gen ByteArray := do
  match ← Gen.below 4 with
  | 0 | 1 => return (← sessionValue).toUTF8
  | 2 => Gen.mutate (← sessionValue).toUTF8
  | _ => Gen.tokens settingsToks 60

/-- The session oracle with the writer `write`: a session `ofText` reads is written by `write`
and read back the same. -/
def sessionOracle (write : Session → String) (b : ByteArray) : Option String :=
  match Session.ofText (text b) with
  | some s => expect (Session.ofText (write s) == some s) fun _ =>
    s!"session {(write s).quote} reads back differently"
  | none => none

/-- Read, write, read: the same session. -/
private def settingsSession : Target := { (Target.pure "settings-session"
  "Session: ofText (toText s) = some s for every s that ofText reads"
  sessionGen (sessionOracle Session.toText)) with
  reaches := fun b => (Session.ofText (text b)).isSome, minReachPct := 35 }

/-- Read, write, read: the same theme. -/
private def settingsTheme : Target := .pure "settings-theme"
  "ThemeSpec: ofText (toText (ofText t)) = ofText t" (weight := 1)
  (Gen.tokens settingsToks 60) fun b =>
    let th := ThemeSpec.ofText (text b)
    expect (ThemeSpec.ofText th.toText == th) fun _ => s!"theme {th.toText.quote}"

/-- Keys of the theme file's `#@` recipe lines, with a few that are not. -/
private def recipeKeys : Array String :=
  #["native", "mode", "name.dark", "name.light", "radius", "seed.background.dark",
    "seed.background.light", "seed.accent", "seed.keyword", "seed.background", "contrast", "tint",
    "spread", "override.dark.editor.text", "override.light.token.keyword",
    "override.dark.editor.gutter", "override.dusk.editor.text", "pin", "link.editor.codeLens",
    "link.chrome.dim", "link.editor.gutter", "pair", "follow", "shade", ""]

/-- Values of recipe lines, good and bad. -/
private def recipeVals : Array String :=
  #["dark", "light", "normal", "high", "#3994BC", "#FFF", "#12345G", "std:3 bold", "idx:300",
    "#101010 bg:#202020", "fg:default", "default", "0", "100", "999999999999999999999", "-1",
    "editor.text", "chrome.dim", "editor.codeLens", "editor.gutter", "a=b", " spaced ", "é\t",
    "on", "off", "yes", ""]

/-- Lines a hostile or broken theme file may hold among its `#@` lines: oversized, control and
direction-changing characters, truncated keys and values, slot lines. -/
private def recipeOdd : Array String :=
  #["", "#@", "editor.text = #FFFFFF", "#@ recipe 2", "\r", "#@ = x", "\uFEFF#@ recipe 1",
    "#@ link.editor.codeLens", "#@ name.dark = " ++ String.ofList (List.replicate 600 'x'),
    "#@ name.light = a\x1b[31mb", "#@ name.dark = x\u202Ey", "#@ tint = 5\x00", "#@ seed.acc",
    "#@ override.dark.editor.te", "#@ pin = editor.gutt", "#@ name.dark = tab\there",
    "#@ name.dark = line\u2028sep", "token.keyword = #123456 bold", "name = Mine", "radius = 3",
    "#@ name.light = \u200Bzero", "#@ seed.accent = #3994B",
    "#@ digest = 0123456789abcdef 0123456789abcdef", "#@ digest = zz", "#@ digest",
    "#@ digest = 0123456789abcdef", "#@ digest = 0123456789ABCDEF 0123456789abcdef",
    "#@ digest = " ++ String.ofList (List.replicate 600 'a'),
    "#@ digest = 0123456789abcdef\u202E 0123456789abcdef"]

/-- A theme file's `#@` lines: the header, then lines of a known or unknown key and a value,
mixed with slot lines, blank lines, broken and hostile ones. -/
private def recipeGen : Gen ByteArray := do
  let n ← Gen.len 24
  let mut ls := #["#@ recipe 1"]
  for _ in [0:n] do
    if (← Gen.below 6) == 0 then
      ls := ls.push (← Gen.pick recipeOdd)
    else
      ls := ls.push s!"#@ {← Gen.pick recipeKeys} = {← Gen.pick recipeVals}"
  return ("\n".intercalate ls.toList).toUTF8

/-- Whether a trimmed line is one the file reader must reject before reading it. -/
private def hostileLine (l : String) : Bool :=
  l.length > ThemeFile.maxRecipeLine || l.any ThemeFile.hostileChar

/-- Read the recipe lines, write them, read them: the same recipe, with no line reported; a
hostile line is reported and never read. -/
private def settingsRecipe : Target := .pure "settings-recipe"
  ("ThemeRecipe / ThemeFile.recipeOf: toLines then read = (some r, #[]) for every r read; " ++
    "hostile #@ lines reported") (weight := 1)
  recipeGen fun b =>
    let ls := Ideil.Core.KeyValue.lines (text b)
    let fileLevel := ThemeFile.recipeOf ls
    let hostile := ls.zipIdx.filterMap fun (l, i) =>
      let t := l.trimAscii.toString
      if t.startsWith "#@" && hostileLine t then some (i + 1) else none
    firstFail [
      fun _ => match (ThemeRecipe.ofLines ls).1 with
        | some r =>
          expect (ThemeRecipe.ofLines r.toLines == (some r, #[])) fun _ =>
            s!"recipe {("\n".intercalate r.toLines.toList).quote}"
        | none => none,
      fun _ => match fileLevel with
        | (some r, bad) =>
          expect (ThemeFile.recipeOf r.toLines == (some r, #[]) &&
              hostile.all bad.contains && !r.toLines.any hostileLine) fun _ =>
            s!"file recipe {("\n".intercalate r.toLines.toList).quote}, bad {bad}, " ++
              s!"hostile {hostile}"
        | (none, bad) => expect bad.isEmpty fun _ => s!"no header but bad lines {bad}",
      -- the digest line: what IDEiL writes reads back; any other digest line is no digest
      fun _ => match fileLevel with
        | (some r, _) =>
          let dl := ThemeFile.digestLine ThemeSpec.ideilDark r
          expect (ThemeFile.digestLine? dl ==
              some (some (ThemeFile.slotDigest ThemeSpec.ideilDark, ThemeFile.recipeDigest r)) &&
              !hostileLine dl) fun _ => s!"digest line {dl.quote}"
        | (none, _) => none,
      fun _ =>
        let odd := ls.filterMap fun l =>
          let t := l.trimAscii.toString
          match ThemeFile.digestLine? t with
          | some (some (a, b)) =>
            if a.length == 16 && b.length == 16 && !t.any ThemeFile.hostileChar then none
            else some t
          | _ => none
        expect odd.isEmpty fun _ => s!"digest lines taken: {odd}"]

/-- A whole theme file with a recipe: read, write, read gives the same slot lines and recipe,
nothing reported, nothing edited outside. Reading a file with a recipe derives it (tens of
milliseconds for a random one), so the whole write-and-read cycle runs on one input in eight (by
the input's hash) and the others are only scanned (`ThemeFile.scan`, which must be total). -/
private def settingsThemeFile : Target := .pure "settings-theme-file"
  "ThemeFile: ofText (toText c.spec c.recipe) = c with nothing reported, for c = ofText t"
  (weight := 1) recipeGen fun b =>
    let t := text b
    if b.hash % 8 != 0 then
      let (sp, _, _, bad) := ThemeFile.scanAll t
      expect (sp.styles.size == ThemeSlot.all.size && bad.all (· > 0)) fun _ => "scan"
    else
    let c := ThemeFile.ofText t
    match c.recipe with
    | some r =>
      let t' := ThemeFile.toText c.spec (some r)
      let c' := ThemeFile.ofText t'
      -- a recipe line edited by hand after the write: the recipe wins, nothing is an override
      let t'' := t' ++ "#@ seed.keyword = #C060E0\n"
      let c'' := ThemeFile.ofText t''
      let followed := c''.recipe.map fun r => (r.derive r.mode).styles
      firstFail [
        fun _ => expect (c' == { spec := c.spec, recipe := some r }) fun _ =>
          s!"file {t'.quote} gave {c'.bad} bad, {c'.editedOutside.map (·.key)} edited",
        fun _ => expect (c''.editedOutside.isEmpty && !c''.bothEdited &&
            (c''.recipeEdited || c''.recipe == c'.recipe) &&
            (!c''.recipeEdited || followed == some c''.spec.styles)) fun _ =>
          s!"recipe edit: {c''.editedOutside.map (·.key)} edited, {c''.recipeEdited}"]
    | none => none

/-- Image headers: PNG, GIF, BMP and JPEG magic numbers with random fields. -/
private def imageProbe : Target := .pure "image-probe"
  "Image.probe?: total on any bytes; a size it gives is never zero"
  (Gen.withParams 1 (Gen.bytesOver #[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x49, 0x48, 0x44,
    0x52, 0xff, 0xd8, 0xc0, 0xc2, 0xda, 0xd9, 0x00, 0x01, 0x02, 0x08, 0x10, 0x47, 0x46, 0x38, 0x42,
    0x4d, 0x0c, 0x80, 0xfe] 80)) fun b => Reader.run b do
    let magic := #[#[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a], #[0x47, 0x49, 0x46, 0x38],
      #[0x42, 0x4d], #[0xff, 0xd8], #[]][← Reader.below 5]!
    let bytes := ByteArray.mk magic ++ (← Reader.rest)
    return match Image.probe? bytes with
      | some (w, h, _) => expect (w > 0 && h > 0) fun _ => s!"{w}×{h}"
      | none => none

/-- Manifests: PILean's shape built from entries, strings with escapes, numbers and brackets,
then mutated, against the reader's promises (see the module docstring). -/
private def imageManifest : Target := .pure "image-manifest"
  "ImageManifest.parse: total; an accepted manifest is well-formed; a match names its entry"
  (do
    let h := String.ofList (List.replicate 64 'a')
    let entry (p : String) := s!"\{\"path\":\"{p}\",\"format\":\"png\",\"bytes\":1,\
      \"sha256\":\"{h}\",\
      \"fingerprint\":\"{h}\",\"module\":\"M\",\"decl\":\"M.d\",\"file\":\"M.lean\",\"line\":1,\
      \"column\":0,\"version\":\"0\"}"
    let b ← Gen.tokens #["{\"format\":\"pilean-manifest-1\",\"files\":[", entry "a.png",
      entry "b/c.png", entry "../x.png", ",", "]}", "\"", "\\u00e9", "\\ud800", "\\\"", "[", "{",
      "}", "]", "1", "00", "1e5", " ", "\n", "\"path\":\"a.png\"", "true", "null", ":",
      "{\"format\":\"pilean-manifest-4\",\"files\":[", "\"kind\":\"motion\",", "\"keys\":1,",
      "\"cycle\":\"3/2\",", "\"narrow\":false,", "\"stills\":[0],", "a-key-0.png",
      "{\"format\":\"pilean-manifest-8\",\"files\":[",
      "{\"format\":\"pilean-manifest-9\",\"files\":[",
      "\"warnings\":[\"w\"],", "\"standing\":\"linked-floating\",", s!"\"checker\":\"{h}\",",
      "\"standing\":\"linked\",", "\"theorems\":[\"T\"],", "\"trusted\":[\"R (package r)\"],",
      "\"refused\":true,", "\"standing\":\"unchecked\","] 12
    if (← Gen.below 3) == 0 then Gen.mutate b else pure b) fun b =>
    let h := String.ofList (List.replicate 64 'a')
    let src : ImageSource := {
      module := "M", decl := "M.d", file := "M.lean", line := 1, column := 0, version := "0",
      fingerprint := some h }
    match ImageManifest.parse b with
    | .error _ => none
    | .ok es =>
      let paths := es.map (·.path)
      firstFail [
        fun _ => expect (paths.toList.eraseDups.length == paths.size) fun _ => s!"{paths}",
        fun _ => expect (es.all fun e => ImageManifest.safePath e.path &&
          ImageManifest.isHash e.sha256 && ImageManifest.isHash e.fingerprint) fun _ => s!"{paths}",
        fun _ => expect (ImageSource.manifestVerdict b "a.png" h src != .verified ||
          es.any fun e => e.path == "a.png" && e.sha256 == h) fun _ => "a match without its entry"]

/-- The length of a longest common subsequence of `a` and `b`. -/
private def lcs (a b : Array String) : Nat := Id.run do
  let mut prev := Array.replicate (b.size + 1) 0
  for x in a do
    let mut cur := Array.replicate (b.size + 1) 0
    for j in [0:b.size] do
      cur := cur.set! (j + 1) (if x == b[j]! then prev[j]! + 1 else max prev[j + 1]! cur[j]!)
    prev := cur
  return prev[b.size]!

/-- Both sides in the rows once and in order; equal rows equal; minimal without the cap. -/
private def diff : Target := .pure "diff"
  "Diff.diffWith: each side's lines once and in order, equal rows equal, LCS-minimal uncapped"
  (Gen.withParams 2 (Gen.bytesOver "abc\n".toUTF8.data 40)) fun b =>
    Reader.run b do
    let capped := (← Reader.below 4) == 0
    let cut ← Reader.byte
    let s := text (← Reader.rest)
    let k := cut * s.length / 256
    let a := ((s.take k).toString.splitOn "\n").toArray
    let c := ((s.drop k).toString.splitOn "\n").toArray
    let r := Ideil.Edit.Diff.diffWith a c (if capped then 2 else 4_000_000)
    let lefts := r.rows.filterMap (·.left)
    let rights := r.rows.filterMap (·.right)
    let bad := r.rows.find? fun row => match row.kind, row.left, row.right with
      | .equal, some i, some j => a[i]! != c[j]!
      | .equal, _, _ => true
      | .added, none, some _ => false
      | .removed, some _, none => false
      | .changed, some _, some _ => false
      | _, _, _ => true
    let equal := (r.rows.filter (·.kind == .equal)).size
    return firstFail [
      fun _ => expect (lefts == Array.range a.size && rights == Array.range c.size) fun _ =>
        s!"sides {lefts} / {rights} for {a.size} / {c.size} lines",
      fun _ => expect bad.isNone fun _ => s!"row {repr bad}",
      fun _ => expect (r.truncated || equal == lcs a c) fun _ =>
        s!"{equal} equal rows, longest common subsequence {lcs a c}"]

/-- The lines of a lakefile with four default targets, each with whether a declaration can stand
before it (a line of a `where` block, or the declaration after its attribute, takes comments
only). -/
private def lakefileLines : Array (String × Bool) := #[
  ("import Lake", false), ("open Lake DSL", true), ("package demo where", true),
  ("  moreLinkArgs := #[\"-lx\", \"--flag\"]", false), ("@[default_target]", true),
  ("lean_lib First", false), ("lean_lib Mid where", true), ("  roots := #[`Mid]", false),
  ("@[default_target]", true), ("lean_lib Second where", false),
  ("  roots := #[`Second, `Second.A]", false), ("  globs := #[.andSubmodules `Second.B]", false),
  ("@[default_target] lean_exe tool where", true), ("  root := `Tool.Main", false)]

/-- Comments with text that would be code outside a comment. -/
private def commentNoise : Array String := #[
  "-- [ ( { \" ⟨ := @[default_target] lean_lib Ghost",
  "/- [ /- nested ( -/ \" -- ] -/",
  "    /- roots := #[`Ghost]\n@[default_target]\nlean_lib Ghost -/",
  "  --",
  "/- ' -/"]

/-- Declarations whose literals hold text that would be code outside them; `K` is replaced by a
number, so that each name is new. -/
private def declNoise : Array String := #[
  "/-- A `[` and a \" in a documentation comment. -/\ndef nK : String := \"[ -- ( \\\" {\"",
  "def sK (x : Nat) : String := s!\"[{x}] -- {\"]\".length} \\{ (\"",
  "def iK (x : Nat) : String := s!\"a{s!\"[{x + \"(\".length}\"}--\"",
  "def rK : String := r#\"[ \" -- \"#",
  "def cK : List Char := ['[', '\"', '\\'', '-', '\\\\']",
  "def tK : String := \"\n@[default_target]\nlean_lib Ghost\n\"",
  "def eK (x : Nat) : Except String Nat := throw s!\"no [ {x}\"",
  "def «b [ K» := 1",
  "/-! ## A heading with `@[default_target]` -/"]

/-- The tokens of the random text: brackets, quotes, comment marks, declarations. -/
private def lakefileToks : Array String :=
  chars "[](){}⟨⟩\"'\\-/!#`:= \n" ++ #["--", "/-", "-/", "/--", "s!\"", "r#\"", "\"#",
    "@[default_target]", "lean_lib Ghost", "where", "roots := #[`Ghost]", "«", "»", "\\{", "é"]

/-- The reader of a `lakefile.lean` gives one answer with and without text that is not code. -/
private def lakefileNoise : Target := .pure "lakefile-noise"
  "DefaultTarget.parseLean: comments and literals with brackets, -- and declarations change nothing"
  (Gen.withParams (3 * 14 + 2) (Gen.tokens lakefileToks 30)) fun b =>
    Reader.run b do
    let place ← Reader.below (lakefileLines.size + 1)
    let form ← Reader.below 3
    let mut picks : Array (Nat × Nat × Nat) := #[]
    for _ in lakefileLines do
      picks := picks.push (← Reader.byte, ← Reader.byte, ← Reader.below 6)
    -- the random text, where it is text: a quoted string, a line comment, a block comment
    let junk := text (← Reader.rest)
    let extra :=
      if form == 0 then s!"def junk : String := {junk.quote}"
      else if form == 1 || (junk.splitOn "-/").length > 1 || (junk.splitOn "/-").length > 1 then
        "-- " ++ String.ofList (junk.toList.filter (· != '\n'))
      else s!"/- {junk} -/"
    -- a definition goes before a line that a declaration can stand before; a comment anywhere
    let mut at_ := place
    if form == 0 then
      for _ in lakefileLines do
        if lakefileLines[at_]?.any (!·.2) then at_ := at_ + 1
    let mut ls : Array String := #[]
    let mut k := 0
    for i in [0:lakefileLines.size] do
      let (l, decl) := lakefileLines[i]!
      let (pick, which, tail) := picks[i]!
      if i == at_ then ls := ls.push extra
      if pick % 4 == 1 then ls := ls.push commentNoise[which % commentNoise.size]!
      else if pick % 4 == 2 && decl then
        ls := ls.push (declNoise[which % declNoise.size]!.replace "K" (toString k))
        k := k + 1
      ls := ls.push (l ++ #["", "", "", "  -- ] (", "  /- [ -/", "  -- \""][tail]!)
    if at_ ≥ lakefileLines.size then ls := ls.push extra
    let file := "\n".intercalate ls.toList ++ "\n"
    let want : Array DefaultTarget.Pat := #[.one "First", .one "Second", .one "Second.A",
      .sub "Second.B" true, .one "Tool.Main"]
    let got := DefaultTarget.parseLean file
    return expect (got == some { pats := want, complete := true }) fun _ =>
      s!"{repr got} for\n{file}"

/-- This module's targets. -/
def targets : List Target :=
  [ignoreGlob, gitStatus, gitHunks, toolchain, recoveryName, recoveryCopy, buildOutput,
    lakefileNoise,
    settingsConfig,
    settingsSession, settingsTheme, settingsRecipe, settingsThemeFile,
    libraryRecord, trustRecords, imageProbe, imageManifest, diff]

end LeanTests.Fuzz.Project
