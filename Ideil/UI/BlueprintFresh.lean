/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Blueprint freshness: the data of the reducer

What the pure reducer keeps about the freshness of the built blueprint site, that is, if the site
is up to date. `Ideil/Project/BlueprintCache.lean` holds the fingerprint itself (the hashes of the
sources, the cache file). The reducer only asks (`AppJob.blueprintCheck`) and gets a
`BlueprintVerdict` back (`AppMsg.blueprintChecked`). The engine bridge reports each finished
blueprint build (`BlueprintFinished`: exit code, the pages whose bytes changed).

The behavior is in `Ideil/UI/RunBlueprintFresh.lean`. This file holds the types and the pure rules
for the debounce and the queue. The time comes in as an argument (the `nowMs` of the reducer), so
`State` can hold the rules and the tests can drive them.

## References

* `docs/design/site-server.md`: the freshness design.
-/

namespace Ideil.UI

/-- What a freshness check found (`Project.BlueprintCache.check`). -/
inductive BlueprintVerdict where
  /-- There is no built site (`<outDir>/index.html` is missing). -/
  | missing
  /-- The site was built from the current inputs. `adopted`: there was no record of a build by
  IDEiL, but the site is newer than each input (built outside IDEiL), so IDEiL accepted it. -/
  | fresh (adopted : Bool)
  /-- Inputs changed after the site was built. It gives the affected chapter modules (`all`: a
  global input changed, or nothing is known about the build), and why, in a few words. -/
  | stale (chapters : Array String) (all : Bool) (why : String)
  /-- The check itself failed (no workspace, files that IDEiL cannot read). IDEiL treats this
  verdict as unknown. -/
  | failed (err : String)
deriving Repr, BEq, Inhabited

/-- Why IDEiL asked for a check: what its verdict leads to (`RunBlueprintFresh.checkedMsg`). -/
inductive CheckWhy where
  /-- Blueprint: Open (and the other site opens). The site is already shown, and a stale verdict
  starts a rebuild in the background. -/
  | opened
  /-- A rebuild on save (with a debounce), or after a build that had a save in the queue. A stale
  verdict starts a rebuild. -/
  | auto
deriving Repr, BEq, Inhabited

/-- The state of the blueprint site that IDEiL shows: up to date, out of date, in a rebuild, or
not known (`BlueprintState.freshness`). The status item and the banner on the blueprint tabs show
it. -/
inductive Freshness where
  /-- No verdict: there is none yet, the check failed, or no site is built. IDEiL shows it as
  "freshness unknown" (the status item, a `?` badge, the banner), and never as it shows `fresh`.
  -/
  | unknown
  /-- The site was built from the current inputs. -/
  | fresh
  /-- Inputs changed after the build: the affected chapter modules. -/
  | stale (chapters : Array String)
  /-- A rebuild runs (the last stale chapters stay in `BpAuto.stale`). -/
  | building
deriving Repr, BEq, Inhabited

/-- A finished blueprint build as the engine bridge saw it (`BlueprintUpdate.finished?`). -/
structure BlueprintFinished where
  /-- Counts the blueprint runs of the bridge (the reducer acts one time for each run). -/
  seq : Nat
  /-- The exit code of the build (0: success). -/
  exit : UInt32
  /-- Site pages (relative to the site directory, `Ch/index.html`) that changed between the start
  and the end of the build. A page changed if its bytes changed, or if it was added or removed. -/
  pages : Array String := #[]
  /-- True if the fingerprint taken at the start of the build was recorded as the fingerprint of
  the site (exit 0). -/
  committed : Bool := false
  /-- True if no `vbp` ran, because Blueprint: Build found that the site is up to date (the
  fingerprint agreed). -/
  skipped : Bool := false
deriving Repr, BEq, Inhabited

/-- The records for the rebuild on save and for the build queue (pure). -/
structure BpAuto where
  /-- True if the `blueprintAutoRebuild` setting is on (UI config, on by default). -/
  enabled : Bool := true
  /-- A save occurred: check (and rebuild when stale) at this `nowMs` (2 s after the last save). -/
  due? : Option Nat := none
  /-- True if a check was wanted while a build ran. Then IDEiL checks again when the build ends
  (one check in the queue, never two). -/
  queued : Bool := false
  /-- True if Rebuild (force) was asked for while a build ran. Then IDEiL builds again when the
  build ends. -/
  queuedForce : Bool := false
  /-- True if a check is out and its verdict is not back yet. -/
  checking : Bool := false
  /-- The last `BlueprintFinished.seq` that the rules acted on. -/
  seenSeq : Nat := 0
  /-- The chapters of the last stale verdict (shown during the rebuild). -/
  stale : Array String := #[]
  /-- True if the last stale verdict affected each chapter. -/
  allStale : Bool := false
  /-- The last rebuild failed with this exit code (the site that IDEiL shows is older than the
  sources). -/
  failedExit? : Option UInt32 := none
  /-- True if the freshness rules started the current build in the background (the Build panel
  does not open). -/
  background : Bool := false
  /-- Web tabs reloaded after a build. IDEiL restores their scroll position on their next load. -/
  restore : Array Nat := #[]
  /-- The last `.lean` document for which IDEiL sent a `prepare` hint to the blueprint session.
  IDEiL sends one hint for each change of the active document. A finished build clears it. -/
  preparedPath : String := ""
deriving Repr, BEq, Inhabited

namespace BpAuto

/-- The debounce of the rebuild on save. -/
def debounceMs : Nat := 2000

/-- A save occurred at `now` (`relevant`: a file that can feed the blueprint, `.lean` or a Lake
file). The check is scheduled again `debounceMs` later. When the setting is off, nothing changes.
-/
def noteSave (a : BpAuto) (now : Nat) (relevant : Bool) : BpAuto :=
  if a.enabled && relevant then { a with due? := some (now + debounceMs) } else a

/-- The tick at `now`. It gives `true` when the check with the debounce must start now. While a
build runs (or a check is out), the due check goes into the queue (`queued`). It runs when the
build ends. -/
def tick (a : BpAuto) (now : Nat) (building : Bool) : BpAuto × Bool :=
  match a.due? with
  | none => (a, false)
  | some t =>
    if now < t then (a, false)
    else if building || a.checking then ({ a with due? := none, queued := true }, false)
    else ({ a with due? := none, checking := true }, true)

/-- What to do when a build ended. -/
inductive AfterBuild where
  /-- There was nothing in the queue. -/
  | nothing
  /-- A save came in during the build: check again (and rebuild when stale). -/
  | check
  /-- Rebuild (force) was asked for during the build. -/
  | force
deriving Repr, BEq, Inhabited

/-- The build ended (`cancelled`: by Build: Cancel, which also clears the queue). -/
def buildEnded (a : BpAuto) (cancelled : Bool) : BpAuto × AfterBuild :=
  let a' := { a with queued := false, queuedForce := false, background := false }
  if cancelled then (a', .nothing)
  else if a.queuedForce then (a', .force)
  else if a.queued then ({ a' with checking := true }, .check)
  else (a', .nothing)

end BpAuto

/-- The short name of a chapter module (`Chapters.Cayley` → `Cayley`). -/
def chapterShort (m : String) : String := (m.splitOn ".").getLastD m

/-- `Cayley, Main`, at most `n` names and then `+k`. It gives `all` when each chapter is affected.
-/
def staleLabel (chapters : Array String) (all : Bool) (n : Nat := 2) : String :=
  if all || chapters.isEmpty then "all" else
  let names := chapters.map chapterShort
  let shown := ", ".intercalate (names.extract 0 n).toList
  if names.size > n then s!"{shown} +{names.size - n}" else shown

/-- Why a generated site is out of date (`Ideil.Project.CodeSite.check`), as data. The constructor
decides if IDEiL can serve such a site (`SiteStale.unserved`), never its words. -/
inductive SiteStale where
  /-- There is no cache folder for the site of the project. -/
  | noFolder
  /-- No site was generated yet. -/
  | notGenerated
  /-- The site has no record of the generation that wrote it (or a record of a different format). -/
  | noRecord
  /-- The set of the built modules of the project changed. -/
  | modulesChanged
  /-- Modules, or modules that they import, were built again (`names`: up to three, and the number
  of the others). -/
  | rebuilt (names : String)
  /-- Of some modules it is not known if they or their imports changed: a compiled file has no hash,
  or an import is not found (`names`: as for `rebuilt`). -/
  | unknownImports (names : String)
  /-- The README, the license or the Lean files changed. -/
  | inputsChanged
  /-- A file that the informal statements were read from changed (`file`: its name). -/
  | statementsChanged (file : String)
  /-- A different generator wrote the site (an update of the app, or a rebuild of the VersoBlueprint
  of the project). -/
  | generatorChanged
  /-- The check itself failed (`why`). -/
  | checkFailed (why : String)
deriving Repr, BEq, Inhabited

/-- The words of the reason of a stale site, as the message and the banner tell them. -/
def SiteStale.text : SiteStale → String
  | .noFolder => "no cache folder"
  | .notGenerated => "not generated yet"
  | .noRecord => "no record of the last generation"
  | .modulesChanged => "the built modules changed"
  | .rebuilt names => s!"rebuilt: {names}"
  | .unknownImports names => s!"build record incomplete: {names}"
  | .inputsChanged => "the README, licence or Lean files changed"
  | .statementsChanged file => s!"the informal statements' source changed: {file}"
  | .generatorChanged => "the site generator changed"
  | .checkFailed why => why

/-- True if a site that is out of date for this reason is shown only after it is generated again.
This is true for a site without a record, and for a site that a different generator wrote. The
words, marks and colors of such a site come from that other generator. Its rules for "proved" can
be different from the rules of the current generator (the kernel replay of an earlier generator).
Thus IDEiL does not serve it
while the new generation runs. IDEiL serves each other stale site. -/
def SiteStale.unserved : SiteStale → Bool
  | .noRecord | .generatorChanged => true
  | _ => false

/-- Whose rules the marks of a served blueprint site follow, as the record of the site itself says
(`ofStatsPage`). There are two cases:

* the rules of the generator that IDEiL supplies. Its "proved" rests on the two-checker replay,
  and its Project Stats page has one headline for each Comparator challenge;
* not known.

IDEiL reads this when it serves the site, from the Project Stats page of the generator (the
`data-bp-schema-version` of its stats element, `schemaOf`). It never reads it from a sentence.
Only exactly the schema of that generator (`twoCheckerSchema`) counts. Thus these sites are not
known:

* a site of an earlier generator: schema 9 or 10 (other counts of complete nodes), schema 8
  (without the record of which sources the build compiled) or schema 7 (one headline for one
  challenge);
* a site of a later generator that IDEiL did not read.

IDEiL does not detect a generator that writes a false record: the record is the generator's own
word. -/
inductive SiteMarks where
  /-- The Project Stats page has the schema of the generator that IDEiL supplies (11). In this
  schema, these are true:

  * the replay record names its checkers;
  * each Comparator challenge has its own headline;
  * a module whose source is different from the build has no positive mark.

  A "proved" of the site needs both `con-leche` and `con-ron` to accept, and is about its own
  challenge only. -/
  | twoChecker
  /-- Not known (`why`: no Project Stats page, a page that states no schema or more than one, a
  different schema). The marks of the site are those of its generator alone. It is possible that
  one checker or none is behind a "proved". -/
  | unknown (why : String)
deriving Repr, BEq, Inhabited

namespace SiteMarks

/-- The schema of the Project Stats page that the generator IDEiL supplies writes (the two-checker
replay, one headline for each Comparator challenge). It is the only schema whose marks IDEiL
knows. -/
def twoCheckerSchema : Nat := 11

/-- One attribute of an HTML start tag as `startTags` reads it. It has the name in ASCII lower
case, the value, and if the value was written in double quotes (the form of the generator). -/
structure Attr where
  /-- The name, in ASCII lower case (HTML attribute names are not case-sensitive). -/
  name : String
  /-- The value as written, without its quotes and with no reference decoded. -/
  value : String
  /-- True if the value was written in double quotes. -/
  quoted : Bool
deriving Repr, BEq, Inhabited

/-- True if `c` ends an attribute name or an unquoted value. -/
private def isTagSpace (c : UInt8) : Bool :=
  c == ' '.toUInt8 || c == '\t'.toUInt8 || c == '\n'.toUInt8 || c == '\r'.toUInt8 ||
    c == 0x0C

/-- The ASCII lower case of a byte. -/
private def lowerByte (c : UInt8) : UInt8 :=
  if 'A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8 then c + 32 else c

/-- The first index `≥ i` at which the bytes of `pat` occur in `b` (with ASCII case ignored), or
`b.size`. -/
private partial def findFrom (b : ByteArray) (pat : ByteArray) (i : Nat) : Nat :=
  if i + pat.size > b.size then b.size
  else if (List.range pat.size).all fun k => lowerByte b[i + k]! == lowerByte pat[k]! then i
  else findFrom b pat (i + 1)

/-- The first index `≥ i` at which `p` holds of the byte, or `b.size`. -/
private partial def scanTo (b : ByteArray) (p : UInt8 → Bool) (i : Nat) : Nat :=
  if i ≥ b.size then b.size else if p b[i]! then i else scanTo b p (i + 1)

/-- The text of the bytes `[i, j)` of `b` (invalid UTF-8 gives the empty string). -/
private def slice (b : ByteArray) (i j : Nat) : String :=
  (String.fromUTF8? (b.extract i j)).getD ""

/-- The attributes of the start tag whose name ends before `i`, the index after its `>`, and if
the tag was closed. A tag or a quoted value that the end of the text cuts off is not closed (an
HTML parser drops such a tag). -/
private partial def attrsFrom (b : ByteArray) (i : Nat) (acc : Array Attr) :
    Array Attr × Nat × Bool :=
  let i := scanTo b (fun c => !isTagSpace c) i
  if i ≥ b.size then (acc, b.size, false)
  else if b[i]! == '>'.toUInt8 then (acc, i + 1, true)
  else if b[i]! == '/'.toUInt8 then attrsFrom b (i + 1) acc
  else
    let e := scanTo b (fun c => isTagSpace c || c == '='.toUInt8 || c == '>'.toUInt8 ||
      c == '/'.toUInt8) (i + 1)
    let name := (slice b i e).map fun c => if c.isUpper then c.toLower else c
    let j := scanTo b (fun c => !isTagSpace c) e
    if j < b.size && b[j]! == '='.toUInt8 then
      let k := scanTo b (fun c => !isTagSpace c) (j + 1)
      if k < b.size && (b[k]! == '"'.toUInt8 || b[k]! == '\''.toUInt8) then
        let q := b[k]!
        let close := scanTo b (· == q) (k + 1)
        if close ≥ b.size then (acc, b.size, false) else
        attrsFrom b (close + 1)
          (acc.push { name, value := slice b (k + 1) close, quoted := q == '"'.toUInt8 })
      else
        let close := scanTo b (fun c => isTagSpace c || c == '>'.toUInt8) k
        attrsFrom b close (acc.push { name, value := slice b k close, quoted := false })
    else attrsFrom b e (acc.push { name, value := "", quoted := false })

/-- The elements whose content is text up to their end tag, not markup. `plaintext` has no end
tag, so the rest of the text is its content. -/
private def rawTextTags : List String :=
  ["script", "style", "textarea", "title", "xmp", "iframe", "noembed", "noframes", "noscript",
    "plaintext"]

/-- The start tags of `html` in order, each as its name in ASCII lower case and its attributes.
The function reads them as an HTML parser tokenizes them:

* it skips comments, declarations, processing instructions and end tags;
* it reads attribute values up to their closing quote (a `<` or `>` in a value is text);
* it drops a tag that the end of the text cuts off;
* the content of the raw-text elements (`script`, `style`, `iframe` and the like) is text up to
  the end tag.

Text between tags (prose, an attribute written out in a sentence) is not a tag. This reading and
the reading of a browser can be different (a comment closed by `--!>`, a `title` in SVG). For
these cases `schemaOf` also counts the name of the attribute in the full text. The function makes
one pass over the bytes. -/
partial def startTags (html : String) : Array (String × Array Attr) :=
  let b := html.toUTF8
  let rec go (i : Nat) (acc : Array (String × Array Attr)) : Array (String × Array Attr) :=
    let i := scanTo b (· == '<'.toUInt8) i
    if i + 1 ≥ b.size then acc
    else
      let c := b[i + 1]!
      if c == '!'.toUInt8 && i + 3 < b.size && b[i + 2]! == '-'.toUInt8 &&
          b[i + 3]! == '-'.toUInt8 then
        let e := findFrom b "-->".toUTF8 (i + 4)
        go (e + 3) acc
      else if c == '!'.toUInt8 || c == '?'.toUInt8 || c == '/'.toUInt8 then
        go (scanTo b (· == '>'.toUInt8) (i + 2) + 1) acc
      else if ('a'.toUInt8 ≤ lowerByte c && lowerByte c ≤ 'z'.toUInt8) then
        let e := scanTo b (fun c => isTagSpace c || c == '>'.toUInt8 || c == '/'.toUInt8) (i + 1)
        let name := (slice b (i + 1) e).map fun c => if c.isUpper then c.toLower else c
        let (attrs, next, closed) := attrsFrom b e #[]
        let acc := if closed then acc.push (name, attrs) else acc
        if rawTextTags.contains name then go (findFrom b ("</" ++ name).toUTF8 next) acc
        else go next acc
      else go (i + 1) acc
  go 0 #[]

/-- `n` plus the number of places at or after `i` where the bytes of `pat` occur in `b` (with
ASCII case ignored, `findFrom`). -/
private partial def countFrom (b pat : ByteArray) (i n : Nat) : Nat :=
  let k := findFrom b pat i
  if k ≥ b.size then n else countFrom b pat (k + 1) (n + 1)

/-- True if `s` is a number in the form that the generator writes: decimal digits, no sign, no
space, no leading zero. -/
def isCanonicalNat (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit && (s == "0" || !s.startsWith "0")

/-- The schema that the Project Stats page `html` states, or why the function reads none. The
schema is the value of the `data-bp-schema-version` attribute of the stats element of the page.
This element is the start tag that the generator writes with the class `bp_project_stats`
(`startTags`: never text, a comment or a script). These conditions must be true:

* the attribute occurs exactly one time in the page, on that element;
* it is in double quotes;
* it is a number in the form of the generator (`isCanonicalNat`);
* its name, in any case, occurs nowhere else in the text.

The last condition also counts a copy that a reading of tags unlike that of a browser can hide or
show. A different attribute whose name only ends in the name is not the attribute. Two such
attributes, two stats elements or a second occurrence of the name give more than one schema. All
other cases (no such attribute, a different form of the value) give no schema. -/
def schemaOf (html : String) : Except String Nat :=
  let tags := startTags html
  let isStats (attrs : Array Attr) : Bool :=
    attrs.any fun a => a.name == "class" &&
      (a.value.splitToList (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
        c == '\x0c')).contains
        "bp_project_stats"
  let stated := tags.foldl (fun n (_, attrs) =>
    n + (attrs.filter (·.name == "data-bp-schema-version")).size) 0
  let stats := tags.filter fun (_, attrs) => isStats attrs
  -- every occurrence of the name in the text, in any case, wherever it stands
  let named := countFrom html.toUTF8 "data-bp-schema-version".toUTF8 0 0
  if stated > 1 || stats.size > 1 || named > 1 then
    .error "its Project Stats page states more than one schema"
  else
    match stats[0]? with
    | none => .error "its Project Stats page states no schema"
    | some (_, attrs) =>
      match attrs.find? (·.name == "data-bp-schema-version") with
      | some a =>
        if a.quoted && isCanonicalNat a.value then .ok a.value.toNat!
        else .error "its Project Stats page states no schema"
      | none => .error "its Project Stats page states no schema"

/-- What the Project Stats page `html` (`none`: there is none) says about the marks of the site.
It is exactly the schema of the generator that IDEiL supplies (`schemaOf`, `twoCheckerSchema`), or
why the marks are not known. -/
def ofStatsPage (html? : Option String) : SiteMarks :=
  match html? with
  | none => .unknown "it has no Project Stats page"
  | some html =>
    match schemaOf html with
    | .error why => .unknown why
    | .ok n =>
      if n == twoCheckerSchema then .twoChecker
      else .unknown s!"its Project Stats page has schema {n}, not {twoCheckerSchema}"

/-- True if the Project Stats page `html` says that sources are different from the build that its
kernel replay checked. This is true when one of these is true:

* its replay band lists modules whose source changed after the build, or is not known to agree
  with the build (an element of class `bp_stats_replay_source_changed`);
* its replay summary marks its acceptance as that of the compiled build (a
  `data-bp-replay-sources` attribute, or the value `changed` of `data-bp-replay`).

The function reads this from the start tags of the page (`startTags`), never from a sentence. A
page that says none of this is not read as changed. -/
def sourcesChanged (html : String) : Bool :=
  (startTags html).any fun (_, attrs) => attrs.any fun a =>
    (a.name == "class" &&
      (a.value.splitToList (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
        c == '\x0c')).contains "bp_stats_replay_source_changed") ||
    a.name == "data-bp-replay-sources" ||
    (a.name == "data-bp-replay" && a.value == "changed")

/-- The frame line of a web tab on a site with these marks (`none` for `twoChecker`). -/
def note? : SiteMarks → Option String
  | .twoChecker => none
  | .unknown why => some s!"This site's marks come from the project's own generator ({why}); \
      IDEiL has not checked them"

end SiteMarks

end Ideil.UI
