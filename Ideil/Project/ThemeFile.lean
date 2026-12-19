/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.IO
import Ideil.Core.Invisible
import Ideil.UI.ThemeRecipe
import Ideil.Project.ConfigDir

/-!
# Theme file

`~/.config/ideil-cad/theme.conf` holds a `ThemeSpec` in the text format of `ThemeSpec.toLines`.
`IDEIL_THEME` picks the start theme:

* unset: the file if it exists, else the built-in default theme;
* `off`: the built-in default theme, and no file is read (the default of the pty harness);
* `dark` or `light`: that preset (the file, if there is one, is still offered as "Custom");
* anything else: a path to read instead of the default file (and to save to).

The built-in default is `none`. Each shell then picks its own variant (`State.darkPreset`):

* Dark 2026 in the GUI;
* its terminal variant on a full-color terminal;
* Dark+ on a 256-color terminal;
* else the 16-color tokens.

IDEiL reads the file synchronously at start (`initialState`). The `Cmd.io (.saveTheme spec)` job
of the shell saves it.

## The recipe

A theme made in the designer also has a recipe (`ThemeRecipe`: seeds, controls, overrides, pins,
links, the light and dark pair). The file keeps it as `#@` lines after the slot lines
(`ThemeRecipe.toLines`). Older builds skip these lines as comments. The slot lines are written in
full as before, and they stay authoritative:

* `toText sp (some r)` writes the slot lines of `sp`, then the `#@` lines of `r`. `toText sp none`
  is the file as before.
* A recipe made in both modes (a light and dark pair, `ThemeRecipe.paired`) keeps the overrides
  of both modes, and says so with `#@ pair = on`. `#@ follow = on` is written when the theme
  follows the macOS appearance. A recipe of one mode writes neither line, so its file is as
  before. The slot lines are those of the shown mode.
* `ofText` reads both (`Contents`). Without the `#@ recipe 1` line, the file has no recipe, and its
  `#@` lines are comments, exactly as before. A slot line that does not agree with what the recipe
  derives becomes an override (`ThemeRecipe.exactify`, seeds kept). Its slot is listed as edited
  outside (`Contents.editedOutside`), so the slot line wins.
* **Which side was edited.** A file written with a recipe ends with a `#@ digest` line
  (`digestLine`). It has a digest of its slot colors (`slotDigest`) and one of its recipe lines
  (`recipeDigest`). These rules apply on load:
  * The slot lines still match their digest, but the recipe lines do not. Then someone edited
    only the recipe by hand. The recipe wins, the theme is derived from it, and nothing becomes an
    override (`Contents.recipeEdited`).
  * When the slot lines are different, they win as overrides, as above.
  * When both are different, the result is the same, and the start message says that someone
    edited both (`Contents.bothEdited`).

  A file without the line (written by an older build) loads as described above. So
  does a file with a line that is not understood (reported as an ignored line). A wrong digest only
  means "edited".
* IDEiL rejects a `#@` line by line number, with the one message of the file about ignored lines,
  in these cases:
  * it is longer than `maxRecipeLine`;
  * it holds a control, direction-changing or invisible character (`hostileChar`);
  * it comes after the first `maxRecipeLines` `#@` lines;
  * it is not understood (`ThemeRecipe.ofLines`).

  The rest of the file still loads.

`ofText (toText sp (some r))` gives back `sp.complete` and the recipe `r` when `sp` is what `r`
derives in its shown mode. The names are cleaned by `cleanName`, and the name of the shown mode and
the radius come from `sp`. Nothing is reported, and no slot is edited outside.

**Reading.** IDEiL reads the file through the bounded reader of the settings folder
(`ConfigDir.readText?`, at most `ConfigDir.themeCap` bytes). It follows a link to a regular file.
IDEiL does not use a refused file (not a regular file, too large) or a file that is not UTF-8. The
message line says so one time, and IDEiL uses the default theme. At start, IDEiL reads the file one
time (`atLaunch`). This gives the start theme, the "Custom" entry, the follow of the appearance and
the start message.

## References

* `docs/THEMES.md`: the theme file format.
-/

namespace Ideil.Project.ThemeFile

open Ideil.UI

/-- The file to read and save: the path of `IDEIL_THEME`, else `theme.conf` in the settings
directory `dir` (`ConfigDir.dir`). The result is `none` with `IDEIL_THEME=off` or no directory. -/
def pathIn (env : Option String) (dir : Option System.FilePath) : Option System.FilePath :=
  ConfigDir.resolveIn env dir "theme.conf" (defaultWords := ["light", "dark"])

/-- `pathIn` in the default directory of `$HOME` (`~/.config/ideil-cad/theme.conf`). -/
def pathFor (env home : Option String) : Option System.FilePath :=
  ConfigDir.resolve env home "theme.conf" (defaultWords := ["light", "dark"])

/-- Set by the test executables: the theme file is never read or written (as
`IDEIL_THEME=off`, and the editor's Save has nowhere to write). -/
initialize disabled : IO.Ref Bool ← IO.mkRef false

/-- `IDEIL_THEME`, or `off` when `disabled` is set. -/
def themeEnv : IO (Option String) := do
  if ← disabled.get then return some "off"
  IO.getEnv "IDEIL_THEME"

/-- The theme file in use (`none`: off, or `disabled` is set). See `pathFor`. -/
def path : IO (Option System.FilePath) := do
  return pathIn (← themeEnv) (← ConfigDir.dir)

/-! ### The recipe lines -/

/-- The longest `#@` line read, in characters (trimmed). IDEiL rejects a longer one. A complete
recipe line is under 100 characters, and a name has at most `maxName`. -/
def maxRecipeLine : Nat := 512

/-- The most `#@` lines read. IDEiL rejects the lines after them. A complete recipe of both modes
has at most about 800 lines. These are a seed on each line, an override for each slot and mode, pins
and links. -/
def maxRecipeLines : Nat := 4096

/-- The longest theme name the recipe keeps, in characters. -/
def maxName : Nat := 256

/-- True if `c` is a character that a `#@` line must not hold. This is a control character
(C0, DEL, C1). It is also a character that each name shows with a mark
(`Ideil.Core.Invisible.isFlagged`). These are the bidirectional controls and the characters that
show as nothing or a blank, which include the line and paragraph separators. -/
def hostileChar (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || (0x7F ≤ n && n ≤ 0x9F) || Ideil.Core.Invisible.isFlagged c

/-- A theme name as the recipe keeps it: without `hostileChar`s, at most `maxName` characters,
trimmed (so that its `#@` line reads back the same). -/
def cleanName (n : String) : String :=
  (String.ofList ((n.toList.filter (!hostileChar ·)).take maxName)).trimAscii.toString

/-- The recipe with both names cleaned (`cleanName`). -/
def cleanRecipe (r : ThemeRecipe) : ThemeRecipe :=
  { r with nameDark := cleanName r.nameDark, nameLight := cleanName r.nameLight }

/-- The recipe of the lines of a file, and the (1-based, ascending) numbers of its rejected `#@`
lines. It is `ThemeRecipe.ofLines` on the lines that are left after IDEiL sets aside the hostile
ones (too long, a `hostileChar`, after `maxRecipeLines`), with names cleaned. Without the header
line, there is no recipe and no rejected line (the `#@` lines are comments, as in older builds). -/
def recipeOf (ls : Array String) : Option ThemeRecipe × Array Nat := Id.run do
  let ls := Ideil.Core.KeyValue.dropBom ls
  let mut kept : Array String := Array.mkEmpty ls.size
  let mut hostile : Array Nat := #[]
  let mut n := 0
  for l in ls do
    let t := l.trimAscii.toString
    if !t.startsWith "#@" then
      kept := kept.push ""
    else
      n := n + 1
      if n > maxRecipeLines || t.length > maxRecipeLine || t.any hostileChar then
        hostile := hostile.push (kept.size + 1)
        kept := kept.push ""
      else
        kept := kept.push t
  let (r?, bad) := ThemeRecipe.ofLines kept
  match r? with
  | some r => return (some (cleanRecipe r), (hostile ++ bad).qsort (· < ·))
  | none => return (none, #[])

/-- The recipe made to agree with the slot lines `sp`, and the slots that did not agree. The name of
the shown mode and the radius are those of `sp`. Each slot whose derived style in the shown mode is
different from that of `sp` becomes an override (`ThemeRecipe.exactify`). No links are inferred,
and the seeds and the other mode are kept. This continues until the recipe derives `sp`. That
takes a few passes at most, because an override of a surface can move a slot solved on it. -/
def reconcile (sp : ThemeSpec) (r : ThemeRecipe) : ThemeRecipe × Array ThemeSlot := Id.run do
  let sp := sp.complete
  let m := r.mode
  let mut r := cleanRecipe { r.setName m sp.name with radiusPx := sp.radiusPx }
  let differs (r : ThemeRecipe) : Array ThemeSlot :=
    let d := r.derive m
    ThemeSlot.all.filter fun sl => d.get sl != sp.get sl
  let edited := differs r
  if edited.isEmpty then return (r, #[])
  for _ in [0:4] do
    r := r.exactify sp m false
    if (differs r).isEmpty then break
  return (r, edited)

/-! ### The digest line -/

/-- The 64-bit FNV-1a hash of the UTF-8 bytes of `s`. It is a digest that is the same in each build
and on each machine. `String.hash` does not promise this. -/
def fnv1a64 (s : String) : UInt64 :=
  s.toUTF8.foldl (init := 0xcbf29ce484222325) fun h b => (h ^^^ b.toUInt64) * 0x100000001b3

/-- `h` as 16 lowercase hex digits. -/
def hex16 (h : UInt64) : String :=
  let d := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - min 16 d.length) '0' ++ d)

/-- The digest of the slot colors of a theme: the key and style of each slot, in the order of
`ThemeSlot.all`. It does not include the name or the radius, which the slot lines always give. -/
def slotDigest (sp : ThemeSpec) : String :=
  let sp := sp.complete
  hex16 (fnv1a64 (String.join (ThemeSlot.all.toList.map fun sl =>
    s!"{sl.key}={ThemeSpec.styleStr (sp.get sl)}\n")))

/-- The digest of a recipe's `#@` lines as they are printed (`ThemeRecipe.toLines`). -/
def recipeDigest (r : ThemeRecipe) : String :=
  hex16 (fnv1a64 ("\n".intercalate r.toLines.toList))

/-- The key of the digest line, `#@ digest = <slots> <recipe>`. -/
def digestKey : String := "digest"

/-- The digest line of a file with the slot lines of `sp` and the recipe lines of `r`. -/
def digestLine (sp : ThemeSpec) (r : ThemeRecipe) : String :=
  s!"#@ {digestKey} = {slotDigest sp} {recipeDigest r}"

/-- The two digests of the value of a digest line: two words of 16 lowercase hex digits. The result
is `none` for anything else. -/
def digestOf? (v : String) : Option (String × String) :=
  let ok (w : String) := w.length == 16 && w.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  match (v.splitOn " ").filter (!·.isEmpty) with
  | [a, b] => if ok a && ok b then some (a, b) else none
  | _ => none

/-- The trimmed `#@` line `t` as a digest line:

* `some (some d)` when it is one and is understood;
* `some none` when its key is that of the digest, but its value is not understood;
* `none` when it is a different line. -/
def digestLine? (t : String) : Option (Option (String × String)) :=
  match Ideil.Core.KeyValue.splitKV? (String.ofList (t.toList.drop 2)) with
  | some (k, v) => if k == digestKey then some (digestOf? v) else none
  | none => none

/-! ### Reading and writing -/

/-- A theme file as read (`ofText`). -/
structure Contents where
  /-- The theme. It is that of the slot lines (exactly `ThemeSpec.ofText`), which win. The exception
  is when someone edited only the recipe lines (`recipeEdited`). Then it is what the recipe
  derives, with the name and radius of the slot lines. -/
  spec : ThemeSpec
  /-- The recipe, made to agree with the slot lines. It is `none` without the `#@ recipe 1` line. -/
  recipe : Option ThemeRecipe := none
  /-- The slots whose line disagreed with the recipe (now overrides): edited outside the designer.
  -/
  editedOutside : Array ThemeSlot := #[]
  /-- The (1-based, ascending) numbers of each ignored line: slot lines and `#@` lines. -/
  bad : Array Nat := #[]
  /-- True if only the recipe lines were edited by hand (the digest line says the slot lines were
  not): the theme is the recipe's. -/
  recipeEdited : Bool := false
  /-- True if both the slot lines and the recipe lines were edited by hand: the slot lines won. -/
  bothEdited : Bool := false
deriving BEq, Inhabited

/-- The spec of a file, its recipe as written (not yet reconciled), the two digests of its digest
line, and its ignored lines. The ignored lines include a digest line that cannot be read or that
occurs again. Nothing is derived. -/
def scanAll (t : String) : ThemeSpec × Option ThemeRecipe × Option (String × String) × Array Nat :=
  let ls := Ideil.Core.KeyValue.lines t
  let (sp, bad) := ThemeSpec.ofLinesReport ls
  -- the digest line, taken out before the recipe reader sees the lines
  let (ls', dg?, dbad) := ls.zipIdx.foldl (init := (Array.mkEmpty ls.size, none, #[]))
    fun (acc, dg?, dbad) (l, i) =>
      let t := l.trimAscii.toString
      if !t.startsWith "#@" || t.length > maxRecipeLine then (acc.push l, dg?, dbad) else
      match digestLine? t with
      | none => (acc.push l, dg?, dbad)
      | some (some d) =>
        if dg?.isSome then (acc.push "", dg?, dbad.push (i + 1)) else (acc.push "", some d, dbad)
      | some none => (acc.push "", dg?, dbad.push (i + 1))
  let (r?, rbad) := recipeOf ls'
  match r? with
  | some r => (sp, some r, dg?, (bad ++ rbad ++ dbad).qsort (· < ·))
  | none => (sp, none, none, (bad ++ rbad).qsort (· < ·))

/-- The spec of a file, its recipe as written (not yet reconciled) and its ignored lines. Nothing is
derived, because the start message uses only the lines. -/
def scan (t : String) : ThemeSpec × Option ThemeRecipe × Array Nat :=
  let (sp, r?, _, bad) := scanAll t
  (sp, r?, bad)

/-- The recipe `r` with the name of the shown mode and the radius of the slot lines `sp` (names
cleaned). This is the recipe of the file before anything is derived. -/
def withSlotNames (sp : ThemeSpec) (r : ThemeRecipe) : ThemeRecipe :=
  cleanRecipe { r.setName r.mode sp.name with radiusPx := sp.radiusPx }

/-- The text of a theme file, read. It has the slot lines, the recipe and each ignored line (see the
module doc). The recipe is reconciled with the slot lines, or wins when someone edited only the
recipe. -/
def ofText (t : String) : Contents :=
  let (spec, r?, dg?, bad) := scanAll t
  match r? with
  | none => { spec, bad }
  | some r =>
    let slotsSame := dg?.any fun (ds, _) => ds == slotDigest spec
    let recipeSame := dg?.any fun (_, dr) => dr == recipeDigest r
    if slotsSame && recipeSame then
      -- written so by IDEiL and not edited
      { spec, recipe := some (withSlotNames spec r), bad }
    else if slotsSame then
      -- only the recipe lines were edited: the theme is the recipe's
      let r := withSlotNames spec r
      let d := r.derive r.mode
      { spec := { d with name := spec.name, radiusPx := spec.radiusPx }, recipe := some r, bad,
        recipeEdited := true }
    else
      let (r', editedOutside) := reconcile spec r
      { spec, recipe := some r', editedOutside, bad,
        bothEdited := dg?.isSome && !recipeSame }

/-- The theme of the text of a file. It derives only when it must. It is the theme of the slot
lines, except when the digest line says that someone edited only the recipe lines. Then it is the
spec of `ofText`, without its reconciliation. -/
def specOfText (t : String) : ThemeSpec :=
  let (spec, r?, dg?, _) := scanAll t
  match r?, dg? with
  | some r, some (ds, dr) =>
    if ds == slotDigest spec && dr != recipeDigest r then (ofText t).spec else spec
  | _, _ => spec

/-- The text of the file. It has these parts:

* the complete slot lines of `sp` (`ThemeSpec.toText`, as without a recipe);
* with a recipe, its `#@` lines, reconciled with `sp` so that the slot lines and the recipe agree;
* the digest line (`digestLine`), written only when the reconciled recipe derives exactly the
  slot lines. -/
def toText (sp : ThemeSpec) (r? : Option ThemeRecipe := none) : String :=
  let sp := sp.complete
  match r? with
  | none => sp.toText
  | some r =>
    let r' := (reconcile sp r).1
    let exact := (r'.derive r'.mode).styles == sp.styles
    Ideil.Core.KeyValue.render
      (sp.toLines ++ r'.toLines ++ (if exact then #[digestLine sp r'] else #[]))

/-- What IDEiL uses instead of a theme file that it did not read (the note of
`ConfigDir.readText?`). -/
def unreadNote : String := "the default theme is used"

/-- The text of the theme file `f`, through the bounded reader of the settings folder (at most
`ConfigDir.themeCap` bytes). A refused file, or a file that is not UTF-8, gives `none`. The message
line says so one time (`unreadNote`). -/
def readText? (f : System.FilePath) : IO (Option String) :=
  ConfigDir.readText? f ConfigDir.themeCap unreadNote

/-- The theme in `f` (`specOfText`), if it can be read. -/
def read? (f : System.FilePath) : IO (Option ThemeSpec) := do
  return (← readText? f).map specOfText

/-- The contents of `f` (`ofText`), if it can be read. -/
def readContents? (f : System.FilePath) : IO (Option Contents) := do
  return (← readText? f).map ofText

/-- The start message about the text `t` of a theme file named `file`. It tells the ignored lines
(slot lines and rejected `#@` lines). It also tells if someone edited both the slot lines and the
recipe lines by hand (then the slot lines won). The result is `none` when there is nothing to say.
-/
def launchNote (file t : String) : Option String :=
  let (spec, r?, dg?, bad) := scanAll t
  let both :=
    match r?, dg? with
    | some r, some (ds, dr) => ds != slotDigest spec && dr != recipeDigest r
    | _, _ => false
  let bothNote := s!"{file}: its colour lines and its recipe lines were both edited by hand; \
    the colour lines win"
  match ThemeSpec.badLinesMessage file bad, both with
  | some m, true => some s!"{m}; {bothNote}"
  | some m, false => some m
  | none, true => some bothNote
  | none, false => none

/-- The message about the ignored lines and hand edits of the theme file (`launchNote`), from its
own read (`none`: no file, or nothing to say). At start, IDEiL reads the file one time, in
`atLaunch`. -/
def badLinesReport (env : Option String) (dir : Option System.FilePath) :
    IO (Option String) := do
  let some f := pathIn env dir | return none
  let some t ← readText? f | return none
  return launchNote (f.fileName.getD f.toString) t

/-- `(start, custom)` for an `IDEIL_THEME` value and the spec `file?` of the theme file. `start` is
the theme to start with (`none` = the built-in default, which each shell resolves). `custom` is the
spec of the file (the "Custom (theme.conf)" entry). -/
def chooseOf (env : Option String) (file? : Option ThemeSpec) :
    Option ThemeSpec × Option ThemeSpec :=
  match env with
  | some "off" | some "dark" => (none, file?)
  | some "light" => (some ThemeSpec.light, file?)
  | _ => (file?, file?)

/-- `chooseOf` for an `IDEIL_THEME` value, the theme file of `env` in the settings directory
`dir` read (`read?`). -/
def choose (env : Option String) (dir : Option System.FilePath) :
    IO (Option ThemeSpec × Option ThemeSpec) := do
  let file ← match pathIn env dir with
    | some f => read? f
    | none => pure none
  return chooseOf env file

/-- `choose` with the process environment. -/
def load : IO (Option ThemeSpec × Option ThemeSpec) := do
  choose (← themeEnv) (← ConfigDir.dir)

/-- The contents of the theme file in use (`path`). The result is `none` when there is no file or it
cannot be read. -/
def loadContents : IO (Option Contents) := do
  let some f ← path | return none
  readContents? f

/-- Writes `sp`, and the recipe `r?` if there is one (`toText`), to the theme file. The result is
`false` when there is no theme file (`IDEIL_THEME=off`, or `disabled`) or the write failed. -/
def saveWith (sp : ThemeSpec) (r? : Option ThemeRecipe) : IO (Bool × String) := do
  let some f ← path | return (false, "")
  return (← ConfigDir.writeText f (toText sp r?), f.toString)

/-- Write `sp` and its recipe `r` to the theme file (`saveWith`). -/
def saveRecipe (sp : ThemeSpec) (r : ThemeRecipe) : IO (Bool × String) := saveWith sp (some r)

/-- The recipe that the theme designer edits for the theme in use `sp`. The result also has the
slots edited outside it. It is the first of these:

* the recipe of the theme file (its contents `c?`). This applies when the file has a recipe and
  its slot lines are those of `sp`. The slots are those whose line did not agree with it
  (`Contents.editedOutside`).
* the recipe of the file shown in its other mode, when it is a pair and `sp` is that mode. This
  occurs when the theme follows the macOS appearance, or the mode was switched.
* else `ThemeSpec.designRecipe sp` (the recipe of a recipe-native preset, or a fit), and no slots.
  -/
def designerRecipe (sp : ThemeSpec) (c? : Option Contents)
    (contrast? : Option ThemeRules.Contrast := none) : ThemeRecipe × Array ThemeSlot :=
  match c? with
  | some c =>
    match c.recipe with
    | some r =>
      if c.spec.complete.styles == sp.complete.styles then (r, c.editedOutside)
      else if r.paired && (r.derive r.mode.other).styles == sp.complete.styles then
        ({ r with mode := r.mode.other }, #[])
      else (sp.designRecipe contrast?, #[])
    | none => (sp.designRecipe contrast?, #[])
  | none => (sp.designRecipe contrast?, #[])

/--  The recipe of the file, when the file (its contents `c?`) has one and its slot lines are those
of `sp`. Thus a theme saved unchanged keeps its design. Else none. This is the first case of
`designerRecipe`. -/
def keptRecipe (sp : ThemeSpec) (c? : Option Contents) : Option ThemeRecipe :=
  c?.bind fun c => if c.spec.complete.styles == sp.complete.styles then c.recipe else none

/-- The recipe that a save of `sp` from outside the designer writes, from the contents `c?` of the
file. It is the recipe that the designer opens with and saves (`designerRecipe`). Thus each save of
the theme writes what the Save of the designer writes. -/
def saveRecipeFor (sp : ThemeSpec) (c? : Option Contents) : ThemeRecipe :=
  (designerRecipe sp c?).1

/-- Preferences: Save Theme when no designer tab holds the recipe of `sp`. It saves `sp` and the
recipe that the designer saves (`saveRecipeFor`, from the file as it is). That recipe is the recipe
of the file when its slot lines are those of `sp`, else a fit, calculated off the main thread. The
result is `(false, "")` with no theme file. -/
def save (sp : ThemeSpec) : IO (Bool × String) := do
  let some f ← path | return (false, "")
  let c? ← try readContents? f catch _ => pure none
  return (← ConfigDir.writeText f (toText sp (some (saveRecipeFor sp c?))), f.toString)

/-- The Save of the theme designer: `sp` with the recipe of the designer (`saveRecipe`), or, without
one, exactly `save` (the file of `path`). With `IDEIL_THEME=off`, or when `disabled` is set, nothing
is written. The answer is then `(false, "")`, which the hint row reports as "Theme not saved (no
theme file …)". -/
def saveHome (sp : ThemeSpec) (r? : Option ThemeRecipe := none) : IO (Bool × String) :=
  match r? with
  | some r => saveRecipe sp r
  | none => save sp

/-- The follow of the macOS appearance at start, from the contents `c?` of the theme file and the
start theme `start?`. It is on, with the pair of the file, when the file is the start theme and
its recipe is a pair that follows (`#@ follow = on`). Else it is off. -/
def followOf (start? : Option ThemeSpec) (c? : Option Contents) : ThemeFollow :=
  match start?, c? with
  | some sp, some c =>
    match c.recipe with
    | some r =>
      if r.follow && r.paired && c.spec.complete.styles == sp.complete.styles then
        ThemeFollow.ofPair r else {}
    | none => {}
  | _, _ => {}

/-- `followOf` for a theme file's text `t`: the file is read with its recipe only when its `#@`
lines say it follows. -/
def followOfText (start? : Option ThemeSpec) (t : String) : ThemeFollow :=
  if start?.isNone then {} else
  let (_, r?, _) := scan t
  if !r?.any (·.follow) then {} else followOf start? (some (ofText t))

/-- `followOf` for the theme file in use, from its own read (`followOfText`). At start, IDEiL reads
the file one time, in `atLaunch`. -/
def loadFollow (start? : Option ThemeSpec) : IO ThemeFollow := do
  if start?.isNone then return {}
  let some f ← path | return {}
  let some t ← readText? f | return {}
  return followOfText start? t

/-- What the start takes from the theme file, read one time (`atLaunch`). -/
structure AtLaunch where
  /-- The theme to start with (`chooseOf`), or `none` for the built-in default. -/
  start? : Option ThemeSpec := none
  /-- The file's theme, the "Custom (theme.conf)" entry. -/
  custom? : Option ThemeSpec := none
  /-- Following the macOS appearance (`followOfText`). -/
  follow : ThemeFollow := {}
  /-- The start message about the file (`launchNote`). A file that is not read says so through
  `ConfigDir.takeNotes` instead. -/
  message? : Option String := none
  deriving Inhabited

/-- `AtLaunch` for an `IDEIL_THEME` value `env`, the theme file `f?` and its text `t?` (pure). -/
def atLaunchOf (env : Option String) (f? : Option System.FilePath) (t? : Option String) :
    AtLaunch :=
  let file? := t?.map specOfText
  let (start?, custom?) := chooseOf env file?
  match f?, t? with
  | some f, some t =>
    { start?, custom?, follow := followOfText start? t,
      message? := launchNote (f.fileName.getD f.toString) t }
  | _, _ => { start?, custom? }

/-- The theme file at start, read one time through the bounded reader (`readText?`). It gives the
start theme, the "Custom" entry, the follow of the appearance and the start message
(`atLaunchOf`). -/
def atLaunch : IO AtLaunch := do
  let env ← themeEnv
  let f? := pathIn env (← ConfigDir.dir)
  let t? ← match f? with
    | some f => readText? f
    | none => pure none
  return atLaunchOf env f? t?

end Ideil.Project.ThemeFile
