/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App
import Ideil.Core.Hex
import Ideil.Core.KeyValue
import Ideil.Core.Num
import Ideil.Core.Text
import Ideil.Core.Url
import IdeilGui.Stub
import IdeilGui.Palette
import Ideil.Project.Setup
import Ideil.Project.Config
import Ideil.Project.ScratchFile
import Ideil.Project.ThemeFile
import Ideil.Project.BlueprintCache
import Ideil.Project.Tree
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import Ideil.UI.Panel

/-!
# Shared helper tests

The shared helpers (`Ideil/Core/Hex`, …) and, for every cluster merged into one home, the edge
cases where the old copies differed or could have differed, pinned through the callers' public
functions before the merge, so a later change that alters a caller's output fails here. Run from
`LeanTests/Gui.lean`'s `main` (`lake exe ideil-gui-test --all`).
-/

namespace SharedHelpers

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check withTempDir)

/-! ## Hex digits and colour text -/

private def hexTests (check : Check) : IO Unit := do
  -- upper case: theme files, the colour picker, the GUI palette log, percent-encoding
  check "hex: colour picker #RRGGBB upper case" (ColorPicker.hexOf (0xab, 0x0c, 0xff) == "#AB0CFF")
      ""
  check "hex: colour picker parses either case, with or without #"
    (ColorPicker.parseHex "aB0cFf" == some (0xab, 0x0c, 0xff) && ColorPicker.parseHex "#AB0CFF" ==
        some (0xab, 0x0c, 0xff) &&
     ColorPicker.parseHex "#AB0CF" == none && ColorPicker.parseHex "#AB0CFG" == none) ""
  check "hex: colour picker digit test"
      (ColorPicker.isHexDigit 'f' && ColorPicker.isHexDigit 'F' && !ColorPicker.isHexDigit 'g') ""
  check "hex: theme colorStr upper case" (ThemeSpec.colorStr (.rgb 0xab 0x0c 0xff) == "#AB0CFF") ""
  check "hex: theme parseColor? either case"
    (ThemeSpec.parseColor? "#ab0cFF" == some (.rgb 0xab 0x0c 0xff) &&
        ThemeSpec.parseColor? "#ab0cFG" == none) ""
  check "hex: theme hexBytes? 6 and 8 digits"
    (ThemeSpec.hexBytes? "#ab0cFF" == some #[0xab, 0x0c, 0xff] && ThemeSpec.hexBytes? "#01020304" ==
        some #[1, 2, 3, 4] &&
     ThemeSpec.hexBytes? "#0102030" == none && ThemeSpec.hexBytes? "ab0cff" == none) ""
  check "hex: palette log #RRGGBB upper case" (IdeilGui.Palette.hexOf 0xAB0CFF80 == "#AB0CFF") ""
  check "hex: percent-encoding upper case"
      (Ideil.Project.Serve.encodeSegment "a b/é" == "a%20b%2F%C3%A9") ""
  -- lower case, zero-padded: cache keys and the stub log (compared byte-wise, name files)
  check "hex: hexLower (TexMath's mask keys) lower case, 16 digits"
    (Ideil.Core.Hex.hexLower 0xAB 16 == "00000000000000ab") ""
  check "hex: BlueprintCache.hex lower case, 16 digits"
    (Ideil.Project.BlueprintCache.hex 0xFEDCBA9876543210 == "fedcba9876543210" &&
     Ideil.Project.BlueprintCache.hex 0 == "0000000000000000") ""
  check "hex: stub hex8 lower case, 8 digits" (IdeilGui.Stub.hex8 0xAB0CFF == "00ab0cff") ""
  -- parsers
  check "hex: Markdown &#x entities either case"
    (Markdown.decodeEntities "&#x41;&#X61;&#xe9;" == "Aaé" && Markdown.decodeEntities "&#xZ1;" ==
        "&#xZ1;") ""
  check "hex: percent-decoding either case"
    (Url.percentDecode "%41%c3%A9" == some "Aé" && Url.percentDecode "%4" == none &&
     Url.percentDecode "%zz" == none) ""
  let rx (src line : String) : Array (Nat × Nat) :=
    match Regex.compile src true with | .ok r => (r.findAll line).1 | .error _ => #[]
  check "hex: regex \\x and \\u escapes either case"
    (rx "\\x41\\x6a" "zAj" == #[(1, 3)] && rx "\\u00E9" "é" == #[(0, 1)] && rx "\\u{1F600}" "😀" ==
        #[(0, 1)]) ""
  -- the shared module itself
  check "hex: Core.Hex.hexVal? digits and letters"
    ((("09afAFgG/:@`".toList).map Hex.hexVal?) ==
      [some 0, some 9, some 10, some 15, some 10, some 15, none, none, none, none, none, none]) ""
  check "hex: Core.Hex.hexByteUpper takes the byte modulo 256"
    (Hex.hexByteUpper 0 == "00" && Hex.hexByteUpper 255 == "FF" && Hex.hexByteUpper 0x1A0 == "A0")
        ""
  check "hex: Core.Hex.hexLower pads, never cuts"
    (Hex.hexLower 0xab 4 == "00ab" && Hex.hexLower 0xabc 2 == "abc" && Hex.hexLower 0 0 == "0") ""
  check "hex: Core.Hex.rgbHexUpper prints an upper-case colour"
      (Hex.rgbHexUpper 1 0xab 255 == "#01ABFF") ""

/-! ## `key = value` files and clamping -/

private def kvTests (check : Check) : IO Unit := do
  -- UIConfig refuses a value with `=`; the session and theme files split at the first `=`
  let c := UIConfig.ofText "sidebarWidth = 33 = 4\ninfoWidth=41\n"
  check "kv: UIConfig ignores a line with two ="
      (c.sidebarWidth == ({} : UIConfig).sidebarWidth && c.infoWidth == 41) s!"{c.sidebarWidth}"
  let ss := Session.ofText "version = 1\nroot = /a=b\ntab = /a=b/x.lean\t3\t4\t5\n"
  check "kv: session keeps = in values"
      ((ss.map (·.root)) == some "/a=b" && (ss.map (·.tabs.size)) == some 1 &&
    (ss.bind (·.tabs[0]?.map (·.path))) == some "/a=b/x.lean") ""
  let th := ThemeSpec.ofText "name = a = b\n"
  check "kv: theme keeps = in the name" (th.name == "a = b") th.name
  -- the BOM, comments, booleans
  let c2 := UIConfig.ofText "\uFEFFsidebar = true\n# chrome = off\ninfoview = 0\nchrome = maybe\n"
  check "kv: UIConfig BOM, comment, true/0, bad bool"
      (c2.sidebar == some true && c2.infoview == some false && c2.chrome == none) ""
  let ss2 := Session.ofText "\uFEFFversion = 1\nroot = /r\npanelVisible = 1\nsidebar = off\n"
  check "kv: session BOM and booleans"
      ((ss2.map (·.panelVisible)) == some true && (ss2.bind (·.sidebar)) == some false) ""
  check "key-value: booleans are written as on and off"
      ((UIConfig.toText { sidebar := some true, infoview := some false }).splitOn "\n" |>.any
        (· == "infoview = off")) ""
  -- clamping the panes read from the file
  let cl := UIConfig.clamp { sidebarWidth := 5, infoWidth := 1000, panelRows := some 0 }
  check "num: UIConfig.clamp to the ranges"
      (cl.sidebarWidth == UIConfig.sidebarRange.1 && cl.infoWidth == UIConfig.infoRange.2 &&
    cl.panelRows == some UIConfig.panelRange.1) s!"{cl.sidebarWidth} {cl.infoWidth} {cl.panelRows}"
  -- the shared modules
  check "kv: splitKV? first = or exactly one"
    (KeyValue.splitKV? " a = b = c " == some ("a", "b = c") &&
        KeyValue.splitKV? "a=b=c" (eqInValue := false) == none &&
     KeyValue.splitKV? "a = b" (eqInValue := false) == some ("a", "b") && KeyValue.splitKV? "ab" ==
     none &&
     KeyValue.splitKV? "=" == some ("", "")) ""
  check "key-value: render and lines are inverse"
      (KeyValue.render #["a", "b"] == "a\nb\n" && KeyValue.lines "a\nb\n" == #["a", "b", ""]) ""
  check "num: clampTo, also on an empty range"
      (clampTo (2, 5) 1 == 2 && clampTo (2, 5) 9 == 5 && clampTo (2, 5) 3 == 3 &&
    clampTo (5, 2) 3 == 5) ""

/-! ## Text: the two ellipsize rules -/

private def textTests (check : Check) : IO Unit := do
  -- cells: one cell is kept for `…`, so width 1 is `…` alone; width 0 is empty
  let e := Ideil.UI.ellipsize
  check "text: cell ellipsize at 0, 1, 2, exact fit"
    (e "abc" 0 == "" && e "abc" 1 == "…" && e "abc" 2 == "a…" && e "abc" 3 == "abc" && e "" 0 == "")
        ""
  check "text: cell ellipsize with wide characters"
    (e "漢字" 1 == "…" && e "漢字" 2 == "…" && e "漢字" 3 == "漢…" && e "漢字" 4 == "漢字") ""
  -- points: the real advance of `…` is reserved; nothing but `…` fits -> empty when no room is left
  let m : UiMetrics := {}
  let u (s : String) (w : Nat) := m.ellipsize 10 400 s w  -- 10 pt: 5.5 pt a character, `…` too
  check "text: point ellipsize at 0, under …, just over …, one char, fit"
    (u "abc" 0 == "" && u "abc" 5 == "" && u "abc" 6 == "…" && u "abc" 11 == "a…" && u "abc" 17 ==
        "abc") ""
  -- the shared module
  check "text: spaces, padRight, padLeft (never cut)"
    (Text.spaces 3 == "   " && Text.spaces 0 == "" && Text.padRight "ab" 4 == "ab  " &&
        Text.padRight "abcde" 4 == "abcde" &&
     Text.padLeft "7" 3 == "  7" && Text.padLeft "1234" 3 == "1234" && Text.padRight "é" 2 == "é ")
     ""
  check "text: takeWithin takes characters up to a width"
      (Text.takeWithin (fun _ => 2) "abc".toList 5 == ['a', 'b'] &&
        Text.takeWithin (fun _ => 2) "abc".toList 1 == []) ""
  check "text: plural regular and irregular"
    (Text.plural 1 "goal" == "1 goal" && Text.plural 0 "goal" == "0 goals" &&
        Text.plural 2 "match" "matches" == "2 matches") ""
  check "text: leadingSpaces counts spaces, not tabs"
      (Text.leadingSpaces "  \tx" == 2 && Text.leadingSpaces "" == 0) ""
  check "text: oneLine joins lines with spaces" (Text.oneLine "a\nb\n" == "a b ") ""

/-! ## Identifier predicates and the word under the cursor -/

private def identTests (check : Check) : IO Unit := do
  -- three different predicates on purpose (whole-word find keeps `isIdentChar`)
  check "ident: Latin-1 letters: lexer yes, whole-word find no, word motions yes"
    (Ideil.Lang.Lex.isIdRest 'é' && !isIdentChar 'é' && Buffer.isWordChar 'é') ""
  check "ident: λ is no identifier character anywhere"
    (!Ideil.Lang.Lex.isIdRest 'λ' && !isIdentChar 'λ' && !Buffer.isWordChar 'λ') ""
  check "ident: ≔ only for word motions"
      (!Ideil.Lang.Lex.isIdRest '≔' && !isIdentChar '≔' && Buffer.isWordChar '≔') ""
  check "ident: subscripts for find and the lexer" (Ideil.Lang.Lex.isIdRest '₁' && isIdentChar '₁')
      ""
  check "ident: the scanners' ASCII rule"
      (Ideil.Lang.ScanUtil.isAsciiIdRest 'a' && !Ideil.Lang.ScanUtil.isAsciiIdRest 'é' &&
    !Ideil.Lang.ScanUtil.isAsciiIdRest '\'') ""
  -- the word Docs / Go to Definition look up
  let s := State.ofDoc { buf := Buffer.ofString "  foo_bar 12x é≔b (x)\n-- cmt x" }
  let w (c : Nat) := RunDocs.wordAt s ⟨0, c⟩
  check "ident: docs word at a name, a number, non-ASCII, a symbol"
    (w 3 == "foo_bar" && w 8 == "foo_bar" && w 9 == "" && w 10 == "" && w 14 == "é≔b" && w 18 ==
        "" && w 19 == "x") s!"{w 9} {w 14}"
  let ia (l c : Nat) := s.identAt ⟨l, c⟩
  check "ident: Go to Definition identifier, not in a comment"
    (ia 0 3 && !ia 0 10 && ia 0 14 && !ia 0 18 && !ia 1 3) ""

/-! ## Path helpers: the two normalisations and the two `relTo`s -/

private def pathTests (check : Check) : IO Unit := do
  let ft (p : String) : String := (Path.normPath p).toString
  let st (p : String) : String := (Path.normPathRooted p).toString
  -- the tree's rule is textual: a leading `..` survives, `""` is `.`
  check "path: tree normPath on relative paths and \"\""
    (ft "../a" == "../a" && ft "a/../../b" == "../b" && ft "" == "." && ft "./" == "." &&
        ft "a/./b/" == "a/b") ""
  check "path: tree normPath on absolute paths"
    (ft "/a/./b/../c/" == "/a/c" && ft "/" == "/" && ft "//a" == "/a" && ft "/a/../.." == "/..")
        (ft "/a/../..")
  -- the setup rule clamps at the root, drops a leading `..`, `""` is `/`
  check "path: setup normPath on relative paths and \"\""
    (st "../a" == "a" && st "a/../../b" == "b" && st "" == "/") s!"{st "../a"} {st ""}"
  check "path: setup normPath on absolute paths"
    (st "/a/./b/../c/" == "/a/c" && st "/" == "/" && st "//a" == "/a" && st "/a/../.." == "/")
        (st "/a/../..")
  check "path: setup isUnder is inclusive and normalised"
    (Path.isUnder "/r" "/r" && Path.isUnder "/r/./x/../y" "/r/" && !Path.isUnder "/rx" "/r") ""
  -- relTo: the tree's returns `p` outside and `""` at the root (written with a slash); git's `none`
  check "path: relToOr makes a tree path relative to the root"
    (Path.relToOr "/w/x/y" "/w" == "x/y" && Path.relToOr "/w/x" "/w/" == "x" &&
        Path.relToOr "/v/y" "/w" == "/v/y" &&
     Path.relToOr "/w" "/w" == "/w" && Path.relToOr "/w/" "/w" == "" && Path.relToOr "/wx/a" "/w" ==
     "/wx/a") ""
  check "path: relTo? makes a git path relative to the root"
    (Path.relTo? "/r/a" "/r" == some "a" && Path.relTo? "/r/a" "/r/" == some "a" &&
        Path.relTo? "/r" "/r" == none &&
     Path.relTo? "/r/" "/r" == none && Path.relTo? "/rx/a" "/r" == none) ""
  -- absOf: relative against cwd, then the tree's normalisation
  check "path: absOf makes a path absolute and normal"
      ((Path.absOf "a/../b" "/c").toString == "/c/b" && (Path.absOf "a" "").toString == "a" &&
    (Path.absOf "/x/./y" "/c").toString == "/x/y") ""

/-! ## Settings files: the path rules per file and the writes -/

open Ideil.Project in
private def settingsTests (check : Check) : IO Unit := do
  let h := some "/h"
  let s (p : Option System.FilePath) : String := (p.map (·.toString)).getD "none"
  -- `IDEIL_X=""` means the default path for config, scratch, session, theme
  check "settings: config path rule"
    (s (Config.pathFor none h) == "/h/.config/ideil-cad/config" && s (Config.pathFor (some "") h) ==
        "/h/.config/ideil-cad/config" &&
     s (Config.pathFor (some "off") h) == "none" && s (Config.pathFor (some "/x/c") h) == "/x/c" &&
     s (Config.pathFor none none) == "none" && s (Config.pathFor (some "/x/c") none) == "/x/c") ""
  check "settings: scratch path rule"
    (s (ScratchFile.pathFor none h) == "/h/.config/ideil-cad/scratch" &&
        s (ScratchFile.pathFor (some "") h) == "/h/.config/ideil-cad/scratch" &&
     s (ScratchFile.pathFor (some "off") h) == "none" && s (ScratchFile.pathFor (some "/x/s") h) ==
     "/x/s") ""
  check "settings: session dir rule"
    (s (Session.dirFor none h) == "/h/.config/ideil-cad/sessions" &&
        s (Session.dirFor (some "") h) == "/h/.config/ideil-cad/sessions" &&
     s (Session.dirFor (some "off") h) == "none" && s (Session.dirFor (some "/x/d") h) == "/x/d") ""
  check "settings: theme path rule (light / dark / \"\" mean the default file)"
    (s (ThemeFile.pathFor none h) == "/h/.config/ideil-cad/theme.conf" &&
        s (ThemeFile.pathFor (some "light") h) == "/h/.config/ideil-cad/theme.conf" &&
     s (ThemeFile.pathFor (some "dark") h) == "/h/.config/ideil-cad/theme.conf" &&
     s (ThemeFile.pathFor (some "") h) == "/h/.config/ideil-cad/theme.conf" &&
     s (ThemeFile.pathFor (some "off") h) == "none" && s (ThemeFile.pathFor (some "/x/t") h) ==
     "/x/t") ""
  check "settings: commands file beside the config file"
      (Config.commandsPathFor "/x/c" == "/x/commands") ""
  check "settings: blueprint cache dir rule"
    (s (BlueprintCache.dirFor none none h none true) == "/h/Library/Caches/ideil-cad/blueprint" &&
     s (BlueprintCache.dirFor (some "") (some "/x/config") h none true) == "/x/blueprint-cache" &&
     s (BlueprintCache.dirFor none (some "off") h none true) == "none" &&
     s (BlueprintCache.dirFor none none h (some "/xdg") false) == "/xdg/ideil-cad/blueprint" &&
     s (BlueprintCache.dirFor none none h (some "") false) == "/h/.cache/ideil-cad/blueprint") ""
  -- recent files and projects: an empty value is off
  check "settings: recent and projects path rule (empty is off)"
    (s (Tree.recentFileFor none h) == "/h/.config/ideil-cad/recent" &&
        s (Tree.recentFileFor (some "") h) == "none" &&
     s (Tree.recentFileFor (some "off") h) == "none" && s (Tree.recentFileFor (some "/x/r") h) ==
     "/x/r" &&
     s (Tree.projectsFileFor none h) == "/h/.config/ideil-cad/projects" &&
     s (Tree.projectsFileFor (some "") h) == "none" &&
     s (Tree.projectsFileFor (some "/x/r") h) == "/x/projects" &&
     s (Tree.projectsFileFor (some "off") h) == "none" &&
     s (Tree.recentFileFor none none) == "none") ""
  check "settings: ConfigDir.resolve picks the configuration folder"
      (s (ConfigDir.resolve (some "w") h "f" (defaultWords := ["w"])) == "/h/.config/ideil-cad/f" &&
    s (ConfigDir.resolve (some "") none "f") == "none") ""
  -- the session file names on disk must never change (existing users' sessions)
  check "settings: session file name is the unpadded hex of the root's hash"
    (Session.fileName "/w" == String.ofList (Nat.toDigits 16 ("/w" : String).hash.toNat)) ""
  -- writes: the text lands, nothing is left beside it, a symlinked file stays a symlink
  withTempDir fun dir => do
    let f := dir / "sub" / "scratch"
    let ok ← ScratchFile.saveTo f #["a", "b"]
    check "settings: scratch saveTo writes the file (parent created)"
        (ok && (← IO.FS.readFile f) == "a\nb\n") ""
    let ok2 ← ScratchFile.saveTo f #["c"]
    check "settings: scratch saveTo replaces it, nothing left beside it"
      (ok2 && (← IO.FS.readFile f) == "c\n" && (← dir.join "sub" |>.readDir).size == 1) ""
    let target := dir / "real-config"
    IO.FS.writeFile target "old"
    let link := dir / "link"
    discard <| IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
    let ok3 ← Session.saveTo link { root := "/w" }
    check "settings: a symlinked settings file is written through the link"
      (ok3 && ((← IO.FS.readFile target).splitOn "root = /w").length == 2 &&
          (← IO.Process.output { cmd := "test", args := #["-L", link.toString] }).exitCode == 0) ""

/-! ## Lean declaration heads: one table for Search, Sorries and the outline

The lines below are the heads that Search, Sorries and the outline must treat alike; the expected
values are the unified behaviour (`docs/design/lean-features.md`
lists the earlier tables). -/

private def declLines : Array String := #[
  "meta def foo := 1",                     -- 0: `meta` was a modifier only for the outline
  "local instance bar : C := ⟨⟩",          -- 1: `local` was missing in Search
  "coinductive Stream' (α : Type) where",  -- 2: `coinductive` was missing in Search and Sorries
  "irreducible_def baz : Nat := 1",        -- 3: `irreducible_def` was missing in the outline
  "class inductive Q : Prop",              -- 4: Search/Sorries named it `inductive`
  "instance (priority := 100) inst : C := ⟨⟩",  -- 5: Search none, Sorries `instance`
  "@[simp] private theorem t : True := trivial",  -- 6: unchanged
  "instance : Inhabited Nat := ⟨0⟩",       -- 7: unchanged (unnamed)
  "example : True := trivial",             -- 8: unchanged
  "open Nat in"]                           -- 9: unchanged (no declaration)

private def declTests (check : Check) : IO Unit := do
  let se := declLines.map Search.declaredName?
  check "decl: Search.declaredName? on the unified table"
    (se == #[some "foo", some "bar", some "Stream'", some "baz", some "Q", some "inst", some "t",
          none, none, none]) s!"{se}"
  let so := declLines.map Sorries.declName?
  check "decl: Sorries.declName? on the unified table"
    (so == #[some "foo", some "bar", some "Stream'", some "baz", some "Q", some "inst", some "t",
          some "instance", some "example", none]) s!"{so}"
  let ol := (Outline.leanSymbols declLines).map (·.name)
  check "decl: the outline on the unified table"
    (ol == #["foo", "bar", "Stream'", "baz", "Q", "inst", "t", "instance : Inhabited Nat ",
          "example"]) s!"{ol}"
  let h := Ideil.Lang.LeanDecl.head?
  check "decl: LeanDecl.head? attributes over words, priority in one word, universes, nothing"
    (h "@[simp, norm_cast] protected lemma Foo.qux.{u} {α : Type u} : True" ==
        some ("lemma", some "Foo.qux") &&
     h "instance (priority:=10) i : C" == some ("instance", some "i") && h "def" ==
     some ("def", none) &&
     h "  simp [foo]" == none && h "" == none && h "@[simp]" == none && h "theorem x(y : Nat)" ==
     some ("theorem", some "x")) ""

/-! ## The debounced-save rule -/

private def debounceTests (check : Check) : IO Unit := do
  let d (saved : Bool) (p : Option (Nat × Nat)) (cur now : Nat) (q : Bool := false) :=
    Ideil.UI.Debounce.decide saved p cur now 2000 q
  check "debounce: saved value: idle, or forget the pending one"
    (d true none 1 0 == .idle && d true (some (2, 0)) 1 0 == .clearPending &&
        d true none 1 0 (q := true) == .idle) ""
  check
      "debounce: a new value waits, an unchanged one saves after the delay, quitting saves at once"
    (d false none 1 5 == .wait (1, 5) && d false (some (1, 5)) 1 2004 == .idle &&
        d false (some (1, 5)) 1 2005 == .save &&
     d false (some (2, 5)) 1 3000 == .wait (1, 3000) && d false none 1 5 (q := true) == .save) ""

/-! ## The panel's tab ring -/

private def panelRingTests (check : Check) : IO Unit := do
  -- the old `nextPanelTab'` match, as a table of (tab, forward, expected)
  let old : Array (PanelTab × Bool × PanelTab) :=
      #[(.search, true, .audit), (.audit, true, .sorries),
    (.sorries, true, .scratch), (.scratch, true, .build), (.build, false, .scratch),
    (.scratch, false, .sorries),
    (.sorries, false, .audit), (.audit, false, .search), (.build, true, .problems),
    (.problems, true, .references),
    (.references, true, .terminal), (.terminal, true, .search), (.search, false, .terminal),
    (.problems, false, .build),
    (.references, false, .problems), (.terminal, false, .references)]
  check "panel ring: every step as the old match" (old.all fun (t, f, e) => t.step f == e) ""

/-! ## The Markdown preview's links are percent-decoded -/

private def linkTests (check : Check) : IO Unit := do
  let s := State.ofDoc { buf := Buffer.ofString "x" }
  let open1 (url : String) : Array Cmd := (s.followLink "/d/a.md" url).2
  check "%20, %23 and UTF-8 escapes in a relative link"
    (open1 "my%20notes.md" == #[.openFile "/d/my notes.md"] && open1 "b%23c.md#top" ==
        #[.openFile "/d/b#c.md"] &&
     open1 "caf%C3%A9.md" == #[.openFile "/d/café.md"] && open1 "/abs/x%2Fy.md" ==
     #[.openFile "/abs/x/y.md"]) s!"{repr (open1 "caf%C3%A9.md")}"
  check "a malformed escape is kept as written" (open1 "100%.md" == #[.openFile "/d/100%.md"])
      ""
  check "url: Core.Url.percentDecode decodes escapes and rejects bad ones"
      (Url.percentDecode "a%2b+c" == some "a++c" && Url.percentDecode "%C3" == none) ""

/-! ## Toggle Line Comment uses the file's comment syntax -/

private def toggleIn (path text : String) : State :=
  let s := State.ofDoc
      ({ buf := Buffer.ofString text, doc := { path := path } } : EditorDoc).withLang
  ((Ideil.UI.RunEdit.handle .toggleComment s).map (·.1)).getD s

private def commentTests (check : Check) : IO Unit := do
  check "Lean files unchanged: -- on, -- off"
    ((toggleIn "a.lean" "  x := 1").buf.lines == #["  -- x := 1"] &&
        (toggleIn "a.lean" "  -- x := 1").buf.lines == #["  x := 1"] &&
     (toggleIn "a.lean" "--x").buf.lines == #["x"]) s!"{(toggleIn "a.lean" "  x := 1").buf.lines}"
  check "TOML, YAML, shell and Python files get #"
    ((toggleIn "a.toml" "k = 1").buf.lines == #["# k = 1"] &&
        (toggleIn "a.toml" "# k = 1").buf.lines == #["k = 1"] &&
     (toggleIn "c.yaml" "  k: 1").buf.lines == #["  # k: 1"] &&
     (toggleIn "s.sh" "#echo").buf.lines == #["echo"] &&
     (toggleIn "p.py" "x = 1").buf.lines == #["# x = 1"])
     s!"{(toggleIn "a.toml" "k = 1").buf.lines}"
  let j := toggleIn "a.json" "{}"
  check "no line comment in JSON / Markdown / plain text: nothing written, a message"
    (j.buf.lines == #["{}"] && j.message ==
        "Toggle Line Comment: JSON files have no line comments" &&
     (toggleIn "r.md" "x").buf.lines == #["x"] && (toggleIn "n.txt" "x").buf.lines == #["x"])
     j.message
  check "Comment.isCommented with a prefix"
      (Ideil.Edit.Comment.isCommented "  # a" "#" && !Ideil.Edit.Comment.isCommented "  # a") ""

/-- Every check of this file, in order (called by `ideil-gui-test`). -/
def run (check : Check) : IO Unit := do
  hexTests check
  kvTests check
  textTests check
  identTests check
  pathTests check
  settingsTests check
  declTests check
  debounceTests check
  panelRingTests check
  linkTests check
  commentTests check

end SharedHelpers
