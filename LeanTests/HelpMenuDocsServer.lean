/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Menu
import IdeilGui.Script
import Ideil.Project.Serve
import Ideil.Project.Docs
import LeanTests.WebTabs
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.TempDir
import Ideil.UI.Panel

/-!
# Help menu and the documentation server

Run from `LeanTests/Gui.lean`'s `main`:

1. `Project.Serve` with keys: two sites at once (the manual and a blueprint), a second key does not
   stop the first, the same key and root reuse the server, the same key with another root replaces
   it, `stop key` and `stopAll`;
2. `Project.Docs`: the candidate directories next to an executable (bundle, source tree), a
   directory counts with an `index.html` only, the messages;
3. the reducer: Help: Documentation asks for `serveDocs`; the answer opens a web tab on the URL
   (GUI; a second answer reuses it, a served blueprint keeps its URL) or the viewer (terminal); no
   manual → the reason as the message; Help: About IDEiL; Key Reference under its Help name;
4. Help: Proved Properties opens the chapter's first page directly (with and without the books) as
   an ordinary page of the manual (the web tab's toolbar shows its own buttons only, no mark, on
   the chapter's pages and the manual's), and the server serves only the pages of the
   release-written folder, each with the strict policy, in any letter case, and refuses every
   other file there;
5. the menus: `Help` in the shared tree (Documentation, Proved Properties, Library, Key Reference,
   —, Verify This Build, About IDEiL;
   Key Reference is not in View), the macOS bar ends `Window, Help`, the Help ids run their
   commands, About IDEiL there is the native About panel; the palette lists the commands; the
   mouse script `tests/gui/help_mouse.txt` is mouse-only and uses the Help menu.
-/

namespace HelpMenuDocsServer

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check cmd evs withTempDir)

private def tui : State :=
  { docs := #[{ buf := Buffer.ofString "a\n", doc := { path := "/w/f.lean" } }], cols :=
      100, rows := 24 }

open Ideil.Project.Serve in
private def serve (check : Check) : IO Unit := do
  let fx ← IO.FS.realPath WebTabs.fixture
  let other ← IO.FS.realPath (fx / "Chapter-One")
  let docs ← start other docsKey
  let bp ← start fx "/w/project"
  try
    check "serve: two keys, two servers, two ports" (docs.port != bp.port)
        s!"{docs.port} {bp.port}"
    let (c1, b1) ← WebTabs.curl #[docs.url]
    let (c2, b2) ← WebTabs.curl #[bp.url]
    check "serve: both answer at once (the manual's root, the blueprint's root)"
      (c1 == "200" && (b1.splitOn "CHAPTER ONE").length > 1 && c2 == "200" &&
        (b2.splitOn "Viewer FIXTURE BLUEPRINT").length > 1) s!"{c1} {c2}"
    let again ← start other docsKey
    check "serve: the same key and root reuse the running server" (again.port == docs.port) ""
    let bp2 ← start other "/w/project"
    let (c3, _) ← WebTabs.curl #[docs.url]
    check "serve: another root for a key replaces that key's server only (the docs still answer)"
      (bp2.root == other && c3 == "200" && (← bp.stopRef.get) && !(← docs.stopRef.get)) c3
    stop "/w/project"
    check "serve: stop key ends that server, the other keeps running"
      ((← get? "/w/project").isNone && (← get? docsKey).isSome) ""
    stopAll
    check "serve: stopAll ends every server" ((← get? docsKey).isNone && (← docs.stopRef.get)) ""
  finally
    stopAll

open Ideil.Project.Docs in
private def docsDir (check : Check) : IO Unit := do
  let c := candidates "/A/IDEiL-CAD.app/Contents/MacOS/IDEiL"
  check "docs: the bundle's resources first, then the source tree, then the installed app"
    (c.map (·.toString) == ["/A/IDEiL-CAD.app/Contents/MacOS/../Resources/docs/html-multi",
      "/A/IDEiL-CAD.app/Contents/MacOS/IDEiL-CAD.app/Contents/Resources/docs/html-multi",
      "/A/IDEiL-CAD.app/Contents/MacOS/../../../manual/_out/html-multi",
      "/Applications/IDEiL-CAD.app/Contents/Resources/docs/html-multi"]) s!"{c}"
  let t := candidates "/B/dist/ideil" (some "/Users/u")
  check "docs: the terminal ideil beside the bundle reads the app's manual; ~/Applications last"
    (t[1]?.map (·.toString) == some "/B/dist/IDEiL-CAD.app/Contents/Resources/docs/html-multi" &&
      t.getLast?.map (·.toString) ==
        some "/Users/u/Applications/IDEiL-CAD.app/Contents/Resources/docs/html-multi") s!"{t}"
  check "docs: never the manual of the installed IDEiL (another app's bundle name)"
    ((c ++ t).all fun p => (p.toString.splitOn "/IDEiL.app/").length == 1) s!"{c ++ t}"
  check "docs: a site directory has an index.html"
    ((← isSite WebTabs.fixture) && !(← isSite (WebTabs.fixture ++ "/Viewer"))) ""
  check "docs: the messages name the switch; not found says to install the app, not a script"
    ((Missing.off.message.splitOn "IDEIL_DOCS=off").length > 1 &&
      (Missing.notBuilt.message.splitOn "/Applications").length > 1 &&
      (Missing.notBuilt.message.splitOn "IDEIL_DOCS").length > 1 &&
      (Missing.notBuilt.message.splitOn "scripts/").length == 1) Missing.notBuilt.message

private def reducer (check : Check) : IO Unit := do
  let g := WebTabs.gui
  let (g1, c1) := cmd g .helpDocs
  check "Help: Documentation → serveDocs, a message" (c1.contains (.io .serveDocs) &&
    g1.message == "Opening the IDEiL documentation…") s!"{repr c1}"
  let url := "http://127.0.0.1:43000/"
  let (g2, _) := evs { g1 with site := { g1.site with url? := some "http://127.0.0.1:41234/" } }
    [.app (.docsServed (some url) "")]
  let tabs := g2.webTabs.filter (·.url == url)
  check "docsServed (GUI): a web tab on the manual, titled, the blueprint's URL kept"
    (tabs.size == 1 && g2.cur.kind.isWeb && g2.cur.doc.displayName == "IDEiL Documentation" &&
      g2.site.url? == some "http://127.0.0.1:41234/") s!"{g2.webTabs.map (·.url)}"
  let (g3, _) := evs g2 [.app (.docsServed (some url) "")]
  check "docsServed again: the same tab is reused" (g3.webTabs.size == g2.webTabs.size) ""
  let (g4, c4) := evs g [.app (.docsServed none "The documentation is turned off (IDEIL_DOCS=off)")]
  check "docsServed none: the reason, no tab"
      (g4.message.startsWith "The documentation is turned off" &&
    g4.webTabs.isEmpty && !c4.any (· matches .openUrl _ | .io (.viewerOpen _))) g4.message
  let (t1, tc) := evs tui [.app (.docsServed (some url) "")]
  check "docsServed (terminal): the standalone viewer, else the browser as the fallback"
    (tc.contains (.io (.viewerOpen url)) && t1.webTabs.isEmpty) s!"{repr tc}"
  let (a, _) := cmd g .helpAbout
  check "Help: About IDEiL → the product line and the version"
    ((a.message.splitOn "IDEiL").length > 1 && (a.message.splitOn Ideil.version).length > 1)
        a.message
  let (k, _) := cmd g .helpKeys
  check "Help: Key Reference (helpKeys = help) opens the key reference" (k.mode == .help &&
    Command.helpKeys == Command.help) ""
  check "titles; in the palette's list" (Command.helpDocs.title == "Help: Documentation" &&
    Command.helpAbout.title == "Help: About IDEiL" && Command.all.contains .helpDocs &&
    Command.all.contains .helpAbout && !Command.helpDocs.guiOnly) ""

/-- `curl -i` of `url`: the status code and the whole answer (headers and body). -/
private def curlHead (url : String) : IO (String × String) := do
  let c ← Ideil.Rt.IO.spawnUngated
    { cmd := "/usr/bin/curl", args := #["-s", "-i", "--path-as-is", "--max-time", "5", url],
      stderr := .null }
  let out ← match c.stdout? with | some f => f.readToEnd | none => pure .empty
  discard <| c.wait
  let t := Ideil.Rt.IO.decodeLossy out
  return (((t.splitOn " ").drop 1).headD "", t)

open Ideil.Project.Serve in
private def chapter (check : Check) : IO Unit := do
  -- the command: the chapter's first page, directly
  let g := WebTabs.gui
  let (g1, c1) := cmd g .helpProved
  check "Help: Proved Properties → serveDocs for the chapter's first page"
    (c1.contains (.io .serveDocs) &&
      g1.site.docsPage == RunHelp.inManual ++ RunHelp.provedPage) s!"{repr c1} {g1.site.docsPage}"
  let url := "http://127.0.0.1:43000/t/"
  let (g2, _) := evs g1 [.app (.docsServed (some url) "")]
  check "docsServed: the web tab opens on Proved-Properties/ itself (no other page first)"
    (g2.cur.kind.isWeb && g2.webTabs.any (·.url == url ++ "Proved-Properties/"))
    s!"{g2.webTabs.map (·.url)}"
  let (g3, _) := evs g1 [.app (.docsServed (some url) "" ["reference"])]
  check "docsServed with the books: the manual's mount, then the chapter"
    (g3.webTabs.any (·.url == url ++ RunHelp.manualPage ++ RunHelp.provedPage))
    s!"{g3.webTabs.map (·.url)}"
  let (g4, c4) := cmd g2 .helpProved
  check "Help: Proved Properties with the manual's tab open loads the chapter there"
    (!c4.contains (.io .serveDocs) && g4.webTabs.any (·.url == url ++ "Proved-Properties/")) ""
  -- the chapter is an ordinary page of the manual: the toolbar shows no mark of its own on it
  let px : PxGeom := { winW := 1440, winH := 900, cellW := 722, cellH := 1800, dpi := 200 }
  let shown (s : State) (u : String) : State :=
    match s.webTabs.find? (·.url.startsWith url) with
    | some w =>
      let s := { s.setWebTab { w with url := u, loading := false, failed := false, navTo := "" }
                 with pxGeom := some px, uiMetrics := { icons := true } }
      { s with cols := (PxFrame.gridFor s px).1, rows := (PxFrame.gridFor s px).2 }
    | none => s
  let plain := ["web:back", "web:forward", "web:reload", "web:url", "web:lean", "web:lean.off",
    "web:browser", "web:detach"]
  let noMark (s : State) : Bool :=
    (PxWeb.targets s).all (fun (t : String × PxRect) => plain.contains t.1) &&
      (PxWeb.groupOps s).all fun
        | .icon cp .. => cp != Codicon.cp "verified-filled" && cp != Codicon.cp "verified"
        | .text _ _ t .. => (t.splitOn "proof check").length == 1
        | _ => true
  let pages : List (State × String) := [(g2, url ++ "Proved-Properties/"),
    (g2, url ++ "Proved-Properties/G/#a"), (g2, url ++ "index.html"),
    (g3, url ++ RunHelp.manualPage ++ RunHelp.provedPage)]
  let names (p : State × String) : Array String := (PxWeb.targets (shown p.1 p.2)).map Prod.fst
  check "the chapter's pages and the manual's: the toolbar has its own buttons only, no mark"
    (pages.all fun p => noMark (shown p.1 p.2) && (names p).contains "web:reload")
    s!"{pages.map names}"
  check "the command is in the palette, in both UIs"
    (Command.helpProved.title == "Help: Proved Properties" && Command.all.contains .helpProved &&
      !Command.helpProved.guiOnly) ""
  check "chapterAnswer: index pages and the one style sheet only, below the folder"
    (chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties/chapter.css" == some true &&
      chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties/G/chapter.css" == some false &&
      chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties/other.css" == some false &&
      chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties/index.html" == some true &&
      chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties/G/index.html" == some true &&
      chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties/G/x.css" == some false &&
      chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties/G/s/index.html" == some false &&
      chapterAnswer ["/m/Proved-Properties"] "/m/Proved-Properties2/index.html" == none &&
      chapterAnswer ["/m/Proved-Properties"] "/m/index.html" == none) ""
  -- the server, on a manual with a release-written folder that also holds files of other kinds
  withTempDir fun tmp => do
    let root ← IO.FS.realPath tmp
    for (rel, body) in [("index.html", "ROOT"), ("other/index.html", "OTHER"),
        ("Proved-Properties/index.html", "FIRST"), ("Proved-Properties/G/index.html", "GROUP"),
        ("Proved-Properties/x.js", "SCRIPT"), ("Proved-Properties/chapter.css", "SHEET"),
        ("Proved-Properties/G/style.css", "STYLE"),
        ("Proved-Properties/G/sub/index.html", "DEEP")] do
      let f := root / rel
      if let some d := f.parent then IO.FS.createDirAll d
      IO.FS.writeFile f
        s!"<!DOCTYPE html><html><head><script>x()</script></head><body>{body}</body></html>"
    let srv ← listen root (strict := [Ideil.Project.Docs.provedDir root])
    -- the policy as written here, not read from `chapterPolicy`: a weaker policy there fails
    let strictHeader := "Content-Security-Policy: default-src 'none'; style-src 'self'; \
      base-uri 'none'; form-action 'none'; frame-ancestors 'none'"
    try
      let (a, ta) ← curlHead (srv.url ++ "Proved-Properties/")
      let (b, tb) ← curlHead (srv.url ++ "Proved-Properties/G/")
      let (c, tc) ← curlHead (srv.url ++ "proved-properties/g/")
      check "server: the chapter's pages are served with the strict policy (no script)"
        (a == "200" && (ta.splitOn "FIRST").length > 1 && (ta.splitOn strictHeader).length > 1 &&
          b == "200" && (tb.splitOn "GROUP").length > 1 && (tb.splitOn strictHeader).length > 1)
        s!"{a} {b}"
      check "server: another letter case reaches the same folder and gets the same policy"
        (c == "200" && (tc.splitOn strictHeader).length > 1) c
      let (k, tk) ← curlHead (srv.url ++ "Proved-Properties/chapter.css")
      check "server: the chapter's style sheet is served, with the strict policy"
        (k == "200" && (tk.splitOn strictHeader).length > 1 &&
          (tk.splitOn "text/css").length > 1) k
      let (d, _) ← curlHead (srv.url ++ "Proved-Properties/x.js")
      let (e, _) ← curlHead (srv.url ++ "Proved-Properties/G/style.css")
      let (f, _) ← curlHead (srv.url ++ "Proved-Properties/G/sub/")
      check "server: any other file of the folder is refused (403)"
        (d == "403" && e == "403" && f == "403") s!"{d} {e} {f}"
      let (o, to) ← curlHead (srv.url ++ "other/")
      check "server: a page outside the folder keeps the manual's own policy"
        (o == "200" && (to.splitOn "default-src 'self'").length > 1 &&
          (to.splitOn strictHeader).length == 1) o
    finally
      srv.stop
    -- the same manual reached through a symbolic link (in its own scratch folder; the link is
    -- removed first, so no clean-up follows it): the folder is compared by its real path
    withTempDir fun other => do
      let link := other / "linked-manual"
      discard <| IO.Process.output
        { cmd := "/bin/ln", args := #["-s", root.toString, link.toString] }
      try
        let srv2 ← listen link (strict := [Ideil.Project.Docs.provedDir link])
        try
          let (l, tl) ← curlHead (srv2.url ++ "Proved-Properties/")
          let (lx, _) ← curlHead (srv2.url ++ "Proved-Properties/x.js")
          check "server: a manual reached through a symbolic link: the chapter's strict policy"
            ((← link.isDir) && l == "200" && (tl.splitOn strictHeader).length > 1 && lx == "403")
            s!"{l} {lx}"
        finally
          srv2.stop
      finally
        try IO.FS.removeFile link catch _ => pure ()

private def menus (check : Check) : IO Unit := do
  let help := (MenuTree.entries "Help").map (·.title)
  check "tree: Help = Documentation, Proved Properties, Library, Key Reference, —, Verify This \
    Build, About IDEiL"
    (help == #["Documentation", "Proved Properties", "Library", "Key Reference", "",
      "Verify This Build", "About IDEiL"] &&
      MenuTree.names.back? ==
        some "Help") s!"{help}"
  check "tree: Key Reference left the View menu"
    (!(MenuTree.entries "View").any (·.cmd == some .help)) ""
  check "bar: … Terminal, Window, Help (macOS order)"
    ((Menu.menus.map (·.1)).toList.drop 8 == ["Terminal", "Window", "Help"])
        s!"{Menu.menus.map (·.1)}"
  let ids := Menu.flatWithMenu.zipIdx.filterMap fun ((m, e), i) =>
      if m == "Help" then some (e, i) else none
  let docsId := (ids.find? (·.1.title == "Documentation")).map (·.2)
  let provedId := (ids.find? (·.1.title == "Proved Properties")).map (·.2)
  let keysId := (ids.find? (·.1.title == "Key Reference")).map (·.2)
  let about := ids.find? (·.1.title == "About IDEiL")
  check "bar: the Help ids run Help: Documentation, Proved Properties and the key reference"
    ((docsId.bind Menu.eventOf) == some (.app (.command .helpDocs)) &&
      (provedId.bind Menu.eventOf) == some (.app (.command .helpProved)) &&
      (keysId.bind Menu.eventOf) == some (.app (.command .help))) s!"{docsId} {keysId}"
  check "bar: About IDEiL in Help is AppKit's About panel"
    ((about.map (·.1.native)) == some "orderFrontStandardAboutPanel:" &&
        (about.bind (·.1.cmd)).isNone) ""
  check "encode: the Help menu's lines" ((Menu.encode.filter (·.startsWith "Help\t")).size == 7)
      ""
  let tuiRows := (MenuTree.items false "Help").map (·.title)
  check "terminal ≡ menu: Help with its six commands"
      (tuiRows ==
        #["Documentation", "Proved Properties", "Library", "Key Reference", "Verify This Build",
          "About IDEiL"])
      s!"{tuiRows}"
  let script ← IO.FS.readFile "tests/gui/help_mouse.txt"
  let steps := (Script.parse script).toOption.getD #[]
  check "script: parses, mouse-only steps, Help ▸ Documentation and Key Reference"
    (steps.size ≥ 4 && (script.splitOn "\n").all (fun ln =>
      let w := (ln.trimAscii.toString.splitOn " ").head!
      w.isEmpty || w.startsWith "#" ||
      ["wait", "move", "mouse", "menu", "resize", "shot", "quit", "expect"].contains w) &&
      (script.splitOn "menu Help Documentation").length > 1 &&
      (script.splitOn "menu Help Key Reference").length > 1) ""

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  serve check
  docsDir check
  reducer check
  chapter check
  menus check

end HelpMenuDocsServer
