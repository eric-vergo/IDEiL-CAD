/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Library
import Ideil.UI.App.Commands
import LeanTests.TrustPrompt
import LeanTests.Support.Permits
import Ideil.UI.Panel

/-!
# The Library: the catalogue, the page, Get, Update and Remove

Run from `LeanTests/Gui.lean`'s `main` (`ideil-gui-test`):

1. **The catalogue** (`mac/library/catalogue.txt`, `Catalogue.parse`): it reads without a
   problem; Mathematics in Lean is the one item with Get; the bundled Language Reference is
   `included`, Theorem Proving in Lean a link until it is bundled; Functional
   Programming in Lean waits for its author; the games are links. No row but a `get`
   one offers **Get** in any state of the page (and
   `IdeilProofs.UI.Library.actions_get_only` proves it). The parser's rules: a `get` row
   without a licence or with a source that is not `https://` is a link, bad and repeated ids
   are dropped, unknown settings reported; Update's tag.
2. **Git's progress lines** (`Progress.parse`) and the fetch's arguments (`fetchGuards`,
   `fetchCmd`): only the source's protocol, no hooks, no submodules, links as plain files, the
   source and the ref after `--end-of-options`.
3. **The folder** (`Project.Library.dirFor`): `IDEIL_LIBRARY=<dir>|off`, `IDEIL_HOME`,
   `IDEIL_CONFIG`, the macOS cache folder; the test executables have none (`disabled`).
4. **The page** (the reducer): Help: Library opens the tab and asks for the scan; Get opens the
   licence dialog and sends nothing; **Cancel** there fetches nothing; **Accept and Get** asks for
   the download; its progress on the row; the end asks for the new folder's trust and the answer
   opens the trust prompt for exactly that folder, whose **Trust** records it and reads the
   Library again; Update and Remove ask first; Cancel; a link opens the browser; one download at
   a time; the keys and the mouse.
5. **What cannot be read** is said (`unreadable`): a catalogue that is not UTF-8 is an error of the
   scan, a record that is a link or too large a line of its own; neither reads as nothing.
6. **The shell** on a local `file://` repository (nothing from the network): Get at a tag, the
   record and the size; a pinned commit that does not match keeps nothing; a ref git does not
   know keeps nothing; a cancelled fetch keeps nothing; Update to the toolchain's tag replaces
   the folder, the old copy in the Trash and its trust record dropped; Remove; a `runGit` ended by
   Cancel ends what it started; `runJob` with the Library off refuses at once.
-/

namespace LeanTests.Library

open LeanTests.Support (Check withTempDir evs cmd hasJob keys)
open LeanTests.Support.Mouse (press)
open LeanTests.WorkspaceTrust (withMode)
open LeanTests.TrustPrompt (pressButton)
open Ideil.Core Ideil.Term Ideil.UI

/-- The shipped catalogue's items and problems. -/
def shipped : IO (Array LibraryItem × Array String) := do
  return Catalogue.parse (← IO.FS.readFile "mac/library/catalogue.txt")

/-- Views of every state an item can be in: not read, nothing downloaded, downloads off,
`it` downloaded, a download of `it` running, another download running. -/
def views (it : LibraryItem) (items : Array LibraryItem) : Array LibraryView :=
  let sc : LibraryScan := { items, dir := "/lib", lean := "4.36.0" }
  let inst : LibraryInstalled := { id := it.id, path := s!"/lib/{it.id}" }
  #[{}, { loaded := true, scan := sc }, { loaded := true, scan := { sc with dir := "" } },
    { loaded := true, scan := { sc with installed := #[inst] } },
    { loaded := true, scan := sc, busy? := some { id := it.id, op := .get } },
    { loaded := true, scan := sc, busy? := some { id := "other", op := .get } }]

/-- 1. The catalogue and the parser. -/
def catalogue (check : Check) : IO Unit := do
  let (items, errs) ← shipped
  check "catalogue: the shipped file reads without a problem" errs.isEmpty s!"{errs}"
  let kind (id : String) := (items.find? (·.id == id)).map (·.kind)
  check "catalogue: Mathematics in Lean is the one item with Get"
    ((items.filter (·.kind == .get)).map (·.id) == #["mil"]) s!"{items.map (·.id)}"
  check "catalogue: the Reference is included, the other books and the games are links"
    (kind "tpil" == some .link && kind "reference" == some .included &&
      kind "fpil" == some .link &&
      (items.filter (·.group == "Games")).all (·.kind == .link) &&
      (items.filter (·.group == "Games")).size ≥ 1) s!"{items.map fun i => (i.id, repr i.kind)}"
  check "catalogue: every item has a title, authors and a page; a downloaded or bundled one \
    its licence"
    (items.all fun i => !i.title.isEmpty && !i.authors.isEmpty && !i.page.isEmpty &&
      (i.kind == .link || !i.licence.isEmpty)) ""
  check "catalogue: nothing says official" (items.all fun i =>
    !(i.title ++ i.licenceNote).toLower.contains "official") ""
  -- a link-only item: its title, its authors and its link, and nothing about a licence
  let links := items.filter (·.kind == .link)
  check "catalogue: a link-only item records its title, authors and page and nothing else"
    (links.size ≥ 2 && links.all fun i =>
      { i with title := "", authors := "", page := "", group := "Books" } ==
        { id := i.id, kind := .link }) s!"{links.map (·.id)}"
  let lv : LibraryView := { loaded := true, scan := { items, dir := "/lib" } }
  let linkRows (i : LibraryItem) : Array String := (Library.rows lv).filterMap fun r =>
    match r with
    | .detail k t => if items[k]? == some i then some t else none
    | _ => none
  check "page: a link-only row shows the authors, the link and that it is a link"
    (links.all fun i => linkRows i ==
      #[i.authors, Library.shortUrl i.page, "A link: it opens in your browser"])
    s!"{links.map linkRows}"
  let loud : LibraryItem :=
    { id := "x", title := "X", authors := "A", kind := .link, page := "https://x.org/book/",
      licence := "MIT", licenceNote := "a remark", source := "https://x.org/x.git", size := "1 MB" }
  check "page: a link-only row shows no licence, size or remark, whatever its row holds"
    (Library.facts loud == "x.org/book" &&
      Library.status lv loud == "A link: it opens in your browser") (Library.facts loud)
  check "parse: `kind = waiting` and `note` are not settings"
    ((Catalogue.parse "[a]\ntitle = A\nkind = waiting\nnote = n\npage = https://x.org\n").2.size
      == 2) ""
  -- no row but a get row offers Get, in any state of the page
  let offenders := items.filter fun it =>
    it.kind != .get && (views it items).any fun v => (Library.actions v it).contains .get
  check "catalogue: no link-only or included row offers Get, in any state"
    offenders.isEmpty s!"{offenders.map (·.id)}"
  -- the same for every kind, whatever its other fields say
  let full : LibraryItem :=
    { id := "x", title := "X", licence := "MIT", page := "https://x.org",
      source := "https://x.org/x.git", updateTag := "v{lean}" }
  check "actions: only a get item has Get (every kind, every state)"
    ([LibraryKind.included, .link].all fun k =>
      (views { full with kind := k } #[{ full with kind := k }]).all fun v =>
        !(Library.actions v { full with kind := k }).contains .get) ""
  let mil := (items.find? (·.id == "mil")).getD default
  let vs := views mil items
  check "actions: Mathematics in Lean: Get; then Open Folder, Update, Remove; Cancel while busy"
    (Library.actions vs[1]! mil == #[.get, .openPage] &&
      Library.actions vs[2]! mil == #[.openPage] &&
      Library.actions vs[3]! mil == #[.openFolder, .update, .remove, .openPage] &&
      Library.actions vs[4]! mil == #[.cancel] && Library.actions vs[5]! mil == #[.get, .openPage])
    s!"{vs.map fun v => repr (Library.actions v mil)}"
  check "catalogue: Mathematics in Lean is pinned: Get fetches exactly its commit and checks it"
    (Ideil.Project.Library.commitOk mil.commit && mil.ref == mil.commit) s!"{mil.ref} {mil.commit}"
  check "catalogue: Mathematics in Lean says what Get does not download, with its size"
    (mil.needs.contains "Mathlib" && mil.needs.contains "GB" &&
      Library.needsRow mil == some s!"Needs {mil.needs}: not part of Get; Build (F7) in its \
        folder downloads it" &&
      Library.needsRow { mil with needs := "" } == none &&
      Library.needsLines { mil with needs := "" } == #[]) mil.needs
  -- the parser's rules
  let (p, e) := Catalogue.parse
    "# c\n[a]\ntitle = A\nkind = get\nsource = https://x/a.git\n\n[b]\ntitle = B\nkind = get\n\
      licence = MIT\nsource = http://x/b.git\n[c]\ntitle = C\nkind = get\nlicence = MIT\n\
      source = https://x/c.git\nref = --upload-pack=x\n[Bad id]\ntitle = Z\n[d]\ntitle = D\n\
      colour = blue\nkind = sometimes\n[d]\ntitle = D2\n[e]\ntitle = E\nkind = get\n\
      licence = MIT\nsource = https://x/e.git\nupdate-tag = v{lean}\n"
  check "parse: a get row without a licence, with an http source or a bad ref is a link"
    ((p.find? (·.id == "a")).map (·.kind) == some .link &&
      (p.find? (·.id == "b")).map (·.kind) == some .link &&
      (p.find? (·.id == "c")).map (·.kind) == some .link &&
      (p.find? (·.id == "e")).map (·.kind) == some .get) s!"{p.map fun i => (i.id, repr i.kind)}"
  check "parse: a bad id and a repeated id are dropped; unknown settings are reported"
    (p.map (·.id) == #["a", "b", "c", "d", "e"] &&
      ((p.find? (·.id == "d")).map (·.title)) == some "D" && e.size == 7) s!"{e}"
  let eItem := (p.find? (·.id == "e")).getD default
  check "update tag: {lean} is IDEiL's version; none without a tag"
    (Catalogue.updateRef? eItem "4.36.0" == some "v4.36.0" &&
      Catalogue.updateRef? { eItem with updateTag := "" } "4.36.0" == none &&
      Catalogue.updateRef? { eItem with updateTag := "-x{lean}" } "4.36.0" == none) ""

/-- 2. Git's progress lines and the fetch's arguments. -/
def gitSide (check : Check) : IO Unit := do
  check "progress: the last phase and percentage of a chunk"
    (Progress.parse "remote: Counting objects: 100% (3/3)\rReceiving objects:  45% (9/20)\r" ==
        some ("Receiving objects", 45) &&
      Progress.parse "Resolving deltas: 100% (2/2), done.\n" == some ("Resolving deltas", 100) &&
      Progress.parse "From file:///x\n * tag v1 -> FETCH_HEAD\n" == none &&
      Progress.parse "fatal: 50% sure: no" == none) ""
  let g := Ideil.Project.Library.fetchGuards "https://github.com/a/b.git"
  let gf := Ideil.Project.Library.fetchGuards "file:///tmp/x"
  check "fetch guards: only the source's protocol, no hooks, no submodules, links as files"
    (g.contains "protocol.allow=never" && g.contains "protocol.https.allow=always" &&
      !g.contains "protocol.file.allow=always" && gf.contains "protocol.file.allow=always" &&
      !gf.contains "protocol.https.allow=always" && g.contains "core.hooksPath=/dev/null" &&
      g.contains "core.symlinks=false" && g.contains "submodule.recurse=false") s!"{g}"
  let f := Ideil.Project.Library.fetchCmd "https://x/a.git" ""
  check "fetch: shallow, the source and the ref after --end-of-options (HEAD when empty)"
    (f.extract (f.size - 3) f.size == #["--end-of-options", "https://x/a.git", "HEAD"] &&
      f.contains "--depth" && f.contains "--no-recurse-submodules" &&
      (Ideil.Project.Library.fetchCmd "https://x/a.git" "v1").back? == some "v1") s!"{f}"

/-- 3. Where the Library's folder is. -/
def folder (check : Check) : IO Unit := do
  let d := Ideil.Project.Library.dirFor
  check "dirFor: IDEIL_LIBRARY=<dir> / off"
    (d (some "/x/lib") none (some "/h") none true == some "/x/lib" &&
      d (some "off") none (some "/h") none true == none) ""
  check "dirFor: IDEIL_HOME, IDEIL_CONFIG, the macOS cache folder"
    (Ideil.Project.Library.dirFor none none (some "/h") none true (some "/ih") ==
        some "/ih/library" &&
      d none (some "/c/config") (some "/h") none true == some "/c/library" &&
      d none (some "off") (some "/h") none true == none &&
      d none none (some "/h") none true == some "/h/Library/Caches/ideil-cad/library") ""
  check "dir: the test executables have no Library folder"
    ((← Ideil.Project.Library.dir).isNone) ""

/-- A loaded Library state with `items` (`dir`: the Library folder, empty: downloads off). -/
def page (items : Array LibraryItem) (dir : String := "/lib")
    (installed : Array LibraryInstalled := #[]) : State × Array Cmd :=
  let s : State := { docs := #[{}], cols := 140, rows := 60 }
  let (s, c1) := cmd s .libraryOpen
  let (s, c2) := evs s [.app (.libraryScanned
    { items, dir, lean := "4.36.0", installed, books := #["reference"] })]
  (s, c1 ++ c2)

/-- 4. The page in the reducer. -/
def reducer (check : Check) : IO Unit := do
  let (items, _) ← shipped
  let mil := (items.find? (·.id == "mil")).getD default
  let milIdx := (items.findIdx? (·.id == "mil")).getD 0
  let (s, cs) := page items
  check "open: the Library tab, active, and the scan asked for"
    (s.cur.kind == .library && s.cur.tabName == "Library" && hasJob cs (· == .libraryScan) &&
      s.library.loaded) s!"{repr cs}"
  let scr := LeanTests.Support.frame s
  let text := (List.range s.rows).map scr.rowText
  check "page: the heading, Mathematics in Lean with Get, the included books, the games"
    (text.any (·.contains Library.heading) && text.any (·.contains "Mathematics in Lean") &&
      text.any (·.contains " Get ") && text.any (·.contains "Included with IDEiL") &&
      text.any (·.contains "Natural Number Game")) s!"{text}"
  check "page: Mathematics in Lean's row says what Get does not download"
    (text.any (·.contains "Needs Lean v4.34.0 and Mathlib")) s!"{text}"
  -- Get: the licence dialog, nothing sent
  let s := s.librarySelect milIdx 0
  let (g, cs) := keys s [.enter]
  check "Get: the licence dialog with the licence, the source, the size; nothing sent"
    (g.dialog?.any (fun d => d.title == "Get Mathematics in Lean?" &&
        d.body.any (·.contains "Licence: Apache-2.0") && d.sel == 1 &&
        d.body.any (·.contains "github.com/leanprover-community/mathematics_in_lean")) &&
      !hasJob cs (· matches .libraryFetch ..)) s!"{repr g.dialog?}"
  check "Get: the dialog says, before Accept, what Get does not download and what does"
    (g.dialog?.any fun d => d.body.any (·.contains s!"Its Lean files need {mil.needs}.") &&
      d.body.any (·.contains "Get does not download that: Build (F7)")) s!"{repr g.dialog?}"
  -- a refused licence fetches nothing
  let (r, cs) := pressButton g "Cancel"
  let (r2, cs2) := keys g [.esc]
  check "Get, Cancel (mouse or Esc): no download, nothing running"
    (r.overlay.isNone && !hasJob cs (· matches .libraryFetch ..) && r.library.busy?.isNone &&
      r2.overlay.isNone && !hasJob cs2 (· matches .libraryFetch ..)) s!"{repr cs}"
  let (a, cs) := pressButton g "Accept and Get"
  check "Get, Accept and Get: the download of the pinned revision, running"
    (hasJob cs (· == .libraryFetch mil mil.ref false) &&
      (a.library.busy?.map (·.id)) == some "mil") s!"{repr cs}"
  -- one at a time
  let (a2, cs2) := keys a [.enter]
  check "busy: the row's button is Cancel, which asks the shell to cancel"
    (hasJob cs2 (· == .libraryCancel "mil") && a2.overlay.isNone) s!"{repr cs2}"
  let (p, _) := evs a [.app (.libraryProgress "mil" "Receiving objects" 45)]
  let ptext := (List.range p.rows).map (LeanTests.Support.frame p).rowText
  check "progress: on the item's row"
    (ptext.any (·.contains "Getting: Receiving objects 45%")) s!"{ptext}"
  -- the end: the trust of the new folder, then the prompt for exactly it
  let inst : LibraryInstalled :=
    { id := "mil", path := "/lib/mil", commit := "abcdef0123", bytes := 64000000,
      trust := .restricted }
  let (d, cs) := evs a [.app (.libraryDone "mil" .get true "Got Mathematics in Lean" inst)]
  check "done: the row shows the download; its trust is asked for"
    (d.library.busy?.isNone && (d.library.installed? "mil").isSome &&
      hasJob cs (· == .checkTrust "/lib/mil" false) && d.library.trustAsk == "/lib/mil")
    s!"{repr cs}"
  let subj := LeanTests.TrustPrompt.lakeSubject "/lib/mil"
  let (t, _) := evs d [.app (.trustChecked { path := "/lib/mil", subjects := #[subj] })]
  check "trust: the prompt for the new folder, its subject named, Stay restricted selected"
    (t.dialog?.any (fun dl => dl.title == TrustPrompt.title && dl.sel == 1 &&
        dl.body.any (·.contains "/lib/mil") &&
        dl.body.any (·.contains "Mathematics in Lean is in the Library")) &&
      t.trust.prompting.map (·.path) == #["/lib/mil"] && t.library.trustAsk.isEmpty)
    s!"{repr t.dialog?}"
  let (st, cs) := pressButton t "Stay restricted"
  check "trust, Stay restricted: nothing recorded" (st.overlay.isNone &&
    !hasJob cs (· matches .grantTrust ..)) s!"{repr cs}"
  let (tr, cs) := pressButton t "Trust"
  let (tg, cs2) := evs tr [.app (.trustGranted #["/lib/mil"] true)]
  check "trust, Trust: exactly the new folder recorded; the Library read again"
    (hasJob cs (· == .grantTrust #["/lib/mil"]) && hasJob cs2 (· == .libraryScan) &&
      tg.overlay.isNone) s!"{repr cs} {repr cs2}"
  let (o, _) := evs d [.app (.trustChecked { path := "/elsewhere", subjects := #[subj] })]
  check "trust: another check's answer is not the Library's" o.dialog?.isNone ""
  -- downloaded: Open Folder, Update, Remove
  let (i, _) := page items (installed := #[{ inst with trust := .trusted }])
  let i := i.librarySelect milIdx 0
  let (w, cs) := keys i [.enter]
  check "Open Folder: the download becomes the workspace"
    (w.tree.root.toString == "/lib/mil") s!"{w.tree.root} {repr cs}"
  let (u, _) := keys i [.right, .enter]
  let (u2, cs) := pressButton u "Update"
  check "Update: asks first; then the toolchain's tag into a fresh copy"
    (u.dialog?.any (·.title == "Update Mathematics in Lean?") &&
      hasJob cs (· == .libraryFetch mil "v4.36.0" true) &&
      (u2.library.busy?.map (·.op)) == some .update) s!"{repr cs}"
  -- the dialogs say what happens to the copy: the Trash, or deleted for good without one
  let body (s : State) := (s.dialog?.map (·.body)).getD #[]
  let (ut, _) := keys { i with trashOn := true } [.right, .enter]
  check "Library Update, no Trash: the dialog says the current copy is deleted for good"
    ((body u).any (·.contains "is then permanently deleted") &&
      (body u).any (·.contains "irreversible") && !(body u).any (·.contains "Trash") &&
      u.dialog?.any (·.sel == 1)) s!"{body u}"
  check "Library Update, with a Trash: the dialog says the copy goes there and can be restored"
    ((body ut).any (·.contains "goes to the Trash; you can restore it") &&
      !(body ut).any (·.contains "permanently") && ut.dialog?.any (·.sel == 1)) s!"{body ut}"
  -- a file of the book open with unsaved changes (and one saved, and one of another folder): the
  -- dialog names the one, as the Explorer's delete question does
  let tab (p : String) (dirty : Bool) : EditorDoc :=
    { buf := Buffer.ofString "x\n", doc := { path := p, dirty, existed := true } }
  let id := { i with trashOn := true, docs := i.docs ++ #[tab "/lib/mil/C01.lean" true,
    tab "/lib/mil/C02.lean" false, tab "/lib/milk/C03.lean" true] }
  let (ud, _) := keys id [.right, .enter]
  check "Library Update: the open tabs of the book with unsaved changes are named"
    ((body ud).any
        (·.startsWith "Unsaved changes in C01.lean: the tab keeps them, and Save asks") &&
      !(body ud).any (·.contains "C02.lean") && !(body ud).any (·.contains "C03.lean") &&
      !(body ut).any (·.startsWith "Unsaved changes")) s!"{body ud}"
  check "Library Update: four such tabs, three named and a count"
    (Library.dirtyLine #["a", "b", "c", "d"] ==
      some "Unsaved changes in a, b, c and 1 more: the tabs keep them, and Save asks before it \
        writes over the new copy." && Library.dirtyLine #[] == none) ""
  let (rd, _) := keys id [.right, .right, .enter]
  check "Library Remove: the open tabs of the book with unsaved changes are named, as Update does"
    ((body rd).any
        (·.startsWith "Unsaved changes in C01.lean: the tab keeps them, but its file goes with") &&
      !(body rd).any (·.contains "C02.lean") && !(body rd).any (·.contains "C03.lean") &&
      Library.dirtyLine #["a", "b"] true ==
        some "Unsaved changes in a, b: the tabs keep them, but their files go with the folder.")
    s!"{body rd}"
  let (rmt, _) := keys { i with trashOn := true } [.right, .right, .enter]
  check "Library Remove: no line about unsaved changes when no tab of the book has any"
    (!(body rmt).any (·.startsWith "Unsaved changes")) s!"{body rmt}"
  let (rmt2, cs) := pressButton rmt "Move to Trash"
  let (rmt3, _) := evs rmt2 [.app (.libraryDone "mil" .remove true "moved to the Trash")]
  check "Remove: asks first; the folder to the Trash; the row is Get again"
    (rmt.dialog?.any (·.title == "Remove Mathematics in Lean?") &&
      hasJob cs (· == .libraryRemove "mil" "/lib/mil") &&
      (rmt3.library.installed? "mil").isNone &&
      rmt3.message == "Removed Mathematics in Lean from the Library (moved to the Trash)")
    s!"{repr cs} {rmt3.message}"
  let (rm, _) := keys i [.right, .right, .enter]
  let (rm2, cs) := pressButton rm "Delete"
  let (rm3, _) := evs rm2 [.app (.libraryDone "mil" .remove true "deleted")]
  check "Library Remove, no Trash: Delete asks first; the folder deleted; the row is Get again"
    (rm.dialog?.any (·.title == "Remove Mathematics in Lean?") &&
      hasJob cs (· == .libraryRemove "mil" "/lib/mil") && (rm3.library.installed? "mil").isNone &&
      rm3.message == "Removed Mathematics in Lean from the Library (deleted)")
    s!"{repr cs} {rm3.message}"
  check "Library Remove, no Trash: VS Code's permanent delete, irreversible, Cancel selected"
    ((rm.dialog?.map (·.buttons.map (·.1))) == some #["Delete", "Cancel"] &&
      (body rm).any (·.contains "permanently delete 'mil' and its contents") &&
      (body rm).any (·.contains "irreversible") && !(body rm).any (·.contains "Trash") &&
      rm.dialog?.any (·.sel == 1)) s!"{body rm}"
  let (rt, _) := keys { i with trashOn := true } [.right, .right, .enter]
  let (_, cst) := pressButton rt "Move to Trash"
  check "Library Remove, with a Trash: Move to Trash, restorable, Cancel selected"
    ((rt.dialog?.map (·.buttons.map (·.1))) == some #["Move to Trash", "Cancel"] &&
      (body rt).any (·.contains "restore this folder from the Trash") &&
      rt.dialog?.any (·.sel == 1) && hasJob cst (· == .libraryRemove "mil" "/lib/mil"))
    s!"{body rt}"
  -- a link opens the browser; a bundled book is Help: Documentation
  let nng := (items.findIdx? (·.id == "nng")).getD 0
  let (l, cs) := keys (s.librarySelect nng 0) [.enter]
  check "link: Open in Browser opens the page, nothing is fetched"
    (cs.any (· matches .openUrl _) && !hasJob cs (· matches .libraryFetch ..) &&
      l.overlay.isNone) s!"{repr cs}"
  let refIdx := (items.findIdx? (·.id == "reference")).getD 0
  let (_, cs) := keys (s.librarySelect refIdx 0) [.enter]
  check "included: Open is Help: Documentation" (hasJob cs (· == .serveDocs)) s!"{repr cs}"
  -- downloads off: no Get, the note says why
  let (off, _) := page items ""
  let otext := (List.range off.rows).map (LeanTests.Support.frame off).rowText
  check "off: no Get; the page says downloads are off"
    (!(Library.actions off.library mil).contains .get &&
      otext.any (·.contains "Downloads are off (IDEIL_LIBRARY=off)")) ""
  -- the mouse: a press on Get opens the licence dialog
  let l0 := layout s
  let a0 := Library.area l0
  let hit := (List.range a0.h).findSome? fun r =>
    match Library.rowAt s l0 (a0.y + r) with
    | some (.item j) =>
      if j == milIdx then
        (Library.buttonCells s.library mil a0)[0]?.map fun (_, x, _) => (x + 1, a0.y + r)
      else none
    | _ => none
  match hit with
  | some (x, y) =>
    let (mp, cs) := evs s [press x y]
    check "mouse: a press on Get opens the licence dialog, nothing sent"
      (mp.dialog?.any (·.title == "Get Mathematics in Lean?") &&
        !hasJob cs (· matches .libraryFetch ..)) s!"{repr cs}"
  | none => check "mouse: Mathematics in Lean's Get is on screen" false ""

/-- Run `git args` in `dir` (the fixture's own repository, no user configuration). -/
def git (dir : System.FilePath) (args : Array String) : IO String := do
  let pre := #["-c", "user.name=t", "-c", "user.email=t@example.invalid",
    "-c", "init.defaultBranch=main"]
  let o ← IO.Process.output
    { cmd := "git", args := pre ++ args, cwd := dir,
      env := #[("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_CONFIG_NOSYSTEM", some "1")] }
  if o.exitCode != 0 then throw (IO.userError s!"git {args}: {o.stderr}")
  return o.stdout.trimAscii.toString

/-- A local repository at `dir` shaped like a book: a lakefile, a toolchain, a chapter; the
first commit tagged `start`, the second `v<lean>`. The two commits. -/
def fixture (dir : System.FilePath) (lean : String) : IO (String × String) := do
  IO.FS.createDirAll dir
  discard <| git dir #["init", "-q"]
  IO.FS.writeFile (dir / "lakefile.lean") "import Lake\nopen Lake DSL\npackage book\n"
  IO.FS.writeFile (dir / "lean-toolchain") s!"leanprover/lean4:v{lean}\n"
  IO.FS.writeFile (dir / "C01.lean") "example : 1 + 1 = 2 := rfl\n"
  discard <| git dir #["add", "."]
  discard <| git dir #["commit", "-qm", "one"]
  discard <| git dir #["tag", "start"]
  let c1 ← git dir #["rev-parse", "HEAD"]
  IO.FS.writeFile (dir / "C02.lean") "example : 2 + 2 = 4 := rfl\n"
  discard <| git dir #["add", "."]
  discard <| git dir #["commit", "-qm", "two"]
  discard <| git dir #["tag", s!"v{lean}"]
  return (c1, ← git dir #["rev-parse", "HEAD"])

/-- Start the git call of item `id` (an alias running `sleep 30.<n>`, `n` this run's own number) in
`tmp`; with `started`, wait until its child runs (at most 60 s); cancel it. The call's result, the
time from the cancel to its return, and the processes left that carry the child's command line
when they did not end within 10 s of it (killed then, by pid: they are this run's own). -/
def cancelRun (tmp : System.FilePath) (id : String) (started : Bool) :
    IO (Except IO.Error Ideil.Project.Library.Ran × LeanTests.Support.Span × Array String) := do
  let marker := s!"sleep 30.{← IO.rand 0 1000000006}"
  let children : IO (Array String) := do
    let o ← IO.Process.output { cmd := "pgrep", args := #["-f", marker] }
    return ((o.stdout.splitOn "\n").filter (!·.isEmpty)).toArray
  let t ← IO.asTask do
    Ideil.Project.Library.runGit tmp #["-c", s!"alias.lb3wait=!{marker}", "lb3wait"] id
  if started then
    LeanTests.Support.waitUntil (return !(← children).isEmpty) 60000 (stepMs := 20)
  let (r, dt) ← LeanTests.Support.timeOf do
    Ideil.Project.Library.cancel id
    IO.wait t
  Ideil.Project.Library.cancelled.set #[]
  -- (a killed child is gone once the system has reaped it: a wait for that state, 10 s at most)
  LeanTests.Support.waitUntil (return (← children).isEmpty) 10000 (stepMs := 20)
  let left ← children
  for p in left do discard <| IO.Process.output { cmd := "kill", args := #["-9", p] }
  return (r, dt, left)

/-- 5. The shell on a local repository. -/
def shell (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let lean := Lean.versionStringCore
  let (c1, c2) ← fixture (tmp / "src") lean
  let lib := tmp / "lib"
  let trash := tmp / "trash"
  IO.FS.createDirAll trash
  let item : LibraryItem :=
    { id := "book", title := "The Book", kind := .get, licence := "MIT",
      source := s!"file://{tmp / "src"}", ref := "start", commit := c1, updateTag := "v{lean}" }
  let empty := tmp / "trust-empty"
  IO.FS.writeFile empty ""
  let progress ← IO.mkRef (#[] : Array (String × Nat))
  let emit (ph : String) (p : Nat) : IO Unit := progress.modify (·.push (ph, p))
  let leftovers : IO (Array String) := do
    return (← lib.readDir).filter (·.fileName.startsWith ".") |>.map (·.fileName)
  -- Get, in restricted mode (an empty trust file)
  let (ok, msg, inst?) ← withMode (.store (some empty)) do
    Ideil.Project.Library.fetchInto lib item "start" false (some trash.toString) emit
  let dest := lib / "book"
  check "shell Get: the pinned tag from the local repository, its record, restricted"
    (ok && (inst?.map (·.commit)) == some c1 && (← (dest / "C01.lean").pathExists) &&
      !(← (dest / "C02.lean").pathExists) && (inst?.map (·.trust)) == some .restricted &&
      (inst?.map (·.toolchain)) == some s!"leanprover/lean4:v{lean}" &&
      (inst?.map (·.bytes)).getD 0 > 0 && (← leftovers).isEmpty) s!"{ok} {msg} {repr inst?}"
  let found ← withMode (.store (some empty)) (Ideil.Project.Library.installedIn lib #[item])
  check "shell scan: the download read back from its record"
    ((found.map (·.commit)) == #[c1] && (found.map (·.ref)) == #["start"]) s!"{repr found}"
  check "shell Get: git's progress was reported"
    ((← progress.get).size ≥ 1) s!"{(← progress.get).size} progress lines"
  let (again, _, _) ← Ideil.Project.Library.fetchInto lib item "start" false (some trash.toString)
  check "shell Get twice: refused, the folder kept" (!again && (← dest.pathExists)) ""
  -- a pin that does not match, a ref the source does not have, a cancel: nothing kept
  let other := { item with id := "other", commit := c2 }
  let (bad, m1, _) ← Ideil.Project.Library.fetchInto lib other "start" false none
  let (nope, m2, _) ← Ideil.Project.Library.fetchInto lib { other with commit := "" } "nope" false
    none
  Ideil.Project.Library.cancel "other"
  let (can, m3, _) ← Ideil.Project.Library.fetchInto lib { other with commit := "" } "start" false
    none
  Ideil.Project.Library.cancelled.set #[]
  check "shell: a pin that does not match, an unknown ref, a cancel: nothing kept"
    (!bad && !nope && !can && !(← (lib / "other").pathExists) && (← leftovers).isEmpty &&
      (m1.splitOn "the catalogue pins").length == 2 && m3 == "Cancelled") s!"{m1} | {m2} | {m3}"
  -- Update: the toolchain's tag into a fresh copy; the old one in the Trash, its trust dropped
  let tf := tmp / "trust"
  IO.FS.writeFile tf s!"{dest}\n"
  IO.FS.writeFile (dest / "mine.lean") "-- the user's own work\n"
  let (uok, umsg, uinst?) ← withMode (.store (some tf)) do
    Ideil.Project.Library.fetchInto lib item s!"v{lean}" true (some trash.toString)
  check "shell Update: the new tag in place, the old copy with the user's file in the Trash"
    (uok && (uinst?.map (·.commit)) == some c2 && (← (dest / "C02.lean").pathExists) &&
      !(← (dest / "mine.lean").pathExists) && (← (trash / "book" / "mine.lean").pathExists))
    s!"{umsg}"
  check "shell Update: the old copy's trust record is dropped (asked again)"
    ((uinst?.map (·.trust)) == some .restricted &&
      ((← IO.FS.readFile tf).splitOn (toString dest)).length == 1) (← IO.FS.readFile tf)
  -- Remove: to the Trash, the trust record dropped; only the item's own folder
  IO.FS.writeFile tf s!"{dest}\n"
  Ideil.Rt.IO.removeAll (trash / "book")
  let (rok, rmsg) ← withMode (.store (some tf)) do
    Ideil.Project.Library.removeIn lib (some trash.toString) "book" dest
  let (rbad, _) ← Ideil.Project.Library.removeIn lib (some trash.toString) "book" (tmp / "src")
  check "shell Remove: the folder in the Trash, its trust record gone; nothing else touched"
    (rok && !(← dest.pathExists) && (← (trash / "book").pathExists) &&
      ((← IO.FS.readFile tf).splitOn (toString dest)).length == 1 && !rbad &&
      (← (tmp / "src" / "C01.lean").pathExists)) rmsg
  -- no Trash: deleted for good, a link out of the folder removed and not followed
  let outside := tmp / "outside"
  IO.FS.createDirAll outside
  IO.FS.writeFile (outside / "precious.txt") "keep\n"
  IO.FS.createDirAll (dest / ".lake" / "packages")
  IO.FS.writeFile (dest / "C01.lean") "x\n"
  let dep := dest / ".lake" / "packages" / "dep"
  discard <| IO.Process.output { cmd := "ln", args := #["-s", outside.toString, dep.toString] }
  discard <| IO.Process.output
    { cmd := "ln", args := #["-s", (outside / "precious.txt").toString, (dest / "f").toString] }
  let (dok, dmsg) ← Ideil.Project.Library.removeIn lib (some "off") "book" dest
  check "shell Remove, no Trash: deleted, a symbolic link out of it removed, not followed"
    (dok && dmsg == "deleted" && !(← dest.pathExists) &&
      (← (outside / "precious.txt").pathExists)) dmsg
  -- Cancel ends git and what it started: once git's child runs, and while git is still starting
  -- (its child may start during the cancel); the call returns (an orphan holding git's pipes kept
  -- it 30 s); its latency is `cancelTiming`'s
  let (r, dt, left) ← cancelRun tmp "slow" true
  LeanTests.Support.checkNote check
    "shell runGit: Cancel ends git and its child (the call returns, no child left)"
    ((match r with | .ok .cancelled => true | _ => false) && left.isEmpty)
    note!"{dt.msText} ms; left {left}"
  LeanTests.Support.boundCheck check "shell runGit: Cancel returns within 10 s" dt (.ofMs 10000)
    (strict := true)
  let (r2, dt2, left2) ← cancelRun tmp "early" false
  LeanTests.Support.checkNote check
    "shell runGit: Cancel while git is starting ends it and leaves no child"
    ((match r2 with | .ok .cancelled => true | _ => false) && left2.isEmpty)
    note!"{dt2.msText} ms; left {left2}"
  LeanTests.Support.boundCheck check "shell runGit: Cancel while git is starting returns within \
    10 s" dt2 (.ofMs 10000) (strict := true)
  -- the job with downloads off answers at once, nothing fetched
  let mut sh : Shell := { st := {} }
  sh ← runJob {} sh (.libraryFetch item "start" false)
  let mut out := #[]
  for t in sh.jobs do if let .ok e ← IO.wait t then out := out.push e
  check "runJob, downloads off: refused with the reason"
    (match out with
     | #[.app (.libraryDone "book" .get false m none)] =>
       (m.splitOn "IDEIL_LIBRARY=off").length == 2
     | _ => false) s!"{repr out}"

/-- The record: hostile values never reach it or the page, a line added after IDEiL's own changes
nothing, and a `lean-toolchain` with a second line cannot rewrite it (the fetched repository's own
file, read bounded, its first line only). -/
def record (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let c := String.ofList (List.replicate 40 'a')
  let i : LibraryInstalled :=
    { id := "book", path := "/l/book", commit := c, ref := "v4.36.0",
      toolchain := "leanprover/lean4:v4.36.0", bytes := 1234 }
  let back := Ideil.Project.Library.parseRecord "book" "/l/book"
    (Ideil.Project.Library.recordText i)
  check "Library record: a valid record reads back as written" (back == i) s!"{repr back}"
  let hostile : LibraryInstalled :=
    { i with toolchain := "x\ncommit = " ++ String.ofList (List.replicate 40 'b'),
             ref := "a\rb", commit := "zz" }
  let t := Ideil.Project.Library.recordText hostile
  let hb := Ideil.Project.Library.parseRecord "book" "/l/book" t
  check "Library record: hostile values are written empty; the text has its five lines"
    ((t.splitOn "\n").length == 6 && hb.commit == "" && hb.ref == "" && hb.toolchain == "") t
  let later := Ideil.Project.Library.recordText i ++ s!"commit = {String.ofList
    (List.replicate 40 'b')}\ntoolchain = other\n"
  let lb := Ideil.Project.Library.parseRecord "book" "/l/book" later
  check "Library record: a repeated key is unambiguous: the first line counts"
    (lb.commit == c && lb.toolchain == i.toolchain) s!"{repr lb}"
  let bad := Ideil.Project.Library.parseRecord "book" "/l/book"
    "commit = 1234\ntoolchain = a\u202eb\nref = --upload-pack=x\nbytes = 999999999999999999999999\n"
  check "Library record: values that break their rules read as empty (commit 40 hex digits)"
    (bad.commit == "" && bad.toolchain == "" && bad.ref == "" && bad.bytes == 0) s!"{repr bad}"
  -- a lean-toolchain whose second line is a commit line
  let src := tmp / "src"
  let (c1, _) ← fixture src Lean.versionStringCore
  IO.FS.writeFile (src / "lean-toolchain")
    s!"leanprover/lean4:v4.34.0\ncommit = {String.ofList (List.replicate 40 '2')}\n"
  discard <| git src #["commit", "-qam", "toolchain"]
  let c3 ← git src #["rev-parse", "HEAD"]
  let item : LibraryItem :=
    { id := "book", title := "The Book", kind := .get, licence := "MIT",
      source := s!"file://{src}" }
  let lib := tmp / "lib"
  let (ok, msg, inst?) ← Ideil.Project.Library.fetchInto lib item "" false none
  let found ← Ideil.Project.Library.installedIn lib #[item]
  check "Library record: a lean-toolchain with a commit line keeps the fetched commit"
    (ok && c3 != c1 && (inst?.map (·.commit)) == some c3 && (found.map (·.commit)) == #[c3] &&
      (found.map (·.toolchain)) == #["leanprover/lean4:v4.34.0"]) s!"{msg} {repr found}"

/-- Partial folders: one that no running fetch owns is removed by the next scan, by the pattern's
exact names only and never through a link; a fetch in progress keeps its own; Quit during a fetch
ends git and leaves no partial folder. -/
def partials (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let lean := Lean.versionStringCore
  let (c1, _) ← fixture (tmp / "src") lean
  let lib := tmp / "lib"
  IO.FS.createDirAll lib
  let item : LibraryItem :=
    { id := "book", title := "The Book", kind := .get, licence := "MIT",
      source := s!"file://{tmp / "src"}", ref := "start", commit := c1 }
  let owner := Ideil.Project.Library.ownerName
  -- planted: a stale partial folder naming a process that is gone, one naming none (old), one
  -- naming a living process, and names outside the pattern; a link with the pattern's name
  let plant (n : String) (pid? : Option String) : IO System.FilePath := do
    let p := lib / n
    IO.FS.createDirAll (p / ".git")
    IO.FS.writeFile (p / "big") "x"
    if let some pid := pid? then IO.FS.writeFile (p / ".git" / owner) s!"{pid}\n"
    return p
  let sleeper ← IO.Process.spawn { cmd := "sleep", args := #["30"] }
  try
    let dead ← plant ".book.partial-111" (some "999999")
    let unnamed ← plant ".book.partial-222" none
    discard <| IO.Process.output
      { cmd := "touch", args := #["-t", "202001010000", unnamed.toString] }
    let alive ← plant ".book.partial-333" (some (toString sleeper.pid))
    let others ← ["book.partial-1", ".book.partial-1x", ".Book.partial-1", ".book.partial-",
      ".book.partial-4.partial-5", ".other"].mapM (plant · (some "999999"))
    let outside := tmp / "outside"
    IO.FS.createDirAll outside
    IO.FS.writeFile (outside / "keep.txt") "keep\n"
    discard <| IO.Process.output
      { cmd := "ln", args := #["-s", outside.toString, (lib / ".book.partial-444").toString] }
    let fresh ← plant ".book.partial-555" none
    discard <| Ideil.Project.Library.scanDir lib #[item]
    check "Library partial: the next scan removes partial folders no running fetch owns"
      (!(← dead.pathExists) && !(← unnamed.pathExists)) ""
    check "Library partial: a partial folder of a living process, or just made, is left alone"
      ((← alive.pathExists) && (← fresh.pathExists)) ""
    check "Library partial: names outside the pattern and a link are not touched, not followed"
      ((← others.allM (·.pathExists)) && (← (outside / "keep.txt").pathExists) &&
        (← (lib / ".book.partial-444").pathExists)) ""
    check "Library partial: the pattern's names only"
      ((Ideil.Project.Library.partialId? ".book.partial-12") == some "book" &&
        (Ideil.Project.Library.partialId? ".book.partial-1x").isNone &&
        (Ideil.Project.Library.partialId? ".Book.partial-1").isNone &&
        (Ideil.Project.Library.partialId? "book.partial-1").isNone &&
        (Ideil.Project.Library.partialId? ".a.b.partial-1").isNone) ""
  finally
    sleeper.kill
    discard sleeper.wait
  -- a fetch in progress: a scan meanwhile (from git's progress) leaves its partial folder
  let mine (d : System.FilePath) : IO (Array String) := do
    return ((← d.readDir).map (·.fileName)).filter (·.startsWith ".book.partial-")
  let seen ← IO.mkRef (none : Option (Array String × Array String × Array String))
  let emit (_ : String) (_ : Nat) : IO Unit := do
    if (← seen.get).isNone then
      let before ← mine lib
      let gone ← Ideil.Project.Library.sweepPartials lib
      seen.set (some (before, gone, ← mine lib))
  for p in ← mine lib do
    try Ideil.Rt.IO.removeAll (lib / p) catch _ => pure ()
  let (ok, msg, _) ← Ideil.Project.Library.fetchInto lib item "start" false none emit
  check "Library partial: a scan during a fetch leaves the fetch's partial folder alone"
    (ok && match ← seen.get with
      | some (before, gone, after) => before.size == 1 && gone.isEmpty && after == before
      | none => false) s!"{msg} {repr (← seen.get)}"
  Ideil.Rt.IO.removeAll (lib / "book")
  -- Quit during a fetch (`stopAll`, what the quit command runs): git ends, no partial folder
  let started ← IO.Promise.new
  let emit2 (_ : String) (_ : Nat) : IO Unit := do
    started.resolve ()
    let deadline := (← IO.monoMsNow) + 20000
    while !(← Ideil.Project.Library.isCancelled "book") && (← IO.monoMsNow) < deadline do
      IO.sleep 10
  let t ← IO.asTask (prio := .dedicated) do
    Ideil.Project.Library.fetchInto lib item "start" false none emit2
  let deadline := (← IO.monoMsNow) + 60000
  while !(← IO.hasFinished started.result?) && (← IO.monoMsNow) < deadline do IO.sleep 10
  let during ← mine lib
  Ideil.Project.Library.stopAll
  let r ← IO.wait t
  Ideil.Project.Library.cancelled.set #[]
  let gits ← IO.Process.output { cmd := "pgrep", args := #["-f", (tmp / "src").toString] }
  check "Library quit during a fetch: cancelled, no partial folder, no git process left"
    (during.size == 1 && (match r with | .ok (false, "Cancelled", none) => true | _ => false) &&
      (← mine lib).isEmpty && !(← (lib / "book").pathExists) && gits.stdout.trimAscii.isEmpty &&
      (← Ideil.Project.Library.running.get).isEmpty)
    s!"{during} {repr (r.toOption.map (·.2.1))} {gits.stdout}"

/-- Update and Remove drop the trust record only after the old copy has gone; a move that fails
keeps it and says so truthfully. -/
def trustAfterMove (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let lean := Lean.versionStringCore
  let (c1, _) ← fixture (tmp / "src") lean
  let lib := tmp / "lib"
  let item : LibraryItem :=
    { id := "book", title := "The Book", kind := .get, licence := "MIT",
      source := s!"file://{tmp / "src"}", ref := "start", commit := c1, updateTag := "v{lean}" }
  let (ok, _, _) ← Ideil.Project.Library.fetchInto lib item "start" false none
  let dest := lib / "book"
  IO.FS.writeFile (dest / "mine.lean") "-- the user's own work\n"
  let tf := tmp / "trust"
  IO.FS.writeFile tf s!"{dest}\n"
  let noTrash := (tmp / "no-such-trash").toString  -- a Trash the move into fails
  let (uok, umsg, _) ← withMode (.store (some tf)) do
    Ideil.Project.Library.fetchInto lib item s!"v{lean}" true (some noTrash)
  check "Library Update, the move to the Trash fails: nothing changed, the trust record kept"
    (ok && !uok && (umsg.splitOn "to the Trash: ").length == 2 &&
      (umsg.splitOn "nothing changed").length == 2 && (← (dest / "mine.lean").pathExists) &&
      ((← IO.FS.readFile tf).splitOn (toString dest)).length == 2) umsg
  let (rok, rmsg) ← withMode (.store (some tf)) do
    Ideil.Project.Library.removeIn lib (some noTrash) "book" dest
  check "Library Remove, the move to the Trash fails: the folder and its trust record kept"
    (!rok && (← (dest / "mine.lean").pathExists) &&
      ((← IO.FS.readFile tf).splitOn (toString dest)).length == 2) rmsg
  -- without a Trash: the old copy deleted, then the record dropped; the message says deleted
  let (u2, m2, _) ← withMode (.store (some tf)) do
    Ideil.Project.Library.fetchInto lib item s!"v{lean}" true (some "off")
  check "Library Update, no Trash: the old copy deleted, then its trust record dropped"
    (u2 && !(← (dest / "mine.lean").pathExists) &&
      ((← IO.FS.readFile tf).splitOn (toString dest)).length == 1) m2

/-- IDEiL's own git calls and the Library's fetches share one read of the repository's filters
and one rule: when the read fails, no call is made. -/
def filterRead (check : Check) : IO Unit := withTempDir fun tmp => do
  let repo := tmp / "repo"
  IO.FS.createDirAll (repo / ".git")
  discard <| git repo #["init", "-q"]
  -- a configuration git cannot read: the filter read fails (exit 3)
  IO.FS.writeFile (repo / ".git" / "config") "[core\n\tbare = false\n[[[\n"
  let g ← Ideil.Project.Git.git (← LeanTests.Support.permit .git) repo #["status", "--porcelain=v1"]
  let l ← Ideil.Project.Library.guardedGit repo "file:///x" #["status"] "filters"
  check "git filters: a failed read refuses IDEiL's own git call"
    g.isNone s!"{(g.map (·.exitCode))}"
  check "git filters: a failed read refuses the Library's git call (git does not run)"
    (match l with | .failed _ => true | _ => false) s!"{repr l}"
  -- the rule itself, with a runner that fails, reports no filter, or names one
  let ran ← IO.mkRef 0
  let reader (r : Option (Nat × String)) (a : Array String) : IO (Option (Nat × String)) := do
    ran.modify (· + 1)
    return if a == Ideil.Project.Git.filterReadArgs then r else none
  let none_ ← Ideil.Project.Git.guardedArgv (reader none) #["status"]
  let three ← Ideil.Project.Git.guardedArgv (reader (some (3, ""))) #["status"]
  let one ← Ideil.Project.Git.guardedArgv (reader (some (1, ""))) #["status"]
  let zero ← Ideil.Project.Git.guardedArgv (reader (some (0, "local\x00filter.lfs.clean\x00")))
    #["status"]
  check "git filters: no call unless the read succeeded; exit 1 is no filter; a filter switched off"
    (none_.isNone && three.isNone && one.isSome &&
      (zero.map (·.any (·.startsWith "filter.lfs"))) == some true) s!"{one} {zero}"

/-- Cancel's latency (a timing unit: the timing stage runs it under the timing lock, where a
failure above the core-count load is reported not comparable): git and its running child ended
within a second of the cancel. -/
def cancelTiming (check : Check) : IO Unit := withTempDir fun tmp => do
  let (r, dt, left) ← cancelRun tmp "timed" true
  LeanTests.Support.boundCheck check
      "shell runGit: Cancel ends git and its child within a second" dt (.ofMs 1000)
    (strict := true)
  check "shell runGit: Cancel ends the run as cancelled, with no process of it left"
    ((match r with | .ok .cancelled => true | _ => false) && left.isEmpty) s!"left {left}"

/-- Run `act` with the test hook `.libraryCatalogue` reading `f` (the other hooks as before). -/
def withCatalogue {α : Type} (f : System.FilePath) (act : IO α) : IO α := do
  let old ← Ideil.Rt.TestHooks.table.get
  let read (h : Ideil.Rt.TestHooks.Hook) : IO (Option String) := match h with
    | .libraryCatalogue => pure (some f.toString)
    | h => match old with | some t => t.read h | none => pure none
  Ideil.Rt.TestHooks.table.set (some { read, names := (old.map (·.names)).getD #[] })
  try act finally Ideil.Rt.TestHooks.table.set old

/-- What cannot be read is said, never read as nothing: a catalogue that is not UTF-8 is an error
of the scan (both front ends draw the scan's errors from `Library.rows`), and a download whose
record is not a file IDEiL can read is listed with a line that says why. -/
def unreadable (check : Check) : IO Unit := withTempDir fun tmp => do
  let good ← IO.FS.readBinFile "mac/library/catalogue.txt"
  let bad := tmp / "catalogue.txt"
  IO.FS.writeBinFile bad (good.extract 0 800 ++ ⟨#[0xFF]⟩ ++ good.extract 800 good.size)
  let sc ← withCatalogue bad Ideil.Project.Library.scan
  let rows := (Library.rows { loaded := true, scan := sc }).filterMap fun
    | .note t => some t | _ => none
  check "Library scan: a catalogue that is not UTF-8 is an error naming the file, not an empty page"
    (sc.items.isEmpty && sc.errors.size == 1 &&
      (sc.errors[0]!.splitOn "could not be read").length == 2 &&
      (sc.errors[0]!.splitOn bad.toString).length ≥ 2 &&
      rows.any (·.startsWith "Catalogue: The Library catalogue")) s!"{repr sc.errors} {rows}"
  let ok ← withCatalogue ("mac/library/catalogue.txt" : System.FilePath) Ideil.Project.Library.scan
  check "Library scan: the shipped catalogue reads with no error"
    (ok.errors.isEmpty && ok.items.size > 0)
    s!"{repr ok.errors}"
  -- a record that is a symbolic link, and one larger than a control file
  let item (id : String) : LibraryItem :=
    { id, title := id, kind := .get, licence := "MIT", source := "file:///x" }
  let lib := tmp / "lib"
  IO.FS.createDirAll (lib / "a" / ".git"); IO.FS.createDirAll (lib / "b" / ".git")
  IO.FS.createDirAll (lib / "c" / ".git")
  IO.FS.writeFile (tmp / "elsewhere") "commit = x\n"
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (tmp / "elsewhere").toString,
    (lib / "a" / ".git" / Ideil.Project.Library.recordName).toString] }
  IO.FS.writeFile (lib / "b" / ".git" / Ideil.Project.Library.recordName)
    (String.ofList (List.replicate 5000 'x'))
  IO.FS.writeFile (lib / "c" / ".git" / Ideil.Project.Library.recordName) "ref = v1\n"
  let (inst, errs) ←
    Ideil.Project.Library.installedScan lib #[item "a", item "b", item "c", item "d"]
  let sc2 : LibraryScan := { items := #[item "a"], installed := inst, folderErrors := errs }
  let rows := (Library.rows { loaded := true, scan := sc2 }).filterMap fun
    | .note t => some t | _ => none
  check "Library scan: a record that cannot be read lists its download with a line saying why"
    (inst.map (·.id) == #["a", "b", "c"] && errs.size == 2 &&
      (errs[0]!.splitOn "the record of a could not be read").length == 2 &&
      (errs[1]!.splitOn "the record of b could not be read").length == 2 &&
      rows.any (·.startsWith "Library folder: the record of a")) s!"{repr errs} {rows}"

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  unreadable check
  catalogue check
  gitSide check
  folder check
  reducer check
  shell check
  record check
  partials check
  trustAfterMove check
  filterRead check

end LeanTests.Library
