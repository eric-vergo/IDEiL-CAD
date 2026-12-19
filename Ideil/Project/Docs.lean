/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.AppIdentity
import Ideil.Rt.IO

/-!
# Where the IDEiL manual is

The manual (the `manual/` Lake package, a Verso Manual site) is built into
`manual/_out/html-multi`. `scripts/bundle-app.sh` copies it into the app bundle as
`Contents/Resources/docs/html-multi`. Help: Documentation serves that directory in the process
(`Ideil.Project.Serve`, key `Serve.docsKey`) and opens it in a web tab.

`locate` finds it, in this order:

1. `IDEIL_DOCS`: `off` turns the manual off (`none`), and any other value is the site directory;
2. next to the executable that runs, in a bundle (`IDEiL-CAD.app/Contents/MacOS/IDEiL` →
   `Contents/Resources/docs/html-multi`);
3. in the app bundle next to the executable (`Ideil.AppIdentity.bundle`, `IDEiL-CAD.app`: the
   terminal `ideil` that `scripts/bundle-app.sh` writes next to the app, `dist/ideil`);
4. in the source tree, for a binary run from `.lake/build/bin` (`manual/_out/html-multi`);
5. in this app installed: `/Applications/IDEiL-CAD.app`, then `~/Applications/IDEiL-CAD.app`. An
   app of another name (an installed IDEiL) is never read.

A directory counts only when it holds an `index.html`.

## The bundled books

`scripts/books-build.sh` builds the Lean books that IDEiL bundles (`books`, which holds only the
Lean Language Reference). It copies them into the bundle as `Contents/Resources/books/<id>`. Help:
Documentation serves them with the manual, under one token (`sites`, `Serve.Site.mounts`):

* `/<token>/` is a page that lists what is there (`indexPage`);
* `/<token>/manual/` is the manual;
* `/<token>/<id>/` is each book.

Without a book, the manual is served alone, at `/<token>/`. `booksDir` finds the books:

1. `IDEIL_BOOKS`: `off` does not include them, and any other value is a directory of book sites
   (`<dir>/<id>/index.html`);
2. with `IDEIL_DOCS` set, none: a stand-in manual comes alone;
3. next to the manual found: `Contents/Resources/books` for the
   `Contents/Resources/docs/html-multi` of the bundle, and `.lake/books/site` (where
   `scripts/books-build.sh` writes) for the `manual/_out/html-multi` of the source tree.
-/

namespace Ideil.Project.Docs

open Ideil.Rt.IO

/-- Why `locate` found nothing, for the message the user sees. -/
inductive Missing where
  /-- `IDEIL_DOCS=off`. -/
  | off
  /-- `IDEIL_DOCS` names a directory without an `index.html`. -/
  | badEnv (dir : String)
  /-- No candidate directory (`candidates`) holds a manual. -/
  | notBuilt
deriving Repr, BEq, Inhabited

/-- The text of a `Missing` reason. -/
def Missing.message : Missing → String
  | .off => "The documentation is turned off (IDEIL_DOCS=off)"
  | .badEnv d => s!"No documentation at IDEIL_DOCS={d} (no index.html there)"
  | .notBuilt =>
    s!"No IDEiL manual found: it comes with {Ideil.AppIdentity.bundle}; install the app in " ++
      "/Applications " ++
      "(or next to this program), or set IDEIL_DOCS to its Contents/Resources/docs/html-multi " ++
      "folder"

/-- The folder of the manual's Proved Properties chapter, whose pages a release writes from the
verdict of its sealed build (`scripts/proved-pages.py`). Help: Documentation serves it with the
strict rules of `Serve.Site.strict`. -/
def provedDir (manual : System.FilePath) : System.FilePath := manual / "Proved-Properties"

/-- The manual inside an app bundle at `app`. -/
def inApp (app : System.FilePath) : System.FilePath :=
  app / "Contents" / "Resources" / "docs" / "html-multi"

/-- The candidate site directories for an executable at `exe` and the home directory `home`, in the
order of `locate`:

* the resources of the bundle;
* the app bundle (`Ideil.AppIdentity.bundle`) next to the executable;
* the build output of the source tree;
* the app bundle in `/Applications` and in `~/Applications` (with a home). -/
def candidates (exe : System.FilePath) (home : Option String := none) : List System.FilePath :=
  let dir := exe.parent.getD "."
  [dir / ".." / "Resources" / "docs" / "html-multi",
   inApp (dir / Ideil.AppIdentity.bundle),
   dir / ".." / ".." / ".." / "manual" / "_out" / "html-multi",
   inApp (("/Applications" : System.FilePath) / Ideil.AppIdentity.bundle)] ++
  (home.toList.map fun h =>
    inApp (System.FilePath.mk h / "Applications" / Ideil.AppIdentity.bundle))

/-- True if `dir` holds a site (an `index.html`). -/
def isSite (dir : System.FilePath) : IO Bool := fileExists (dir / "index.html")

/-- The manual's site directory, or why there is none (see the module doc). -/
def locate : IO (Except Missing System.FilePath) := do
  if let some v ← getEnv "IDEIL_DOCS" then
    if v == "off" then return .error .off
    return if ← isSite v then .ok v else .error (.badEnv v)
  let exe ← try IO.appPath catch _ => pure "."
  for c in candidates exe (← homeDir?) do
    if ← isSite c then return .ok c
  return .error .notBuilt

/-! ## The bundled books -/

/-- A Lean book that IDEiL bundles: its id, title, authors, license and source. The id is the folder
under `Contents/Resources/books`, the path under the token of the documentation, and the id in
the catalog of the Library. -/
structure Book where
  /-- The folder, the mount name and the catalog id. -/
  id : String
  /-- The book's own title. -/
  title : String
  /-- Its authors, as the book names them. -/
  authors : String
  /-- What its license is, as its own files state it. -/
  licence : String
  /-- The file of the license text in `vendor/licenses` (and in `licenses/` of the manual). -/
  licenceFile : String
  /-- The repository and revision it is built from. -/
  source : String
  /-- Where its source is, online. -/
  sourceUrl : String
deriving Repr, BEq, Inhabited

/-- The books IDEiL bundles (the Language Reference alone). -/
def books : List Book :=
  [{ id := "reference", title := "The Lean Language Reference (4.36.0)",
     authors := "The Lean developers",
     licence := "Apache License 2.0 at repository level; the prose is not licensed separately",
     licenceFile := "Lean-Language-Reference-Apache-2.0.txt",
     source := "leanprover/reference-manual, tag v4.36.0, built by IDEiL's Verso pipeline",
     sourceUrl := "https://github.com/leanprover/reference-manual/tree/v4.36.0" }]

/-- The mount name of the manual when books are served with it. -/
def manualMount : String := "manual"

/-- Where the books are for a manual found at `manual` (rule 3 of `booksDir`). The result is `none`
for a manual that is not in the place of the bundle or of the source tree. -/
def booksBeside (manual : System.FilePath) : Option System.FilePath :=
  let cs := (manual.normalize.toString.splitOn "/").filter (!·.isEmpty)
  let up (n : Nat) : System.FilePath :=
    (List.range n).foldl (fun (p : System.FilePath) _ => p.parent.getD p) manual.normalize
  if cs.drop (cs.length - 2) == ["docs", "html-multi"] then some (up 2 / "books")
  else if cs.drop (cs.length - 3) == ["manual", "_out", "html-multi"] then
    some (up 3 / ".lake" / "books" / "site")
  else none

/-- The books' directory (see the module doc), from the values of `IDEIL_BOOKS` and `IDEIL_DOCS`
and the manual's directory. -/
def booksDirOf (books? docs? : Option String) (manual : System.FilePath) :
    Option System.FilePath :=
  match books? with
  | some "off" => none
  | some d => some d
  | none => if docs?.isSome then none else booksBeside manual

/-- The books' directory for the manual at `manual` (`booksDirOf` on the environment). -/
def booksDir (manual : System.FilePath) : IO (Option System.FilePath) :=
  return booksDirOf (← getEnv "IDEIL_BOOKS") (← getEnv "IDEIL_DOCS") manual

/-- `s` with `&`, `<`, `>` and `"` escaped for HTML. -/
def htmlText (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '"' => acc ++ "&quot;"
    | c => acc.push c

/-- The page at the documentation root when the books are served with the manual. It shows these
items:

* the manual;
* each book in `present`, with its authors, license and source ("Lean books (community)", never
  "official");
* where the other books are (Help ▸ Library).

It follows the light or dark appearance of the system. -/
def indexPage (present : List Book) : String :=
  let book (b : Book) : String :=
    s!"<li><a class=\"t\" href=\"{b.id}/\">{htmlText b.title}</a>" ++
    s!"<span class=\"d\">{htmlText b.authors}</span>" ++
    s!"<span class=\"l\">{htmlText b.licence} " ++
    s!"(<a href=\"{manualMount}/licenses/{b.licenceFile}\">licence text</a>). Source: " ++
    s!"<a href=\"{b.sourceUrl}\">{htmlText b.source}</a>.</span></li>"
  "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">" ++
  "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" ++
  "<title>IDEiL Documentation</title><style>" ++
  ":root{color-scheme:light dark}body{font:15px/1.5 -apple-system,system-ui,sans-serif;" ++
  "margin:0;background:Canvas;color:CanvasText}main{max-width:46em;margin:0 auto;" ++
  "padding:2.5em 1.5em}h1{font-size:1.6em;margin:0 0 .2em}h2{font-size:1.05em;" ++
  "margin:2em 0 .4em}p{margin:.3em 0}ul{list-style:none;padding:0;margin:0}" ++
  "li{padding:.7em 0;border-top:1px solid color-mix(in srgb,CanvasText 15%,transparent)}" ++
  "a{color:LinkText}.t{font-size:1.15em;font-weight:600}.d,.l{display:block}" ++
  ".l,.s{opacity:.75;font-size:.9em}</style></head><body><main>" ++
  "<h1>IDEiL Documentation</h1>" ++
  "<p class=\"s\">Everything on this page comes with IDEiL and reads offline.</p>" ++
  "<ul><li><a class=\"t\" href=\"manual/\">The IDEiL Manual</a>" ++
  "<span class=\"d\">Using IDEiL, how it is built, and its API reference.</span></li></ul>" ++
  "<h2>Lean books (community)</h2><ul>" ++ String.join (present.map book) ++ "</ul>" ++
  "<p class=\"s\">More Lean books and games: Help ▸ Library.</p></main></body></html>\n"

/-- What Help: Documentation serves for the manual at `manual` with the books in `dir?`. It is the
mounts (`manual/` and each book there, `<dir>/<id>/index.html`) and the listing page. The result
is `([], "")` when no book is there (the manual alone). -/
def sitesIn (dir? : Option System.FilePath) (manual : System.FilePath) :
    IO (List (String × System.FilePath) × String) := do
  let some dir := dir? | return ([], "")
  let mut present := []
  for b in books do
    if ← isSite (dir / b.id) then present := present ++ [b]
  if present.isEmpty then return ([], "")
  return ((manualMount, manual) :: present.map (fun b => (b.id, dir / b.id)), indexPage present)

/-- `sitesIn` for the books `booksDir` finds. -/
def sites (manual : System.FilePath) : IO (List (String × System.FilePath) × String) := do
  sitesIn (← booksDir manual) manual

/-- The ids of the books Help: Documentation serves with the manual (none without a manual). -/
def servedBooks : IO (List String) := do
  match ← locate with
  | .error _ => return []
  | .ok m =>
    let (mounts, _) ← sites m
    return (mounts.map (·.1)).filter (· != manualMount)

end Ideil.Project.Docs
