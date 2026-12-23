/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lake

/-!
# Build of the manual

The Lake package that builds the manual (`docs/design/manual.md`): the `Manual`
library, the `ideil-manual` executable that renders it, the `ideil-book-links` executable the
books' build uses, and the link stubs for the C symbols that
only an executable of IDEiL links.
-/

open Lake DSL

package «ideil-manual» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require subverso from git "https://github.com/eric-vergo/subverso" @ "release/verso-v4.36.0"
require verso from git "https://github.com/eric-vergo/verso" @ "release/v4.36.0"
require ideil from ".."
-- the theorems about IDEiL's code, for the chapter "Proved Properties" (built by the docs, never
-- by the app)
require «ideil-proofs» from "../proofs"
-- the figures: PILean's adapter for Verso's Manual genre (the directive `figure`, the figures
-- page, the generator wrapper), in the folder `verso/manual` of PILean at the revision the root
-- pins PILean at
require «pilean-verso-manual» from git "https://github.com/eric-vergo/PILean.git" @
  "ce7b010e00b746fcee68bb8623e7dde001fd7726" / "verso/manual"

lean_lib Manual where
  roots := #[`Manual]
  globs := #[.andSubmodules `Manual]

@[default_target]
lean_exe «ideil-manual» where
  root := `Main
  supportInterpreter := true

/-- `ideil-book-links <site>`: the "Open in Scratchpad" links after the Lean code blocks of a
built book (`scripts/books-build.sh`; `Ideil.Project.BookLinks`). Here because this package
already builds against IDEiL's library; not a default target. -/
lean_exe «ideil-book-links» where
  root := `BookLinks

/-- `ideil-figures-sheet OUT.png [light|dark]`: every figure of the manual drawn by PILean on one
contact sheet (`FiguresSheet`), for review; not a default target. -/
lean_exe «ideil-figures-sheet» where
  root := `FiguresSheet

/-- Link stubs for the C symbols that only an executable of IDEiL links (its `moreLinkObjs`), not
the libraries' `extern_lib`: the `@[extern]` functions of every module of the GUI library, each
`.lean` file under `IdeilGui/` as the folder holds them at build time (the GUI's calls, its
picture caches, the native view, the 3D pass, and any module added there). Their C is linked only
by the GUI's executables and test programs. The manual imports those modules only for their
docstrings and never calls them. Generated from the sources at build time, so a new native module
of the GUI needs no edit here; every function stub aborts. The `Ideil` library keeps its C in its
`extern_lib` (`libideil_c` of the root package), which the manual links through `require ideil`,
so it needs no stub. A name that is not a C identifier (text in a comment) is skipped. -/
target docs_stubs_o pkg : System.FilePath := do
  let cFile := pkg.buildDir / "c" / "docs_stubs.c"
  let oFile := pkg.buildDir / "c" / "docs_stubs.o"
  let srcJob ← inputDir (pkg.dir / ".." / "IdeilGui") true (·.extension == some "lean")
  let cJob ← srcJob.mapM fun files => do
    let mut fns : Array String := #[]
    for f in files do
      for s in ((← IO.FS.readFile f).splitOn "@[extern \"").drop 1 do
        let n := (s.splitOn "\"").headD ""
        let ident := !n.isEmpty && !n.front.isDigit && n.all (fun c => c.isAlphanum || c == '_')
        if ident && !fns.contains n then fns := fns.push n
    let body := fns.foldl (fun acc n => acc ++ s!"void {n}(void) \{ abort(); }\n") ""
    IO.FS.createDirAll (pkg.buildDir / "c")
    IO.FS.writeFile cFile ("#include <stdlib.h>\n" ++ body)
    pure cFile
  buildO oFile cJob #[] #["-O0", "-Werror"] "cc"

extern_lib ideil_manual_stubs pkg := do
  let o ← docs_stubs_o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "ideil_manual_stubs") #[o]
