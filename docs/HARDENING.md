# Hardening: bounds, fuzzing and recovery in IDEiL's own code

How IDEiL keeps working when its input is malformed, huge or built to make it slow: the bound each
parser and reader sets, the random-input runs that check them, and what happens when a process
ends badly. The companion [`SECURITY.md`](SECURITY.md) says what a folder, a page or a file that
someone else wrote cannot make IDEiL do; this file is about stability. Where a row there covers the
same code (the site server's load, the control files read before trust, the formulas' cost), this
file points to it rather than repeating it.

## 1. Where input comes from

The tables below mark each input with the trust it gets:

| Mark | Source |
|---|---|
| **U** | untrusted: a file in a folder someone else wrote, a web page, a process on the local network |
| **P** | a program IDEiL runs on untrusted input: `lean`, `lake`, `git` on an opened project |
| **L** | the user's own: typing, their own settings files, the environment |
| **I** | IDEiL's own output, read back |

A **P** input is treated like a **U** one for size and time: a project's own code decides what
`lean` prints (an `#eval` of a gigabyte-long string reaches the engine's reader).

## 2. Parsers and readers, and their bounds

| Module (entry) | Input | Trust | Bound | Kept by |
|---|---|---|---|---|
| `Ideil/Engine/Client.lean` `readLspBody`, `FrameReader` | the external Lean server's output | P | a header line of at most 64 KiB (`maxHeaderLineBytes`); a body of at most 256 MiB (`maxLspBodyBytes`), refused before any of it is read; a stream that ends inside a header ends the reading | `LeanTests/LocalHardening.lean` `lspCap`; fuzz target `lsp-frames` |
| `Ideil/Rt/IO.lean` `LineReader.next` | the output of every child (worker, build, Lake) | P | a line of more than 16 MiB (`maxLineBytes`) comes back as its first 16 MiB and ` [line truncated at 16 MiB]`, the rest of it dropped; each read is appended in place and each byte searched once | `LeanTests/LocalHardening.lean` `lineCap`, `lineLinear` (also a timing unit); fuzz target `line-cut` |
| `Ideil/Project/Ignore.lean` `globName` | a repository's `.gitignore` | U | follows the set of reachable pattern positions: at most (p + 1)(s + 1) steps for a pattern of length p and a name of length s | `LeanTests/RepoHardening.lean` `globTiming`, `globAgrees`; fuzz target `ignore-glob`; proved: `IdeilProofs.Project.Ignore.globName_eq_ref` (agrees with the plain backtracking definition `globNameRef` on every pattern and name), `globStep_length` (each step's state has p + 1 cells; the number of steps is read in the code) |
| `Ideil/Core/Regex.lean` `compile`, `scan` | a find pattern (L) against buffer lines (U) | L / U | a compiled program of at most 50,000 instructions (`maxProg`, else "pattern too large"); 2,000,000 machine steps per line (`stepBudget`); 100,000 matches; a Pike machine, so no backtracking | fuzz targets `regex-bounds`, `regex-reference` (against a plain matcher on short inputs) |
| `Ideil/Term/Vt.lean` `feed` | the output of any program in the terminal | U | at most 16 CSI parameters, each saturating at 65535; an OSC payload of at most 4096 bytes; at most 2000 rows of scrollback at every moment (`scrollbackCap`: a ring, in which a new row takes the place of the oldest at a constant cost) | fuzz targets `vt-chunks` (a whole feed equals the same bytes fed in chunks), `vt-shape` (the cursor inside the grid, every row as wide as the grid, the scrollback within its bound); `LeanTests/Unit.lean` (`vt: the scrollback never holds more than its 2000 rows, at any step`); `tests/scenarios/terminal_scrollback_bound.txt`; `tests/pty/test_stress.py` `test_terminal_endless_output_memory_bound` (a program that prints without end: the memory of the app does not grow) |
| `Ideil/Term/Input.lean` decoder | terminal input (keys, paste) | L | string control sequences dropped (S-22 of `SECURITY.md`) | fuzz targets `input-chunks`, `input-answers`, `color-reply` |
| `Ideil/Term/Encode.lean` `paste` | text pasted into the terminal panel (copied from a web page or a file) | U | each `ESC` sent as `␛`, no C1 control sent; under bracketed paste each other C0 control but a tab and the line ends and DEL sent as its picture, one end marker, the last bytes (S-14 of `SECURITY.md`) | fuzz target `paste-controls`; `LeanTests/TerminalUntrustedText.lean` `paste` |
| `Ideil/Lang/` lexers, `Ideil/Lang/MathScan.lean`, `Ideil/Lang/TexUnicode.lean` | buffer text, comments, docstrings, Markdown | U | each scanner works line by line with its carried state | fuzz targets `lexers`, `lean-rescan` (an incremental rescan equals a full one), `math-scan`, `tex-unicode` |
| `Ideil/UI/Markdown.lean`, `Ideil/Lang/MarkdownLex.lean` | `.md` files | U | — | fuzz targets `markdown`, `markdown-inline` |
| `Ideil/Core/Url.lean`, the web jump's decoder | request paths, links | U | malformed input decodes to nothing or stays unchanged | fuzz targets `url-roundtrip`, `url-decoders`, `web-jump`, `web-gate`, `web-location` |
| `Ideil/Project/Serve.lean` request, path and range parsing, the answer of a file | HTTP from any local process | U | S-2 and S-3 of `SECURITY.md`: one piece of 64 KiB of a file in memory for each answer, and for the policies of pages one page head of 16 MiB at once in the process (with the copy that its hashing makes); a file's size from its metadata, so no file is too large to serve | `LeanTests/ServeHardening.lean`; fuzz targets `serve-request`, `serve-resolve`, `serve-range` |
| git status and hunks | `git` output in a trusted folder | P | — | fuzz targets `git-status`, `git-hunks` |
| toolchain names | `lean-toolchain` | U | S-9 of `SECURITY.md` | `LeanTests/RepoHardening.lean` `toolchainNames`; fuzz target `toolchain` |
| build output | `lake` and `lean` output | P | — | fuzz target `build-output` |
| `Ideil/Edit/Diff.lean` `diffWith` | a buffer against its file or `HEAD` | U | at most 4,000,000 cells of the longest-common-subsequence table, past that a positional diff | fuzz target `diff` |
| `Ideil/UI/Image.lean` `probe?`, `App.Files.readImage` | an image file the user opens (read once, whole, at most 64 MiB by `readUser`), its first 128 KiB (`probeBytes`) for the header | U | explicit size checks, a zero size refused; a header over 16,384 pixels on a side or 64 Mpx in all (`Image.withinBudget`) refused before anything is decoded, so the GUI never decodes more than 256 MiB of pixels for one picture; the mask store evicts past 64 MiB or 2048 entries and refuses a mask over 16 MiB (`IdeilGui.MaskStore`; proved to stay within both caps, `IdeilProofs.Gui.MaskStore`) | fuzz target `image-probe`; `LeanTests/ImageSource.lean` (a 40000×40000 header refused) |
| `Ideil/UI/ImageManifest.lean` `parse` | the `manifest.json` beside an image | U | at most 16 MiB (`readControl`); nesting at most 8, strings at most 64 KiB, integers of at most 15 digits, at most 65,536 files, no repeated key, nothing after the value; in the current format no key outside the format's list, and the check of a motion's files linear in the number of entries whatever key count it records; refused as a whole otherwise | fuzz target `image-manifest`; `LeanTests/ImageSource.lean` (a motion of 999,999,999,999,999 keys refused) |
| `cadview/CadView/Scene/Decode.lean` `CadView.Scene.decode` | a scene file that the CAD worker writes from the code of the opened folder (`docs/design/cad-scene-format.md`) | P | at most 64 MiB, refused before it is parsed; counts and lengths are 32-bit and each capped before anything is allocated (2^20 vertices, 2^21 triangles, 65,536 faces and edges, 2^20 points, tags of 256 bytes, a message of 64 KiB), and the bytes the header's counts need are checked against the file first; every index below the vertex count, every number finite, every point in the box, no repeated identifier, a deviation that is finite and not negative; text without control characters, direction controls or line or paragraph separators, and without a character of IDEiL's three classes of characters that show as nothing or as an empty glyph (the characters that the editor flags, the default-ignorable code points, U+2800 and U+FFF9–U+FFFC; the message may keep the joiners and variation selectors of emoji); tags also without private-use code points or noncharacters (other look-alikes stay allowed: other spaces, combining marks, unassigned code points); nothing after the message; at most about twice the file's size in memory | fuzz targets `cad-scene-decode` (an accepted file is well formed and canonical), `cad-scene-roundtrip`; `LeanTests/CadScene.lean` (one refusal for each check and each refused class of characters, counts of 2^32 - 1, the text rule against IDEiL's three classes of characters, over every code point); the extreme inputs of `ideil-fuzz` (the largest scene each cap allows, and 262,144 faces or edges under raised caps for the check of the identifiers, timed) |
| `Ideil/Project/CadWorker.lean` `readFile`, `Session.fetch` | the CAD worker's answers and the files it writes from the code of the opened folder (`docs/design/cad-worker.md`) | P | only the hash of an answer, 64 lowercase hex digits; the file read relative to the held folder's descriptor, a regular file, no link, without blocking, at most 64 MiB (scene) or 16 MiB (picture) + 1 byte; its SHA-256 compared with the hash; a picture's frame thirteen finite numbers, positive half width and matching pixel width, unit axes checked against the requested camera, scene hash and one binary digit per scene point (at most 2²⁰); a solid's range kept only when it is a range of the document; the file of a refused answer removed; a missing file asked for again at most 3 times; a scene or a picture bounded in time (30 s), the list of solids (20 s), the elaboration (300 s) and the hand-over of a text (10 s), each enforced by ending the worker | `tests/engine/run.sh` lane `cadworker` (an altered file, a missing file, names that are not hashes, a late answer, a worker that stops reading its input) |
| `Ideil/Engine/CadAnswer.lean` `positions`, `answer` | the records of `#cad` in the folder's own environment (offsets) and the CAD requests | P | one pass over the text for all offsets; an offset past the end or inside a character has no range; a picture of 1 to 1024 pixels each way; only a recorded solid is evaluated, through entry points whose module and type are checked | `tests/engine/run.sh` lane `cadworker` (CRLF document, a constant that no `#cad` recorded) |
| `IdeilGui/Ndof/Descriptor.lean`, `Reader.lean`, `c/ideil_gui_ndof.c` | a multi-axis device, including its name and descriptor | U | four slots, 64 reports, 257 bytes per report, 4096 per descriptor. Cut reports do not move controls. Both stacks stop at 16 levels. A field has at most 32 bits. A count or usage list stops at 256 and a table at 1024 fields. Only printable ASCII remains in the name. `Camera.lean` limits each axis to 350 counts, integrates at most 50 ms per frame and projects at most one resulting view per batch. | `LeanTests/SpaceMouseCamera.lean`, `LeanTests/SpaceMouse.lean`, `tests/build/ndof_ring.c`, fuzz target `ndof-descriptor` |
| `IdeilGui/Ndof/Replay.lean` | a recorded report file | U | regular files only through `readControl`, 1 MiB, 16384 lines, 600 bytes per record, monotonic times and lengths checked against the table | `LeanTests/SpaceMouse.lean`, fuzz target `ndof-replay` |
| `IdeilGui/CadGpu.lean` `drawView` | triangles and edges from the CAD worker | P | the bounded scene decoder checks every index before the GUI gets the arrays. Mesh size is checked before conversion. The GPU holds at most 8 meshes of at most 64 MiB each, 256 MiB in all. The native pass checks all indices and sizes again, and the marked runs of each draw (at most 4096 of a kind) against the mesh. Targets are at most 4096 pixels per side. An unavailable pass or a refused mesh gives the CPU path with a reason. | `LeanTests/CadViewGpu.lean` (truncated scene, reduced cap and unavailable pass), `LeanTests/Pass3DGpu.lean` (native refusals) |
| `Ideil/UI/App/Cad.lean` `answer`, `checkPicture`; `Ideil/UI/RunCad.lean` `shownWords`, `solidName`; `Ideil/UI/CadPane.lean` `Overlay.of`, `segments` | the CAD worker's answers as the CAD view takes them from its session (`docs/design/cad-view.md`) | P | only through `Session.fetch`, `Session.solids` and `Session.isCurrent` (the bounds of the row above); a picture taken only when its PNG header's width and height are the size asked (96, 160 or 384), read from the header before anything decodes it, and when its bytes and pixels are within the picture store's bounds (`ImageSource.maxInput`, `Image.withinBudget`); a scene decoded by the bounded decoder in the request's task, never in the GUI's frame; the edges projected once per scene and basis, at most 65,536 segments drawn in each view, so two views side by side keep the frame inside the GUI's op store; the worker's words on one row of their own after `CAD worker:`, at most 300 characters, made visible-safe; the solids named by their line or the last part of their name (at most 40 characters, visible-safe) in the solids row only, and by their line or place in the view's status; a picture taken into the picture store only while it is current; an answer for another version dropped | `LeanTests/CadView.lean` `refusals` (a hash that does not match, a name that is not a hash, a picture over the session's cap and over the picture store's, a frame refused, wrong axes or pixel width, marks missing, extra, malformed or for a different scene or version, a missing file, a header of another size), `versions`, `labels`, `capped` |
| `Ideil/Project/BundledReach.lean` `search`, `reaches`, `sourceOf` | the `import` lines of a project's sources, read when the built-in engine opens a file of a project with its own copy of the CAD view library, and in an installed app before a build | U | at most 20,000 modules (more count as reaching the library in the built-in engine, the careful answer; Build then runs the toolchain's Lake), at most 256 KiB of each source, regular files only, a link read as the file it leads to and its text never shown, a module of Lean's own library not followed, a name with an empty component or a `/`, `\` or guillemet in one never made into a path | `LeanTests/CadView.lean` `embedded`, `LeanTests/PrivateLake.lean` `needs` |
| `Ideil/Engine/CadPrepared.lean` `clean` | the app's own cache folder of private Lakes, which it empties of those that no installation uses | I | only a real folder directly in the cache folder whose name has exactly the form that the app gives, with the record of a launcher that is gone or changed; never one that a run holds or a program runs from; moved aside in the same folder before it is removed, no link followed (`Rt.IO.removeAll`); at most 4096 entries listed | `LeanTests/PrivateLake.lean` `folder`, `tests/engine/cad_hosts.py` `prepared-lakes` |
| `Ideil/Project/Tree.lean` `walkWith`, `Ideil/Project/BuildVerify.lean` `walk` | the folders of the opened project; the app's own bundle | U / I | the walk: at most 20,000 files listed, 200,000 entries looked at in all (folders and entries left out count), 12 levels; Verify This Build: at most 200,000 entries; a folder's listing reads no more names than are left of the budget (`Rt.IO.listDirMax`), so one huge folder costs no more than the budget | `LeanTests/TreeWalks.lean` (a wide folder: the budget stops the walk and says so, folders count) |
| settings, session, theme and recipe files | the user's own files (L), the session (I) | L / I | bounded readers with a default on failure (S-18 of `SECURITY.md`); values clamped | fuzz targets `settings-config`, `settings-theme`, `settings-theme-file`, `settings-recipe`, `theme-import`, `trust-records` |
| `scripts/figure-audit.sh` | output path and duplicate module markers | L / I | The script creates a fresh folder at the requested path, including any newlines. A marker holds only an earlier folder number or the omission flag. The script validates the marker and builds the removal path under the same output root. | `bash scripts/figure-audit.sh --selftest` (sibling files, malformed markers and failed copies) |
| recovery copies | IDEiL's own copies of unsaved text | I | a header of at most 16 KiB (`Ideil/UI/BackupText.lean` `maxHeaderBytes`); a copy larger than a copy can be is refused | fuzz target `recovery-name` |
| `Ideil/Engine/Protocol.lean` | the worker's lines (I); the header of an opened `.lean` file (U) | I / U | — | fuzz targets `worker-lines`, `import-key` |
| a project's TeX macros, image source records | files in the opened folder | U | S-28 and S-30 of `SECURITY.md` | fuzz target `tex-macros` |
| formulas | TeX in opened files | U | S-25 of `SECURITY.md` | `LeanTests/MathCost.lean` |
| `Ideil/Rt/Interp/` | the Lean IR of the user's code | U | 10,000,000 steps of fuel and a call depth of 4000 (`Ideil/Rt/Interp/Env.lean`) | — |

Every whole-file read of a file the user opens goes through `Rt.IO.readUser` (at most 256 MiB, S-29 of `SECURITY.md`), and
every control file read before trust through `Rt.IO.readControl` (S-18).

## 3. Random inputs: `ideil-fuzz`

`ideil-fuzz` (`LeanTests/FuzzMain.lean`, the harness and targets in `LeanTests/Fuzz/`) feeds random
byte strings to the parsers and pure helpers above and checks each answer against an oracle:

- **round trips**: decode after encode, parse after print;
- **differential**: a fast path against a reference (the regex machine against a plain matcher, an
  incremental rescan against a full one, a chunked terminal feed against a whole one);
- **invariants**: spans ordered and inside their line, the terminal's cursor inside its grid, a
  resolved path without a `..`, `.`, empty or NUL segment, a range inside its file.

A check also fails when the code under test panics: an out-of-range `a[i]!` or a `get!` on `none`
prints a message on Lean's standard error and goes on with a default value, so the harness points
standard error at a buffer while the check runs and counts anything written there as a failure.
The generators write bytes biased towards each target's grammar; a target that needs parameters
(a grid size, an edit, a chunking) reads them from the input's first bytes, so one shrinker and one
fixture format serve every target. Before every run the harness checks itself on planted defects
(the `planted-*` targets).

| Run | What | When |
|---|---|---|
| the `fuzz` stage of `scripts/qa.sh` | the stored cases of `tests/fixtures/fuzz/` replayed, then every target at seed 7, 2,000 inputs each (scaled by the target's weight); a failing input is shrunk and written under the run's log folder, never into the tree | every full suite run |
| `bash scripts/fuzz-long.sh [SECONDS]` | fresh random seeds and inputs four times as long, until the time is up (600 s by default); every seed is printed, each failing input shrunk and written to `tests/fixtures/fuzz/<target>/` | on request |
| `ideil-fuzz --list` | the targets, a line on each | on request |

`LeanTests/Fuzz/Extreme.lean` adds fixed extreme inputs, each with a time limit (1 s for the strict
ones, 5 s otherwise): a line of 20,000,000 code points in the editor, the display map, the scroll
clamp, the brackets, the indent guides and every lexer; 100,000 nested `/-`, `$`, braces, `>` and
50,000 nested `\frac{`; 20,000 `[` and `<a` in Markdown and in its highlighting; a regex nesting of
10,000 (compiles) and 100,000 (refused); `(a*)*b` against 100,000 `a`; a glob of 20 stars against
40 characters; a CSI of 100,000 parameters, an OSC of 1 MB and 1 MB of wide characters in the
terminal; formulas past LeAnTeX's limits.

## 4. When a process ends badly

| What ends | What IDEiL does | Kept by |
|---|---|---|
| the editor itself (a crash, a kill) | while recovery copies are on and their folder can be written, an unsaved buffer's copy is written about 1 s after its last change (`Ideil/UI/App/Files.lean`; where and how: S-11 of `SECURITY.md`); a quit asks about every buffer whose current text is in no copy written and read back; the terminal editor's fatal-signal handler writes the copy too (`c/ideil_term.c`) | `tests/pty/test_crash.py`; `LeanTests/LocalHardening.lean` `recovery`, `recoveryChecks` |
| a save (a crash, a full disk, a power cut while it writes) | the new text is written beside the file and flushed to the disk before it takes the file's name in one step, so the file holds its old contents or all of the new ones; a new file likewise takes its name only when its text is complete and on the disk, and only while the name is still free, so its path holds nothing or all of the text (on a volume without an exclusive rename it is created at its name and can be left partly written); on a volume without a real exchange of names, a write by another program in the short time between the save's last look and its rename is replaced by the new text; a save cut off before the rename leaves its fresh file `.<name>.<clock>-<n>.save` beside the path, which nothing removes; a file that is written in place (a hard link, a folder IDEiL cannot create in) can be left partly written (S-32 of `SECURITY.md`). The promise is about IDEiL's own write: a change is detected only between IDEiL's load and its write, so a program still writing the file after that is cut off from the path by a Save or a Replace in Files that replaces the file (its later output goes to the removed file), and for a hard-linked file written in place its next write can land inside the new text | `LeanTests/SafeSave.lean` |
| the engine's worker | the supervised engine's watchdog starts a new worker; the diagnostics shown before stay, marked stale, until the file is checked again; an unsaved edit is kept and elaborated by the new worker | `LeanTests/DocumentPool.lean`; `tests/engine/watchdog.sh`; `tests/pty/test_verdict_currency.py` |
| a child that does not answer | timeouts: git 5 s (`Ideil/Project/Git.lean`), Lake's lookups 10 min (`Ideil/Project/Engines.lean`), the second checker 30 s (`Ideil/Kernel/Verify.lean`) | — |
| a build | it runs in a process group that ends with the editor however the editor ends (S-19 of `SECURITY.md`) | `tests/pty/test_child_fds.py` |

Undo and redo each have a budget of 2,000,000 lines (`Ideil/Core/Undo.lean` `lineBudget`).
If the newest step exceeds the budget, its stack keeps that step alone. This permits a complete
undo or redo of a large edit. The terminal keeps 2000 scrollback rows and the image store 64 MiB.

## 5. Known limits

- The C and Objective-C layer (`c/`, each file under 100 lines, listed in `PURITY.md`) runs under
  memory checkers only in the tests that `scripts/native-check.sh` starts (next section). There is no
  build with the thread checker, and no fuzzing at the C level. The C files parse very little; the
  HTTP, terminal and LSP parsing is all in Lean.
- `ideil_sys_write` (`c/ideil_sys.c`) relies on its Lean callers to pass an offset within the array;
  it does not check the offset itself.
- The random inputs are biased towards each grammar and carry no coverage feedback: a target
  without a failure has passed the inputs that were run, nothing more.
- IDEiL sets no memory limit on its own GUI process; the engine's workers have the watchdog's.
- A removal of a folder tree (`Ideil.Rt.IO.removeAll`) stops at the first folder it cannot read or
  entry it cannot remove, with an error that names the removed path, and leaves the rest of the
  tree; it follows no link in the tree or at the removed path, also when the path is spelled with
  trailing slashes, and refuses a path whose last component is `.` or `..` (S-35 of
  `SECURITY.md`). The scripts' `rm -r` and `shutil.rmtree` are kept safe only by the rule that no
  operand ends in a slash, `.` or `..`.
- The rows of §2 and §4 with `—` under "Kept by" have no test of their own.

## 6. The memory checkers

`scripts/native-check.sh` runs tests that exist against a second copy of their programs, in which
the files of `c/` are compiled with two checkers of the system's clang (macOS only): the address
checker (a read or write outside a block, a use after free) and the undefined-behaviour checker (an
overflow of a signed number, a bad shift, a misaligned access, a null pointer used). It runs before a
release and after a larger change of `c/`, not in each gate. `--plants` shows that the checkers
report: a read past an array, one past the end of a `ByteArray`, and a signed overflow, each planted
in a scratch copy.

- **The ordinary build is untouched.** The lakefile has no target for the checked copies.
  `scripts/NativeCheck.lean` reads the commands that Lake recorded, adds the checkers' flags, and
  writes to `.lake/checked`. Each run compares the sums of the ordinary programs, libraries and
  objects before and after, and the product must not name the checkers' library.
- **Stages.** The ring buffer of device reports, on synthetic reports (`tests/build/ndof_ring.c`); the
  runtime layer; the unit suite; the stub suite; the 3D pass offscreen on the GPU; the native view in
  its hidden window; the terminal editor's tests of raw mode, the pseudo-terminal, signals, spawning
  and recovery copies; engine lanes on plain fixtures, with the worker and the shared runtime; six
  scripted flows of the whole interface in a hidden window (menus, find, window size, a picture,
  glyphs, a web page). No window is shown, no device is opened and no real input is sent.
- **Any report fails the run.** There is no list of exceptions. One check of the stub suite measures
  the program's own memory, which the checkers enlarge; its failure alone is noted and not counted.
- **Lean's arrays and strings.** Their memory comes from the allocator of Lean's runtime, which the
  address checker does not know. For the checked copies `tests/build/checked_lean.h` hands the C code
  a copy of the bytes in a block of exactly their size, so a read past the end is reported. A write
  past the end of an array that the C code makes itself is not.
- **Not covered:** leaks (the system has no leak checker for this), data races, the memory of Metal,
  and the code of Lean, its runtime and Apple's frameworks, which is not compiled with the checkers.
  The calls to a connected device run in no stage.
