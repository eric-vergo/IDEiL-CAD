# Checks by hand on a real bundle's terminal editor

What a person checks by hand on `dist/ideil`, the terminal editor that `scripts/bundle-app.sh` writes
beside `dist/IDEiL-CAD.app` (`docs/MAC-APP.md`, "The terminal editor"). The scripted tests use a stand-in
bundle made from the test build (`tests/pty/test_terminal_beside_bundle.py`); these checks use the
real product build, its signature and its links.

## Set-up

1. In a terminal, in the IDEiL checkout (`cd` into it), build the product and the bundle (check 1).
2. Do the checks in order, in the same checkout. Each check says what to do, what to look for, and
   what "pass" means. Answer by number.

The product build reads and writes your usual IDEiL settings unless the shell is isolated: checks 5
to 7 source `scripts/home-isolate.sh` first, as the line says.

## The checks

1. **The bundle builds.** Run
   `lake build ideil-product ideil-gui-product ideil-engine ideil-engine-rt ideil-engine-lib && bash scripts/bundle-app.sh --no-docs --no-generator`.
   Pass: the output holds a line with the words "runs the bundle's worker" (from
   `scripts/build-manifest.py beside`) and a line that starts `provenance: PASS`.
2. **The provenance check alone.** Run `bash scripts/bundle-app.sh --provenance-only`. Pass: the output
   holds a line that starts `provenance: PASS`.
3. **The links.** Run `ls -l dist/`. Pass: `ideil-engine`, `ideil-engine-rt`, `libideil_engine.dylib`
   and `lean-libs` are four symbolic links, each with a relative target that starts
   `IDEiL-CAD.app/Contents/` (no `/` or `..` at the start of a target).
4. **The signatures.** Run `codesign --verify --strict dist/IDEiL-CAD.app/Contents/MacOS/ideil-engine`, then
   `echo $?`, then `codesign -dv dist/ideil`. Pass: the first command prints nothing and the status is
   `0`; the second prints the signature (an `Identifier=` line and a `Signature=` or `Authority=` line,
   not "code object is not signed at all").
5. **Beside the bundle: the supervised worker.** In a bash shell, from the checkout:
   `source scripts/home-isolate.sh`, then make a scratch project:
   `mkdir -p /tmp/bundled-terminal && cp lean-toolchain /tmp/bundled-terminal/ && printf 'theorem t : 1 + 1 = 2 := rfl\n' > /tmp/bundled-terminal/A.lean`,
   then run `dist/ideil /tmp/bundled-terminal/A.lean`. Pass: the status bar says `supervised idle`, the
   tab reaches the double tick, and in another terminal `ps -ax -o command= | grep ideil-engine-rt`
   shows the worker as `…/dist/ideil-engine-rt … dist/libideil_engine.dylib`. Quit the editor.
6. **Moved away from the bundle.** Run `mkdir /tmp/alone && cp dist/ideil /tmp/alone/`, and in the
   shell of check 5 `/tmp/alone/ideil /tmp/bundled-terminal/A.lean`. Pass: the message line says
   `Supervised engine unavailable (ideil-engine (the engine worker) not found beside this program): using the embedded engine.`
   (followed by what differs), once (it does not come back after another message), and `ps` shows no
   `ideil-engine-rt` worker. Quit the editor.
7. **A copy of the folder, with a space and a non-ASCII letter in its name.** Run
   `cp -R dist "/tmp/dist copy é"`, and in the shell of check 5 `"/tmp/dist copy é/ideil" /tmp/bundled-terminal/A.lean`.
   Pass: as in check 5, the status bar says `supervised idle` and the worker is
   `/tmp/dist copy é/ideil-engine-rt …`.

Remove the scratch folders: `rm -rf /tmp/bundled-terminal /tmp/alone "/tmp/dist copy é"`.
