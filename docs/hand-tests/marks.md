# Checks by hand on the marks

What a person checks by hand on the check marks of the GUI (`docs/proved/MARKS.md`). The scripted
suites cover the marks in hidden windows; a hidden window never gains or loses the focus, so what
follows a real change of focus is checked here.

## Set-up

1. In a terminal, in the IDEiL checkout (`cd` into it), build the test GUI: `lake build ideil-gui`.
2. Make a small workspace with one package under `.lake/packages`, outside the checkout:

   ```
   rm -rf /tmp/ideil-marks-hand && mkdir -p /tmp/ideil-marks-hand/W /tmp/ideil-marks-hand/.lake/packages/dep
   cd /tmp/ideil-marks-hand
   cp <checkout>/lean-toolchain . && cp lean-toolchain .lake/packages/dep/
   printf 'name = "dep"\ndefaultTargets = ["Dep"]\n[[lean_lib]]\nname = "Dep"\n' > .lake/packages/dep/lakefile.toml
   printf 'def d : Nat := 1\n' > .lake/packages/dep/Dep.lean
   printf 'name = "w"\ndefaultTargets = ["W"]\n[[require]]\nname = "dep"\npath = ".lake/packages/dep"\n[[lean_lib]]\nname = "W"\nroots = ["W.B"]\n' > lakefile.toml
   printf 'import Dep\n\ntheorem u : d = 1 := rfl\n' > W/B.lean
   lake build
   ```

   (Write the path of your checkout in place of `<checkout>`.)
3. From the checkout, start the GUI on that workspace with the interval of the packages held at
   20 s (a setting the test build reads; a large project such as Mathlib has an interval of that
   size by itself):
   `IDEIL_INPUTS_PACKAGES_FLOOR_MS=20000 .lake/build/bin/ideil-gui /tmp/ideil-marks-hand /tmp/ideil-marks-hand/W/B.lean`.
   Trust the folder if IDEiL asks. Wait until the tab `B.lean` shows the double tick `✓✓`.

The test build reads and writes your usual IDEiL settings, as the installed app does. Each check
says what to do, what to look for, and what "pass" means. Answer by number.

## The checks

1. **The window's focus asks about the imports at once.** With the tick shown, click the terminal
   and run `touch /tmp/ideil-marks-hand/.lake/packages/dep/.lake/build/lib/lean/Dep.olean`. Then
   click the IDEiL window. Pass: within about a second the tab leaves `✓✓` (it shows `⟳` while the
   file is checked again, and the message line says "Checking again: Dep was rebuilt since this
   file was checked"); the tick then comes back.
2. **The control: without a switch, the interval decides.** Wait for `✓✓` again. In the terminal run
   `sleep 5; touch /tmp/ideil-marks-hand/.lake/packages/dep/.lake/build/lib/lean/Dep.olean`, and
   click the IDEiL window before the five seconds are over (so the window is in front when the file
   changes). Pass: the tab leaves `✓✓` within about 20 s of the touch (the interval of the packages
   and one round), with no further click. The periodic round can fall just after the touch, so the
   tab can also leave `✓✓` at once: then wait for `✓✓` and repeat; pass only when one run kept the
   tick for some seconds and every run left it within about 20 s.
3. **Without the pixel chrome there is no focus trigger.** Quit, start the GUI as in step 3 of the
   set-up with `IDEIL_PX_CHROME=off` added in front, wait for `✓✓`, and repeat check 1. Pass: the
   tab leaves `✓✓` within about 20 s of the touch, as in check 2. When it leaves `✓✓` at once after
   the click back, the periodic round may have fallen there: repeat; pass only when one run kept the
   tick for some seconds after the click back and every run left it within about 20 s.
4. **A rebuilt import in a folder that is not trusted says nothing of a check.** Quit, and start the
   GUI as in step 3 of the set-up. Wait for `✓✓`. Then run the touch of check 1 and, at once,
   open Workspace: Manage Trust and choose Stop Trusting (so that the folder is not trusted when the engine restarts). Pass:
   when the status bar's engine item reads `restricted`, its hover does not say "Checking again". Trust the folder
   again afterwards if you go on.

Quit with Command-Q, and remove the workspace: `rm -rf /tmp/ideil-marks-hand`.
