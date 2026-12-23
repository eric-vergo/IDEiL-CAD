/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Settings and Files" =>
%%%
tag := "settings"
htmlSplit := .never
%%%

IDEiL has no settings dialog. IDEiL remembers by itself what you change in the window. These are
the sizes of the panes, which panes are shown, the math preview and the rebuild of the blueprint on
save. What you choose explicitly is a command.

IDEiL keeps everything that it remembers in small
text files under `~/.config/ideil-cad/`. You can read, edit, copy to another machine or delete these
files. For a single run, {ref "environment"}[environment variables] override them.

IDEiL writes every file whole. It writes the new text beside the file and renames it over the old
one. Thus a crash or a power cut never leaves half a file. If a file is a symbolic link, IDEiL
writes it through the link.

IDEiL writes settings when they change, not only when it quits. A `kill` (SIGTERM), a closed
terminal (SIGHUP) or an interrupt (SIGINT) also makes IDEiL write the settings, and the open tabs,
before it ends.

# The Settings File
%%%
tag := "config-file"
%%%

`~/.config/ideil-cad/config` holds the layout of the window and a few switches, one `key = value`
for each line. IDEiL writes the file two seconds after the last change, when it quits and when a
signal tells it to end (see above). It reads the file at start. IDEiL skips unknown keys and bad
values. Thus IDEiL always starts, also with an old or hand-edited file. This is a typical file:

```
version = 1
sidebarWidth = 28
infoWidth = 40
panelRows = auto
sidebar = on
infoview = off
mathPreview = on
sidebarWidthPt = 196
infoWidthPt = 280
```

:::table +header
* * Key
  * Value
* * `version`
  * the format of the file, `1`
* * `sidebarWidth`, `infoWidth`
  * the width of the side bar and of the infoview in columns, used in the terminal. The app writes
    the same value for its default font.
* * `panelRows`
  * the height of the panel in rows, or `auto` for the rule of the panel itself. In the terminal,
    the rule is a third of the window, at most ten rows. In the app, it is a third of the window
    when the window opened. The app keeps this height when the window changes size.
* * `sidebar`, `infoview`
  * `on` or `off`. This sets if the side bar and the infoview are shown.
* * `chrome`
  * `on` or `off`. This sets the VS Code style chrome (title row, activity bar, breadcrumbs,
    status items). The default is on in the app and off in the terminal.
* * `splitWidth`
  * the width of the right editor group in columns, if you moved the border
* * `sidebarWidthPt`, `infoWidthPt`, `panelHeightPt`, `splitWidthPt`
  * the same sizes in points. The app keeps them across zoom levels.
* * `mathPreview`
  * `on` or `off` for {ref "math"}[the math preview]. The default is on.
* * `smoothScrolling`
  * `on` or `off` for {ref "smooth-scrolling"}[smooth scrolling] in the app. The default is off,
    as for `editor.smoothScrolling` in VS Code.
* * `spaceMouse`
  * `on` or `off` for SpaceMouse input in a CAD view. The default is on. The axis and button
    conventions are not yet confirmed on a device. Use *CAD: Toggle SpaceMouse* in the command
    palette to change and save the setting. The first CAD tab starts the reader and the last
    one closing stops it. Only the focused view moves. Metal allows free rotation. With a CPU
    picture the view stays upright and shows the edges while you turn.
* * `ring1`, `ring2`, `ring3`
  * the commands of the three rings of a CAD view, which open with Ctrl+Shift and the left, middle
    or right mouse button. A value is a list of up to eight names with commas between, clockwise
    from the top, such as `cadTop,cadRight,,cadFit`. A name is the one in the feature list
    (`cadTop`, `cadDrawLine`). A place without a name stays empty. When a name is of no
    command, its place is empty and the status says so as the ring opens. Without the key, the
    ring has its default commands.
* * `ringRadius`, `ringButtonSize`, `ringDeadZone`, `ringLabelSize`, `ringIconSize`,
    `ringShadowBlur`
  * lengths of the rings in points: the radius to the middle of a button (92), the diameter of a
    button (36), the distance from the press at which a stroke counts (14), the size of the name
    (12), the size of an icon (18) and the blur of the shadow (8). IDEiL uses the nearest value
    that fits when a number is too small or too large.
* * `ringTrack`, `ringBorder`, `ringOpacity`, `ringBackdrop`
  * the band behind the buttons (1 or 0, the default is 1), the width of the border of a button in
    points (1), the opacity of a ring in percent (100), and how much the view behind it darkens in
    percent (0)
* * `ringDelay`, `ringAppear`
  * times of the rings in milliseconds: from the press to the ring (160), and how long the ring
    takes to appear (90). A stroke before the ring shows counts too.
* * `blueprintAutoRebuild`
  * `on` or `off` for {ref "blueprint-freshness"}[the rebuild of the blueprint on save]. The
    default is on.
* * `askToSaveOnQuit`
  * `on` or `off`. This sets if IDEiL asks about files with unsaved changes when you quit
    ({ref "quitting"}[Quitting]). The default is off. Then IDEiL keeps the files as recovery
    copies and restores them at the next start.
* * `enableMultiLinePasteWarning`
  * `auto`, `always` or `never`. This sets if a paste of more than one line into the
    {ref "terminal-panel"}[terminal panel] asks first, as
    `terminal.integrated.enableMultiLinePasteWarning` in VS Code. The default is `auto`: IDEiL
    asks only if the shell did not ask for bracketed paste. With `always`, IDEiL always asks. With
    `never`, IDEiL never asks. {menu}[Do not ask me again] in the question sets `never`. IDEiL
    reads `on` and `true` as `auto`, and `off` and `false` as `never`.
* * `webFrame`
  * IDEiL reads and writes this key back unchanged. IDEiL does not use it.
:::

`IDEIL_CONFIG=<path>` uses another file. `IDEIL_CONFIG=off` does not read or write a config file.

# Files IDEiL Keeps
%%%
tag := "config-dir"
%%%

:::table +header
* * File
  * What it holds
* * `~/.config/ideil-cad/config`
  * the settings above
* * `~/.config/ideil-cad/theme.conf`
  * your saved theme ({ref "theme-file"}[The Theme File])
* * `~/.config/ideil-cad/recent`, `~/.config/ideil-cad/projects`
  * the recent files and the recent folders of the Welcome tab and {menu}[Open Recent…]
* * `~/.config/ideil-cad/sessions/`
  * one file for each folder that you opened, with its open tabs, cursors and layout
    ({ref "sessions"}[Sessions])
* * `~/.config/ideil-cad/commands`
  * the recently used commands of the command palette (at most ten)
* * `~/.config/ideil-cad/scratch`
  * the history of the scratchpad, the last 200 commands
* * `~/.config/ideil-cad/recover/`
  * the recovery copies of tabs with unsaved changes, one for each tab, that only you can read
    ({ref "recovery"}[Recovery of Unsaved Changes])
:::

`IDEIL_HOME=<folder>` moves the folder. IDEiL then keeps every file of the table there, and the
blueprint cache (see below) too. `IDEIL_HOME=off` keeps none of them. But the recovery copies then
go to your temporary folder ({ref "recovery"}[Recovery of Unsaved Changes]).
`IDEIL_CONFIG=<folder>/config` moves the folder in the same way. The other files then go next to
that config file.

You can also move each file on its own, or set it to `off`, with an environment variable:

* {env}`IDEIL_RECENT`
* {env}`IDEIL_SESSION`
* {env}`IDEIL_SCRATCH_HISTORY`
* {env}`IDEIL_THEME`
* {env}`IDEIL_RECOVERY`.

See {ref "environment"}[Environment Variables]. If `IDEIL_THEME=off`, the {menu}[Save] button of
the theme editor writes nothing and says so. If you delete a file, you reset what it held.

IDEiL reads each of these files only if it meets all of these conditions:

* It is a regular file. IDEiL follows a symbolic link to a regular file.
* It holds UTF-8 text.
* It is not larger than its size limit. The limit is 1 MiB for `config`, `commands`, `scratch`,
  `recent`, `projects` and `trust`. The limit is 4 MiB for a session and for `theme.conf`.

If a file does not meet a condition, the message line says once what IDEiL did not read, why, and
what it uses instead. An example is
`theme.conf not read: it is larger than 4 MiB; the default theme is used`. IDEiL then uses the
default.

IDEiL writes each file to a temporary file beside it (`<file>.<pid>-<n>.tmp`). It flushes the
temporary file to the disk and renames it into place. Thus a crash or a power cut leaves the old
file or the new one, never a part. Only you can read the files that IDEiL creates (mode 0600).
IDEiL removes temporary files that belong to an IDEiL process that stopped.

# Without a Settings Folder
%%%
tag := "no-settings-folder"
%%%

IDEiL has no settings folder in these cases:

* `IDEIL_HOME=off`.
* `HOME` is unset, empty or not an absolute path. IDEiL never makes a `.config/ideil-cad/` under the
  folder where it started.

IDEiL then writes nothing outside the files that you edit. Each feature that normally keeps
something says so once, with the reason (`HOME is not set`, `HOME is empty`,
`HOME is not an absolute path` or `IDEIL_HOME=off`). These are the messages:

* The first setting that you change gives "Settings are kept only until IDEiL quits: no settings
  folder (…)".
* {menu}[Trust] in the workspace trust prompt trusts the folder for this run. It says "Trust is
  kept only until IDEiL quits: no settings folder (…)".
* {cmd}[Preferences: Save Theme] says "Theme not saved: no settings folder (…)".
* The Library page says "Downloads are off (no settings folder: …): the links still open".

Recovery copies of unsaved changes still protect against a crash. They go to your own temporary
folder ({ref "recovery"}[Recovery of Unsaved Changes]).

# Caches
%%%
tag := "caches"
%%%

IDEiL keeps the freshness records of the blueprint in `~/Library/Caches/ideil-cad/blueprint/` on
macOS (on other systems under `$XDG_CACHE_HOME` or `~/.cache`). The records are the fingerprints
that the built sites came from. They are only a cache. If you delete them, the next
{cmd}[Blueprint: Open] checks the site against its sources again. {env}`IDEIL_BLUEPRINT_CACHE`
moves them, and `off` keeps them in memory. If {env}`IDEIL_HOME` or {env}`IDEIL_CONFIG` is set,
IDEiL keeps them in `blueprint-cache/` of that folder.

IDEiL keeps the declarations that {cmd}[Blueprint: Extract from Code] reads in
`~/Library/Caches/ideil-cad/autobp/`, with one folder for each project. {env}`IDEIL_AUTOBP` moves
them, and `off` keeps them in memory. If {env}`IDEIL_HOME` or {env}`IDEIL_CONFIG` is set, IDEiL
keeps them in `autobp/` of that folder.

IDEiL keeps what {cmd}[Help: Library] downloads in `~/Library/Caches/ideil-cad/library/`, with one
folder for each item ({ref "library"}[The Library]). {env}`IDEIL_LIBRARY` moves the cache, and
`off` stops the downloads. If {env}`IDEIL_HOME` or {env}`IDEIL_CONFIG` is set, the cache is
`library/` in that folder. Unlike the other caches, this cache holds your copies of the books, with
any changes that you made in them. To remove an item, click its *Remove* button.
