# SpaceMouse input

The product opens a direct HID reader with the first CAD tab. The switch in
`~/.config/ideil-cad/config` is `spaceMouse = on` by default. Set `spaceMouse = off` to
disable input. **CAD: Toggle SpaceMouse** in the command palette switches it immediately
and saves the choice with the other settings. Axis and button conventions are
**not yet confirmed on a device**.

## From a CAD tab to a reading

`IdeilGui.Ndof.Controller.poll` calls `Reader.sync` with the open tabs and the current
setting. The pure function `action` starts a reader only with a view open and the switch
enabled. It stops the reader when the last view closes or the switch goes off. The window
also stops it on exit. Start includes a poll. The controller folds the batch with
`Reader.feedAt`, checking button changes after each input, even when press and release share
a frame. `Reader.current` selects the first ready device or the first connection attempt.

A hidden tab keeps the reader running. Only the active CAD tab can move, with a scene,
room for its view, a trusted folder and focus in both the editor and the window. An overlay
or a mode other than normal suspends steering. The loop keeps draining reports. On a change
of focus or tab, including dismissal of an overlay, the first poll updates the connection
and held buttons only. Movement needs a fresh report. A held button must be released and
pressed again before it acts.

`Ideil.UI.Ndof.Reading` gives the device name, current displacements in the order X, Y, Z,
Rx, Ry, Rz, held button usage numbers and the time of the latest control report in monotonic
microseconds. Native times measure uptime at receipt. Replay times start at the beginning of
the recording. Compare times only within the same source and session. Inputs from different
slots do not share axes. An unplug forgets its slot. On a gap, clear the controls.

The CAD information area shows `Status.text`. No device gives no message. Exclusive
access gives “The 3Dconnexion driver is using the SpaceMouse. Quit 3DconnexionHelper to use it
here.” The code means another program has exclusive use. It does not identify that program.
The helper held the tested SpaceMouse Pro exclusively, even with access granted. A system
refusal has its own message. The reader accepts reports during exclusive use and changes the
status to connected on the first valid report. The app never stops or starts the helper.

## Camera and controls

`IdeilGui.Ndof.mapping` is the table used by both drawing paths. The conventions are
**not yet confirmed on a device**. They follow Blender's X, −Z, Y translation and
−Rx, Rz, −Ry rotation order for raw reports. spacenavd also swaps Y and Z and their
rotation axes, with sign changes. These are direct readings, before any driver remaps them.

| Raw control | Effect |
| --- | --- |
| +X | Move the model right |
| −Z | Move the model up |
| +Y | Zoom in |
| −Rx | Pitch the viewing direction towards screen up |
| +Rz | Yaw the viewing direction towards screen left |
| −Ry | Roll screen up towards screen right on Metal |
| Button usage 2 | Fit |
| Button usages 3, 5, 6 | Top, Right, Front respectively |
| Other buttons | No action |

A press runs the same command as the toolbar. Holding a button does not repeat it.
All standard views include Fit, so the last standard view in a batch wins. A view button
takes priority over motion and cancels the last displacement.

Displacement through 20 counts is neutral. The speed then increases linearly, up to 350
counts. Full travel gives two half widths per second of pan, two radians per second of
turn, or a zoom factor of exp(2) per second. Zoom is bounded to 1/128 through 128 times
the fitted half width. The controller uses elapsed frame time so that report frequency
and batches of reports do not set the speed. It integrates at most 50 ms per frame and
releases each axis after 100 ms without a report for it. A button cannot extend a turn.

Metal rotates freely about the target. On the CPU a turn keeps world z up and pitch stops
at either pole. Roll is ignored. A switch to the CPU preserves the current camera, even a
rolled view, until the next pitch or yaw restores the upright orientation. A switch to
Metal allows free rotation again from the current camera.

A pan or zoom places the existing CPU picture and edges together and clips them to the
view. A change of direction removes the old picture, says “Picture out of date” and
projects the scene's edges immediately. After 200 ms without a further turn the view
requests the latest orientation, first the preview and then the refinement. A request
in flight runs to completion. No other request is sent while it runs. Its result must
still match the view, and the current pause must expire before the next picture starts.

In a hidden CPU run on the two-step sponge in a ball, the cap turned during refinement.
The old picture disappeared within 9 ms of the probe before motion. The new preview
arrived after 3884 ms and the 384-pixel picture after 11742 ms, including the old job.
The 34 drawn frames over the turn and release took 2.63 ms median, 3.21 ms or less each
on the Lean side, including any new projection of the 1020 edges. Through the backend
the median was 16.20 ms and the maximum 24.63 ms. These are observations from one run.

## Native boundary

Only the product GUI links `c/ideil_gui_ndof.c`. It uses IOKit because a direct HID reader needs
no vendor interface. The test GUI, including every hidden instance, links the empty
`ideil_gui_ndof` in `c/ideil_gui_testhooks.c`. The product does not support hidden test mode.
Stub tests use `Stub.replayNdof` or fill `ndofRef` per frame. The manual generates an aborting
link stub. No initializer opens a device.

The main thread handles each job and the default run loop handles its callbacks. The manager
matches Generic Desktop page 1, usage 8. It leaves device opens and scheduling independent.
There are four device slots. More matches are ignored. Each open uses options zero. Both
success and exclusive use register a callback. Stop unschedules and closes the devices and
manager and releases their references. Open, removal and replacement update a separate
change record per slot, so a full report ring cannot hide an unplug. The latest change before
a poll wins. Removal also invalidates queued reports for that slot.

The ring retains the latest 64 reports. Its first pending report wakes the idle GUI. A
report beyond 257 bytes is cut and counted. A cut suppresses the batch because the lost
report could release a button. A full ring counts each discarded oldest report. The snapshot
uses little-endian words. Four 4236-byte change records hold kind, open result, descriptor
length, 128 name bytes and 4096 descriptor bytes. Four more words give drops, cuts, count and
first index. Each 280-byte ring row holds 64-bit time, 32-bit slot, report number and length,
then the report and padding. The Lean thread receives its own copy.

## Reports and recordings

A descriptor is at most 4096 bytes. Only short items are accepted. The global stack and
collection depth each stop at 16. A count or an expanded usage list stops at 256. The table
holds at most 1024 fields of 1 to 32 bits and each report at most 256 payload bytes. Only
input items advance its bit offset. Constant and vendor fields occupy their bits but operate
no controls. A negative logical minimum selects two's complement. The extractor's round trip
for any surrounding bits is `IdeilProofs.Gui.Ndof.Bits.round_trip`. The six Generic Desktop axes give
displacements for both relative and absolute flags. Button usages give a bit set. Reports
0x1C and 0x1D with 16-bit Button fields give lists of nonzero button numbers, one set per
report. A vendor-defined format is ignored.

`Replay.load` reads a single regular file of up to 1 MiB and 16384 lines. `Replay.write`
produces bytes in the same format. The first line is `# ndof-reports 1`. The required headers
are `# descriptor` with lower-case hex and `# open-device` with a 32-bit hex result.
The optional `# device product="…"` gives a quoted name. The reader ignores incomplete
names and extra keys. The writer omits the row for an empty name so that a recording at
either limit still fits. Each report gives `r`, seconds with six fractional
digits, report number, length and lower-case hex bytes, separated by spaces. A nonzero
`status=0x…` preserves a failed callback without applying it. Require nondecreasing times
and the declared length. Drop a leading byte only if it equals the report number and the
length exceeds the descriptor payload by one. Fixtures in `tests/fixtures/ndof/` use
synthetic reports. Only the split descriptor comes from the device. The hidden editor
scripts `cad_controller` and `cad_controller_cpu` use the replay backend and compare
screen pixels as well as the camera. The product has no recording command.

## Alternatives and hand test

A seize would prevent other applications from using the device and cannot override a seizure.
A driver bridge would require a separate licensing and signing decision. The installed
navigation server `3DxNLServer` is outside this direct input path. No vendor library is loaded.

Only a hardware test with the product can establish whether macOS requests Input Monitoring,
whether reports resume after the helper quits without another open, the report numbers and
lengths (including the leading byte), neutral and held behavior, the signs of all axes, the
buttons and the effect of reconnecting the helper. A test build cannot establish these facts.
