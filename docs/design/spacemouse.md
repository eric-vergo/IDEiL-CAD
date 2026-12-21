# SpaceMouse input

The product has a direct HID reader. The GUI loop does not start it. The switch in
`~/.config/ideil-cad/config` is `spaceMouse = on` by default. Set `spaceMouse = off` to
disable input. Axis and button conventions are **not yet confirmed on a device**.

## From a CAD tab to a reading

Call `IdeilGui.Ndof.Reader.sync` with the session, backend, `State.cadViewOpen` and
`State.configSaved.spaceMouse`. The pure function `action` starts a reader only with a view open
and the switch enabled. It stops the reader when the last view closes or the switch goes off.
Use false for the open flag on exit. Start also polls. Fold the returned inputs into the
returned session with `Reader.feed`, checking button changes after each input, even if press
and release share a frame. `Reader.current` selects the first ready device or the first
connection attempt. Only `State.activeCadView?` should respond to movement.

`Ideil.UI.Ndof.Reading` gives the device name, current displacements in the order X, Y, Z,
Rx, Ry, Rz, held button usage numbers and the time of the latest control report in monotonic
microseconds. Native times measure uptime at receipt. Replay times start at the beginning of
the recording. Compare times only within the same source and session. Inputs from different
slots do not share axes. An unplug forgets its slot. On a gap, clear the controls.

Use `Status.text` on the CAD view's information line. No device gives no message. Exclusive
access gives “The 3Dconnexion driver is using the SpaceMouse. Quit 3DconnexionHelper to use it
here.” The code means another program has exclusive use. It does not identify that program.
The helper held the tested SpaceMouse Pro exclusively, even with access granted. A system
refusal has its own message. The reader accepts reports during exclusive use and changes the
status to connected on the first valid report. The app never stops or starts the helper.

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
produces bytes in the same format. The first line is `# ndof-reports 1`. Headers include
`# device product="…"`, `# descriptor` with lower-case hex and `# open-device` with a
32-bit hex result. Extra keys are ignored. Each report gives `r`, seconds with six fractional
digits, report number, length and lower-case hex bytes, separated by spaces. A nonzero
`status=0x…` preserves a failed callback without applying it. Require nondecreasing times
and the declared length. Drop a leading byte only if it equals the report number and the
length exceeds the descriptor payload by one. Both fixtures in `tests/fixtures/ndof/` use
synthetic reports. Only the split descriptor comes from the device.

## Alternatives and hand test

A seize would prevent other applications from using the device and cannot override a seizure.
A driver bridge would require a separate licensing and signing decision. The installed
navigation server `3DxNLServer` is outside this direct input path. No vendor library is loaded.

Only a hardware test with the product can establish whether macOS requests Input Monitoring,
whether reports resume after the helper quits without another open, the report numbers and
lengths (including the leading byte), neutral and held behavior, the signs of all axes, the
buttons and the effect of reconnecting the helper. A test build cannot establish these facts.
