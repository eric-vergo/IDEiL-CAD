# Recovery copies, hot exit and safe files

IDEiL keeps a durable copy of every unsaved buffer, restores the copies automatically at the next
start, and quits without a save question when every unsaved buffer has a copy (*hot exit*, as VS
Code's `files.hotExit` default `onExit` does). Around that: unsaved work is never lost without a
word, a project's open tabs and layout come back per project (the session), saving refuses to
overwrite a file that changed on disk, and IDEiL's log files and its readers of other programs'
output are bounded. Where it lives: `Ideil/Project/Recovery.lean` (where copies live and how they are
named, and the marker of discarded copies), `Ideil/UI/BackupText.lean` (the copy's format),
`Ideil/UI/QuitRule.lean` (the quit rule's pure decision), `Ideil/UI/App/Files.lean` (the shell's
writes, `syncRecovery`, `quitChecked`), `Ideil/UI/RunBackup.lean` and `Ideil/UI/RunCore.lean`
(restore and quit in the reducer), `Ideil/Rt/IO.lean` (`writeDurable`, `LineReader`), `c/ideil_flush.c`,
`c/ideil_recdir.c` (the folder held open, a process's start time), `c/ideil_native_window.m` (the
system's quit request),
`c/ideil_errlog.c`, `c/ideil_term.c` (the terminal's crash handler), `Ideil/Project/Session.lean`,
`Ideil/UI/SessionText.lean`, `Ideil/UI/Session.lean`, `Ideil/Project/Document.lean` and
`Ideil/Core/Document.lean`. The `docs/SECURITY.md` rows are S-8 and S-11.

## The problem

1. Text typed and not saved must survive a crash of IDEiL, a kill, a crash of the machine and a
   power cut, up to a bounded delay before the event.
2. After such an event the next start reopens every unsaved buffer, with its text, where it was:
   files, File ▸ New File tabs never saved, and the Scratchpad's input line.
3. A quit keeps unsaved buffers instead of asking, as VS Code does, but only when each of them is
   in fact kept; otherwise the user is asked. Closing one tab with unsaved changes still asks.
4. A copy is read back as untrusted input: a crash can damage it, and anything can be planted in the
   folder. A copy is never written into the project, never through a link, and never where another
   user can read or plant it.
5. A save never overwrites a file that changed on disk without asking, and never writes a buffer
   that failed to load over its file.

## The design

### Where copies live and how they are named

Copies live in the settings folder: `<settings folder>/recover/` (the settings folder is
`IDEIL_HOME`, else `IDEIL_CONFIG`'s folder, else `~/.config/ideil-cad`), created with mode 0700, each
copy written with mode 0600 and never through a symbolic link. So a copy cannot be committed, synced
or read by another user with the project, and `.gitignore` plays no part.

**One folder for each instance.** Several IDEiL processes can run on one settings folder. Each is
an *instance* (`Recovery.Instance`: the computer's id, its process id, the time that process
started, read with `proc_pidinfo` in `c/ideil_recdir.c`, and eight random hex digits) and writes its
copies only into a folder of its own, `<recover>/inst-<host>-<pid>-<start>-<random>`
(`Recovery.dir`, mode 0700); each copy also names it in its header (`writer`). So two live instances
never write one file, whatever they edit. An instance of this computer counts as running when a
process of its pid exists and started at its recorded time (`Instance.alive`; a reused pid has
another start time). At a start, the copies directly in `<recover>` (written by no instance), those
in a folder whose name is no instance's (below), those of every instance of this computer that no
longer runs, and those of every instance of another computer are offered
(`Recovery.restorableFolders`); a live instance's copies are never read, restored or removed by
another instance of its computer. The restoring instance writes its own copy of each restored
buffer and only then removes the old one (`clearRecovery` keeps a restored copy until its own copy
is written and read back), and an ended instance's folder goes with its last copy; a quit that keeps
no copy removes the instance's own folder (`Recovery.releaseOwn`).

**A settings folder that two computers share** (synchronized, or on a network volume). Whether a
process runs is decided on this computer, so without more, computer B would take computer A's live
instance for one that ended, restore its copies and then remove them. So each instance's name
carries its computer's id (`Recovery.hostId`): 16 hex digits of the FNV-1a hash of `ideil-host:` and
the machine's hardware UUID (`gethostuuid`), the same for every user and settings folder on that
computer, stored nowhere, and not the UUID itself (the folder can be synchronized; no host name or
other personal data is in a name). A copy in a folder of another computer (`Recovery.foreignCopy`)
is offered for restore and marked `foreign`, and this computer never removes, sets aside, rewrites
or marks it: the restore does not take it over (`State.restoredCopies`), and its folder stays.
Every removal, setting aside or write of a file or folder under the recovery folder by its path takes
an `Ours` (`Recovery.ours?`: a path that is not a copy in another computer's instance folder, nor such
a folder), whose constructor is private to `Ideil/Project/Recovery.lean`, so code outside that file
cannot make one (`Ours.remove`, `Ours.removeDir`, `Ours.renameExclusive`, `Ours.writeDurable`;
`removeCopy` with the folder of an ended instance it removes after its last copy,
`Recovery.removeCopyFile`, `setAside`, `dropStaleTemp`, the marker and the start's own removals all go
through it). The reach gate holds the code outside that file to it (`LeanTests/Reach/RecoveryRule.lean`):
no declaration outside `Ideil.Project.Recovery` refers both to a recovery function and to a function
that removes, renames, moves to the Trash, writes or changes the permissions of a file by its path,
unless `LeanTests/Reach/Allow.lean` names
it with why its change is not the recovery code's (one: the shell's job dispatcher, whose renames,
moves to the Trash and deletions are the Explorer's, on the files that the user selects: any file,
those under the settings folder's `recover/` too when the user opens that folder as a project, the
user's own action on files). Those functions are found by what they do, not by a list of wrappers:
every function of IDEiL's runtime (`Ideil.Rt`) and of the toolchain from which a removal, a rename, a
change of permissions (`IO.setAccessRights`), a creation of a file or an open to write (`Rt.IO.sysOpen`
with a kind that writes, a handle of the toolchain opened for anything but reading) is reachable, so a
checked save, `Rt.IO.createExclusive` and each later wrapper are included; the Explorer's moves to the
Trash are named. The alternative, a list of the runtime's writers, was rejected: a writer added
later, or one the list forgot (`IO.setAccessRights`, `Rt.IO.sysOpen` with a kind that writes), was
reported only as a read. The creation of a missing folder (`ensureRoot`, `ensureDir`, `mkdir`) removes
and overwrites nothing and is not covered. The rule does not follow a recovery path handed to a helper
outside the runtime that does not itself name a recovery function, a path kept in a structure and
changed elsewhere, or a write through a descriptor that another declaration opened.
The writes and removals relative to the held folder change only this instance's own folder, which is
never another computer's. The
start's message says once: `1 of them is another computer's copy, which stays in the recovery folder
until IDEiL on that computer removes it` (`… are another computer's copies, which stay … removes
them` for several); a file's open message names such a leftover as `Recovery copy from another
computer: File: Restore from Recovery Copy loads it; it stays until IDEiL on that computer removes
it`. Another computer's older copy of a text that a copy restored here already holds is not shown
again (it stays), so the copy this computer writes of a restored tab does not make the next start
open the same text twice. When the system cannot tell the hardware UUID (it refuses, or a build for
another system), the id is 16 random hex digits made once and kept, for this user, in the file
`host/id` of the platform's cache folder (`~/Library/Caches/ideil-cad/host/id` on macOS,
`$XDG_CACHE_HOME/ideil-cad/host/id` or `~/.cache/ideil-cad/host/id` elsewhere; `Recovery.idFile`), whatever
`IDEIL_HOME` and `IDEIL_CONFIG` say: nothing inside a synchronized settings folder can be specific to
one computer, so the file is outside it. Every start returns the id that the file holds when its
decision ends, and once the file holds an id, no start replaces or removes it (`Recovery.storedHostId`).
A new id is written to a temporary name of its own and renamed into place. Into an empty name the
rename is exclusive, so it fails when anything is there. A file there that holds no id (upper-case
digits, a wrong length, other text, nothing) is replaced only by the holder of a file lock (`flock`)
on `.id.lock` beside it, and only after the holder read the file again while it held the lock
(`Recovery.idStepLocked`); the log then says once that the file held no id. After each step the
start reads the file again and returns what is there. The system gives a file lock back when its
process ends in any way, a `SIGKILL` too, so a lock never blocks a later start, and the holder
removes the temporary files that killed writes left (`.id.<hex>.tmp`). On a file system without
file locks, a start writes only into an empty name and gives up on a damaged file. A folder or a link
at that name is never touched (no id can be kept then), and neither is a plain file that cannot be read
(its mode, an error of the read): it is not known to be damaged. A start that finds the lock held by
another process waits 5 ms and tries again, at most 32 times (`Recovery.idRounds`, about 0.2 s), then
keeps no id: the id is needed before the first frame (the instance's folder name and the copies the start
offers), so a lock held by a stopped process must not hold the window back. The log says once that the
hardware id cannot be read and where the id is kept. When no id can be kept there, the process takes a
random id of its own, which other processes treat as another computer's (its copies are offered and
never removed), and the log names the cause (`Recovery.IdMiss`): no home folder, a cache folder that
cannot be written, a file that cannot be read, something other than a plain file at the name, a damaged
file on a file system without file locks, or the lock held longer than the bound. So this computer's folders
always carry an id. A folder of an older IDEiL, whose name has no computer's id, counts as this
computer's: on a settings folder that two computers share, each of them takes such a folder for its
own and restores and removes its copies when its process id names no process there, so an older
IDEiL that still runs on the other computer can lose such a copy. This IDEiL never writes such a
folder.

**Folder names are parsed strictly** (`Instance.ofName?`): `inst-`, an optional computer's id of
16 lowercase hex digits, the pid and the start time as digits with no sign, `_` or leading zero, and
eight lowercase hex digits. A folder in `<recover>` whose name is anything else (`Recovery.oddFolders`)
is named once in the log (standard error), and when it holds copies they are offered as copies
directly in `<recover>` are, so a folder that holds copies is never passed over; a folder is never
read as a copy.

**Two copies of one place.** When copies of two ended instances (or of an instance and the flat
folder) restore into the same place (one file, one untitled tab name, the Scratchpad's input,
`Recovery.placeKey`), all of them come back: the newest by its `time` restores into the place, and
each older one is written again, in its folder, as the copy of an untitled tab named after the
place and its time (`a.lean (recovered 14:32)`, `the Scratchpad's input (recovered 12 Nov 14:32)`,
` 2` added to a name already taken), then its old copy is removed (`Recovery.loadFor`). It opens in
a tab of its own, so nothing is lost and each text can be compared and saved. A copy that cannot be
written again stays where it is and the start's message names it.

A copy is found again by its name alone (`Recovery.fileName`): 16 hex digits of the 64-bit FNV-1a
hash of the file's canonical path (absolute, normalised, then its real path), `-`, and the file's own
name with every character outside `A–Z a–z 0–9 . _ -` replaced by `_`, at most 64 of them. The hash
keeps two files of the same name apart; the readable part is there for a person looking in the
folder. FNV-1a is used rather than Lean's `String.hash` because its value is fixed by its
definition, so a later IDEiL on another toolchain finds the copies of an earlier one, and the test
harness computes the same name in Python. A File ▸ New File tab's copy is named after the workspace
root and the tab's name, the Scratchpad's after the root. Names are never built from the text. The
name is the index: there is no index file a crash could leave out of step. One buffer has the same
name in every instance's folder, which is how a restored copy and the restoring instance's own copy
of it are matched.

**Without a settings folder** (`IDEIL_HOME=off`, or `HOME` not set, empty or relative) the copies go to
`<per-user temporary folder>/ideil-cad-recover/` (`Recovery.tempDir`). The folder is `$TMPDIR` when its
real path is a directory of this user that neither its group nor others may write, else the
per-user folder `confstr(_CS_DARWIN_USER_TEMP_DIR)` names (`userTempDir`, in `c/ideil_errlog.c`);
never a folder others may write. The directory itself must be private (`privateDir`: opened with
`O_NOFOLLOW | O_DIRECTORY`, owned by this user, set to 0700 through the descriptor); when something
else is at its name (a link, a file, another user's directory) no copy is written and none is
offered. Such copies survive a crash, not a restart of the machine, and the restore notice says
"in the temporary folder until a restart".

### The folder held open

This instance's folder is opened once (`Recovery.hold`): the recovery folder without following a
link (`O_DIRECTORY | O_NOFOLLOW`, owned by this user, its mode kept), then the instance's folder made
(mode 0700) and opened the same way relative to it, and its descriptor kept. Each copy is created,
renamed into place, read back and removed relative to that descriptor (`openat`, `renameat`,
`unlinkat`, `c/ideil_recdir.c`; `Recovery.writeHeld`, `readHeld`, `removeHeld`), never through a link,
so a recovery folder swapped for a link while IDEiL runs is never written through. Before each write
and at each quit the folder's identity is compared with what is at its name (`Recovery.heldCurrent`:
the recovery folder and the instance's folder are real folders, no link, and the instance's folder
is the one that was opened, by device and inode); when the folder was moved, replaced or made a link,
copies cannot be written now (`Recovery copies cannot be written (the recovery folder was moved or
replaced while IDEiL ran)`), and a quit asks, because a copy in a folder the next start cannot find
keeps nothing. An instance's folder that was removed (nothing at its name, the recovery folder above
it a real folder or gone too) is made and held again at the next write (`Recovery.hold`,
`takeReheld`), and every copy is then written again; when that fails, the first failure is said as
any failed write is.

### Durable writes off the main thread

`Rt.IO.writeDurable` (and, in the instance's folder, `Recovery.writeHeld`, the same steps relative to
the held descriptor) writes a temporary file of its own beside the copy (`<copy>.<clock>-<n>.tmp`,
`durableTemp`: created exclusively with mode 0600, so never an existing file, never through a link,
and never shared by two writes of one copy), flushes it to the disk itself (`Rt.IO.Fd.flushToDisk`,
`c/ideil_flush.c`), renames it over the copy and flushes the folder's entry. On macOS `fsync(2)` is
documented to hand the data to the drive, whose cache may still lose it, so the flush uses
`fcntl(F_FULLFSYNC)`, falling back to `fsync` on a file system that does not support it. A power cut
therefore leaves either the old copy or the whole new one. A failure before the rename removes the
temporary file and is thrown; a failure of the folder's flush after the rename is not an error of the
write (the copy is already the new one) and is its result ("written, not flushed", with why). A
copy counts as current only when the file and the folder's flush both succeeded
(`Recovery.writeChecked`): a write whose folder flush failed is made once more, and when the flush
fails again the write fails (`the recovery folder could not be flushed to the disk (…)`), so the
quit names the item with that reason. A read of a held copy that fails part way is that error, never
the part read as the whole (`ideil_at_read`). A crash between the
write and the rename leaves a `.tmp` file that is never read; a start removes such a file once it is
older than ten minutes (`Recovery.dropStaleTemp`; a younger one may be another instance's write). A
link planted at a copy's name is replaced by the rename, never followed.

The copies are written `recoveryMs` (1 s) after the last change of an unsaved buffer, and at most
`recoveryMaxMs` (3 s) after the first change not copied yet while changes keep coming, so continuous
typing is copied too. Each scheduled tab copy records its source in `WantedCopy.sig`. The shell compares
the tab identity, buffer generation, line ending sequence, final newline, group, index, root and path
directly. Changing the sequence alone need not change the buffer generation. Another tab at the same
path can have the same generation. A Scratchpad copy uses a digest of its input and root. A failed
write can be retried even if its source is unchanged. The main thread only
notes which buffers changed and hands them to a task: every write is a task of one chain
(`recoveryWrites`), each starting when the one before it ended, so copies land in order; every
removal of a copy and the read of File ▸ Restore from Recovery Copy wait for the chain, so a write
never lands after the removal of its copy.

Every write reads its copy back and decodes it (`Recovery.writeChecked`) and records how it ended
(`copyOutcomes`). `State.backupsOn` means "copies can be written now": it starts from a probe of the
folder (`Recovery.probe`: created if missing, a file created and removed in it) and follows each
write; a failed write turns it off, the next success turns it on again. The first failure says
`Recovery copies cannot be written (why); a quit asks before discarding unsaved changes`; a tab that
can have no copy (a name or path that cannot name one, a text over 128 MiB, a file that could not be
read) is named once with why. Restoring does not depend on it (`State.recoveryOn`): copies in a
folder that cannot be written now are still read.

What gets a copy: a file's tab, a File ▸ New File tab with text, and the Scratchpad's input line. Not
read-only tabs, tabs that failed to load, diffs, previews, images, web tabs, an empty new tab, or
code a web page put into the Scratchpad (`workspace-trust.md`).

**The terminal's crash handler** (`c/ideil_term.c`) writes its own copy on a fatal signal:
`<copy>.crash.tmp` (0600, not through a link), flushed, renamed over the copy, so a crash during that
write leaves the old copy whole; its own temporary name never meets the chain's.

### The copy's format, read as untrusted

A copy (`Ideil.UI.Backup`) is a header, a blank line, and the text exactly as a save writes it. The
header is `key = value` lines after the fixed first line `IDEiL recovery copy 1`: `kind` (`file`,
`untitled`, `scratch`), `path`, `root`, `time` (when written), `mtime` (the file's modification time
when its tab last loaded or saved it), `place` (where the text was read, `Document.readAt`: workspace
trust asks about it, `workspace-trust.md`), `tab` (group and index), `cursor`, `bytes` (the text's
length). `Backup.decode` refuses, with one reason, a missing first line, a header over
`maxHeaderBytes` or not UTF-8, an unknown kind, a key twice, a number that is not one, a path that is
not absolute and normalised or holds a control character, a text of another length than stated,
over `maxTextBytes` (128 MiB) or not UTF-8; unknown keys are skipped, for a later IDEiL. The contract:
`decode (encode b) = .ok b` for every `b` that `valid` accepts and whose numbers `fits` (at most
`maxDigits`, 20, digits each), and a copy with a longer number is refused. A copy whose header reads
but whose text is damaged is set aside as `<name>.bad` when its own workspace opens and named once
on the message line (`1 recovery copy could not be read and was set aside as .bad (name: reason)`),
so the user can look at it; the tab comes from disk.

At a start only each copy's header is read first (`Backup.headerRoot`); only the copies of the
opened root are read in full.

### Restore

At the start (`initialState`) and on Open Folder (`AppJob.loadBackups`), the copies whose root is the
folder's are restored (`State.applyBackups`). The session reopens file tabs as before; a copy then
becomes its tab's text as one undoable edit (Undo shows the file on disk), the tab modified. A tab not
reopened by the session is opened at the copy's place (group, index): the file as it is on disk, or
an empty tab of that path when it is gone; an untitled copy opens an untitled tab of its name; the
Scratchpad's copy fills its input line when that is empty. A tab that already shows the file and
holds a change of this session keeps it.

A restored text has the place of its copy. A copy without one takes the place of its file only when the
file's modification time is that of the copy; else the place is `Document.nowhere`, and the text runs in
no engine until it is saved or the file is read again. When the copy's place is not where the file was
read, Undo does not lead back to the text on disk: one tab would then hold texts of two places. Revert
File reads the file. File ▸ Restore from Recovery Copy leaves such a copy alone while the tab holds a
change, because no undo step could bring the change back (`State.restoreLoses`). It says to save the
file or to close it without saving first. A save does not remove a copy that was refused in this way
(`toldCopies`), so the command restores it then.

**The rule for a tab that is unsaved when a copy arrives.** A tab *holds a change*
(`EditorDoc.holdsChange`) when its lines are not the lines of its file as last loaded or saved, or its
final newline or its end-of-line sequence is not the file's (`Document.savedFinalNewline`, `savedCrlf`:
the three parts make the text a save writes, `Document.encode`), or the lines of its file are not known (the file is gone or can
no longer be read, so the buffer is the only copy). "Has unsaved changes" is wider: a tab whose file Lean
reads as a different text (a carriage return that no line feed follows, `Document.leanDiffers`,
`editor-buffer.md`) has unsaved changes from its load, and holds no change: its buffer is the file's text
as the editor shows it. Recovery follows "holds a change", in three places:

- *A copy is written only for a tab that holds a change* (`Files.copyDoc`, `copyPlan`). A copy of a
  buffer that holds none would keep nothing the file does not have, and it would stand, as the newest
  copy of its place, before a copy of an earlier session that holds an edit. A quit that keeps the
  copies therefore has no item for such a tab and does not ask about it; with copies off the quit asks
  about every unsaved tab, this one too.
- *A start restores a copy into every tab that holds no change* (`State.restoreTab`), and refuses only a
  tab that holds one (this session's own buffer: an edit typed before the copies were read, or a copy
  restored a moment before).
- *A restore counts when the tab then holds a change.* A copy with the file's lines, final newline and
  sequence (the file's whole text) restores nothing and is not taken over.

**The final newline of a copy.** A copy holds the exact bytes of the tab and, beside them, whether the tab hid
a final newline and which sequence it wrote for new lines (`view`). A start and File ▸ Restore from Recovery Copy
decode the copy with these two values (`Document.decodeLayout`), so the tab gets the lines, the line ends and the
final newline that it had. A copy without them is decoded as the tab shows its file. The restore is one edit of
the lines and their line ends: Undo gives the file back, and Redo the copy.

The cases at a start, each with its test:

| The tab when the copy arrives | What happens |
|---|---|
| no unsaved changes (with or without a lone carriage return in the file) | the copy becomes its text (one undoable edit) |
| its end-of-line sequence changed here (with or without a lone carriage return in the file) | keeps its sequence and lines; the copy stays in the earlier session's folder |
| its lines changed here | keeps them; the copy stays |
| any of the above, and the copy's sequence is not the file's | where the copy is restored, the tab takes the copy's sequence (`Document.copyCrlf`), which alone is a change to save, also when the lines are the file's |
| no unsaved changes, the copy is the file with a line end more at its end | the copy becomes its text: an empty last line in a tab without a final newline (Undo gives the file's bytes back) |
| no unsaved changes, the copy has no line end at its end and the file has one | the copy becomes its text and the tab loses its final newline: a change to save that Undo does not take back |
| failed to load its file | never given the copy (below) |

A copy that stays where it is, is not lost and not hidden: each instance writes only in its own folder,
so a newer instance never writes over the copy of one that ended; File ▸ Restore from Recovery Copy reads
the newest copy of an earlier session before this instance's own copy of the file (which holds what the
buffer held a second ago); and the next start that finds two copies of the place restores the newest and
opens the other in a tab of its own (above). The saved lines of a tab that is unsaved from its load are
recorded at the load, the reload and the save (`EditorDoc.asLoaded`), so "holds a change" compares the
lines only for such a tab, and only when the line array is not the recorded one.

Rejected for the final newline: taking the copy's final newline as a load reads it, apart from the lines
(the newline would stand outside the undo history and outside the comparison with the file, so Undo
would make a tab "clean" over a file that lacks the newline, and a copy that differs only by it would
restore nothing);
making a change of the final newline an undo step (the history holds changes of lines, and its theorems
are about lines; only the rare copy without a final line end over a file with one needs it, and there the
change to save stays honest); VS Code's model, the final newline as an ordinary empty last line with no
flag (every view, line count and position of a file of N terminated lines would change); keeping the
saved bytes, or a digest of them, and comparing the encoded text at each edit (work linear in the
document at each key; the three recorded parts give the same answer by construction, `encode` being a
function of them).

Rejected: keeping the guard "the tab has unsaved changes" and clearing the unsaved state of a lone-CR tab
for the restore (the state is what keeps a mark of the file's text off that tab); writing the copy of an
unchanged lone-CR tab and comparing texts at the next start (the copy holds the buffer's text, which is
not the file's bytes, so every start would restore "changes" nobody made).

Each restored tab shows `↺` after its name while the restored change is unsaved, and the message
line, at the start and on a switch to the tab, says `Restored unsaved changes from 14:32`
(`restoreNotice`; `12 Nov 14:32` on another day), adding what happened to the file since: changed on
disk (the tab keeps the copy's text and the modification time the copy was made against, so a save
asks before overwriting the newer file), no longer on disk (a save writes it again), or no longer
readable as text (a save asks before overwriting it). A tab that already failed to load its file is
never given the copy, because its text would sit in a tab that cannot be saved; the copy is kept and
the start's message names it. The restored copies are handed to the shell, which owns them from then
on: a save, a revert, closing the tab without saving or a quit that discards removes them.

A copy of a folder that is gone is restored in a window without a folder, as VS Code restores the
backups of a missing folder in an empty window: nothing is aged out, because the copy may be the
only place that text exists.

### Quitting

**The rule: unsaved text is never lost without a word.** At every quit route, each piece of
unsaved text (an unsaved tab, the Scratchpad's input) ends in one of three places before IDEiL
ends: a saved file, a current recovery copy that the next start restores, or a quit dialog that
named it and that the user answered. The pure part is `Ideil/UI/QuitRule.lean`; the shell applies it
in `quitChecked` (`Ideil/UI/App/Files.lean`), which every quit but a signal's passes. The rule as a
whole is tested. Of the pure part, `proofs/IdeilProofs/UI/QuitRule.lean` proves `named_or_kept`:
when `mustName` gives no entry, each entry's item is named by the record and in `removes`, or the
entry says its copy is current and its item is in `keeps`; "What is tested and what is proved"
lists the others and where they stop.

**What a dialog names is recorded when it opens** (`State.quitNamed`, a `QuitRule.Named`: the tabs by
their paths, and whether it named the input). The record is made from the list the dialog shows
(`State.quitItems`, `QuitRule.Named.ofItems`), so it is exactly what was listed. Discard and Save All
act on that record, never on what is true when the button is pressed: a copy write that fails while
the dialog is open does not make the dialog name something it did not show.

**Every item is listed.** A quit dialog names one item in its first line (`Unsaved changes in
a.lean.`); for several it says how many and lists each on a line of its own, the Scratchpad's input
first (a fixed place a list never scrolls away at its opening), then the tabs
(`State.listLines`, `QuitRule.listed`):

```
Unsaved changes in these 6 items:
  the Scratchpad's input
  a.lean
  untitled-1.lean
The list scrolls: Page Down.
```

The no-recovery-copy dialog lists each item with why (`  a.lean: its recovery copy was removed, and
writing it again failed (…)`), the dialog of copies that could not be removed lists each name. When
the list does not fit, a line of its own above the buttons says `The list scrolls: Page Down.` in
the terminal and `Scroll with Page Down or the wheel.` in the GUI (`Dialog.hint`, `State.fitListHint`,
after each event, so a resize keeps it true); no scroll moves that line, and the box makes room for
it at every size it can show. The GUI also draws a slider. When the terminal leaves no row for the
list at all, a box too narrow for its buttons row, or a box too narrow to draw the rows of the list
apart (below), the box says `Too small to list the items: enlarge the window` and offers `[Cancel]` alone
(`Dialog.tooSmall`, `Dialog.offered`): Enter and Esc cancel, and no other key answers, so nothing is
discarded or saved from a list or a button nobody could read. The message
line names at most two items (`Unsaved changes in the Scratchpad's input, a.lean.`), else their
number (`Unsaved changes in 6 items, listed in the dialog.`), never two names and a count.

**Each tab is listed by a name that tells it apart** (`State.unsavedLabels`, `QuitRule.labels`): its
file's name, or, when another unsaved tab has the same file name, the shortest end of its path that
no other unsaved tab's path ends in (`a.lean` and `sub/a.lean` of the folder `proj` are listed as
`proj/a.lean` and `sub/a.lean`, as VS Code's tab labels tell two tabs of one name apart), in the
dialog, on the message line and in the names of the copies a quit could not remove. A name wider
than 60 display columns is shortened in the middle with `…` (`QuitRule.shortenMiddle`): the columns
are counted as the screen counts them (`Term.charWidth`: two for a wide character, none for a
combining mark), the cut falls between glyphs (a combining mark stays with its base), the end keeps
the extra column and at least its last glyph. A terminal dialog line wider than its box is shortened
the same way: a name is never cut at its end without a mark. When two of these labels are equal
although their paths differ (a difference inside the part `…` stands for, or two long untitled names
with the same start and end), each shows instead `…` and the part from a few glyphs before the place
where the names first differ, shortened in the middle (`QuitRule.separate`, `fromDiff`), or from the
glyph where they differ when wide glyphs before it (codes) leave no room for that context
(`fromDiffAll`), again for each group still equal.

**The rows a dialog draws for its list are made at the width it draws them** (`Dialog.fitList`,
`QuitRule.fitRows`): the labels are made once, at 60 columns, for the dialog and the message line,
and a box narrower than a row would otherwise shorten each row on its own and could draw two rows
alike (`aaaa…bbbb.lean` for two names that differ in the middle, at 40 columns). The rows of the list
are fitted together: a row that fits stays; a wider one is shortened in the middle; rows that are
then equal although their lines differ show the part from their first difference, as the labels do;
when rows are still equal (the box too narrow to show the difference), every row starts, after its
indent, with its place in the list (`1. `, `2. `), which keeps them apart; and when not even the
number and `…` fit, the dialog counts as too small (`Dialog.tooSmall`: its hint says so, Cancel
alone answers it) and draws no row of the list. The terminal draws the last row of a list that
scrolls without the `…` that other dialogs add, since the hint says that the list scrolls. The GUI
fits the rows of the list the same way in the font's points (`PxDialog.bodyLines`, hundredths of a
point, which add up over a concatenation) and does not wrap them: a wrap could draw a name broken
at a space and the same name without the space, broken inside the word, as the same two lines. The
alternatives: labels made at the drawn width (rejected: the labels are part of the reducer's state
and the record of what the dialog named, while the width changes with every resize and differs
between the terminal and the GUI); wrapping the whole name over several rows in the terminal
(rejected: two names can share a whole wrapped row, and the list then takes rows the box may not
have). The cost: a box narrow enough for the numbers shows rows that the user cannot match to a
file by their text alone. The work is one pass over the list's rows when one of them does not
fit, and none when every row fits.

**A character that two names can show alike is written as its code** (`Invisible.visibleName`): a
default-ignorable code point, a bidirectional or invisible character, a space other than U+0020, a
control, a combining mark (general category Mn or Me), an unassigned code point, a noncharacter, a
private-use code point (Cn, Co), a character that the fonts draw as an empty glyph (U+2800 and
U+FFF9–U+FFFC: every assigned code point of Unicode 15.0 was drawn through CoreText in the system
font and in Menlo, with the font CoreText picks for one they lack; these are the empty glyphs that
no other class holds), and a U+0020 at the start or the end of a name, beside a `/` or in a run of
two or more spaces, is written as its code (`⟨U+200B⟩` for U+200B), and `⟨` itself as `⟨U+27E8⟩`, so every `⟨` of a label
starts a code and the name can be read back from it. The display paths rewrite the first ones
(`Term.Screen.safeChar` for the cells, `Term.Screen.safeText` for the pixel chrome: a control
picture, U+FFFD, `⇄`, `▯`, `␣` or a blank); the cells drop a mark of zero width
(`Term.Screen.putStr`), and a mark that the GUI draws on its base hides a second one of the same
kind; a font draws an unassigned or private-use code point as a shared placeholder, a `?` or
nothing. The classes of marks and of unassigned code points are generated from the Unicode data
with the case folding (`Ideil/Core/CharClass.lean`, `scripts/gen-casefold.py --classes`). A literal
`▯` in a name needs no code: no character of a label is drawn as `▯` in its place. The
alternatives for marks: a code only for a mark after the first on its base (rejected: the terminal's
cells draw no mark of zero width at all, so `e` and `e` with U+0301 drew the same row), or a
normalization of names before they are compared (rejected: two files whose names differ only in
their normalization are two files, and the dialog must tell them apart).

What is guaranteed, as stated here and in `docs/FEATURES.md`: **two different unsaved items are
never drawn as the same row of a quit dialog's list, at any size the dialog lists them at, in the
terminal and in the GUI, and every character listed above is written as its code.** Checked by the
quit rule's tests over every code point (each one of the classes is written as its code, and every
character of a visible form is drawn as itself by both display paths, none dropped), over every name
of up to three characters of a test alphabet (drawn one to one on both paths), and over generated
families of names at every terminal width from 8 to 80 columns and every GUI body width from 60 to
400 points, by what the view draws; not proved. What is not guaranteed: letters of different
scripts that look alike (`a` and `а`) show as they are, so two such names can look the same; an
assigned character that no installed font has can draw as a placeholder; and a terminal may reorder
right-to-left letters by its own bidirectional rules (the bidirectional controls themselves are
codes). A composed letter and its decomposed form show differently: `é` (U+00E9) as `é`, `e` with
U+0301 as `e⟨U+0301⟩`. A shortened label never cuts inside a
code (`QuitRule.glyphs` takes a code as one glyph). The alternatives: a presentation selector or a
joiner inside an emoji, keycap or script sequence kept as it is (rejected: the display paths draw one
code point at a time and show such a joiner as `▯`, so an emoji pair joined by U+200D and the same
pair with a literal `▯` drew the same label), or each name with the codes beside it in a second form
(rejected: twice the room in a list whose width is fixed). The cost: an emoji sequence, a word with
U+200C, a name in a script that writes vowels as marks or a decomposed accented letter shows codes in
the middle of an ordinary name.

**No quit request answers a quit question.** While a quit dialog is open (`State.quitDialogOpen`),
the quit key (Ctrl-Q, Cmd-Q), the menu's Quit, the window's close button and a quit request of the
system are ignored (as VS Code's modal dialog takes no quit shortcut), so a double press, a key
repeat or a second click loses nothing. The dialog is answered only by its buttons and their keys:
Enter on the selected button, Tab and the arrows to move, Esc for Cancel, Ctrl-S (Cmd-S) for Save All
where the dialog has it. The message line says so: `Ctrl-S saves all, Tab and Enter discard, Esc
cancels`; the input's dialog (Cancel selected): `Tab and Enter quit and lose it, Esc cancels`.

**The question before a tab closes** (`Mode.confirmClose`) has the same rule: Ctrl-W, the menu's Close
Tab and the `×` of the tab do nothing while it is open. A job that closes or moves tabs behind it does
not change which tab the answer is about (`State.settleQuestion`).

`State.quitAsks` (`Ideil/UI/RunCore.lean`): a quit asks first when a command runs in the terminal
panel; when there are unsaved buffers and either copies cannot be written now (`backupsOn` off) or
the setting `askToSaveOnQuit` is on (off by default); or when no recovery copy keeps the
Scratchpad's input (`scratchUnkept`: copies are off, there is no recovery folder, or copies cannot be
written now). Otherwise the quit keeps the copies and records nothing (the empty record).

**The check of every quit** (`quitChecked`, from `Cmd.quit` and from the Save All of a quit
dialog):

1. The items the quit keeps are those the record does not name (`QuitRule.keeps`). Each gets its
   copy written when its text changed since its last copy; the writes are waited for and each is
   read back (`writeWanted`, `waitRecoveryWrites`, `copyOutcomes`).
2. **"Current" is checked against the copy's content.** Each kept copy is then read again, through
   the held folder without following a link, and compared with the text it must hold and with this
   instance as its `writer` (`copyTrouble`). A copy that differs (truncated, rewritten with another
   text, of another writer), is missing, or is a link or not a file is written again and read back.
   Only an item whose copy still fails that check is not current, with the true reason: the write's
   own failure, or `its recovery copy was removed, and writing it again failed (…)` and the like.
   The folder's identity is part of the check (a moved or replaced folder fails it).
3. Each kept item without a current copy (`QuitRule.mustName`: it can have no copy, copies are off,
   or step 2 failed) stops the quit. The no-recovery-copy dialog (`State.uncopiedQuit`) lists it with
   why, and the record then names it too. When the only such item is the Scratchpad's input, which
   Save All cannot save, the dialog says so and offers Quit and Cancel (`State.inputOnlyDialog`);
   else it offers Save All, Discard and Cancel.
4. The copies of what the record names are removed (`QuitRule.removes`: the user chose to discard
   that text), and so is every copy of this shell that no kept item has (`clearRecovery`). No other
   copy is removed.
5. A copy that cannot be removed (below) is told about before the quit ends.

**The routes.** Each ends in the check above:

- *Hot exit* (`askToSaveOnQuit = off`, copies writable): the quit records nothing, so every unsaved
  item needs a current copy; one that has none is asked about by name.
- *The quit dialog's Discard* (the button, or Tab and Enter): the record
  names the unsaved tabs, and the Scratchpad's input when no copy keeps it; every other item needs
  a current copy (step 2 names the input when its copy failed while the dialog was open).
- *Save All* (of the quit dialog or of the no-recovery-copy dialog): saves each unsaved tab, as VS
  Code's does (`Cmd.saveAll`, then `Cmd.quitIfSaved`); when a save fails IDEiL stays open and the
  message names what was not saved (`State.notSavedQuitText`). When every tab is saved, the quit is
  checked again with nothing named: the input keeps a current copy, or a dialog asks about the
  input alone.
- *Copies off* (`IDEIL_RECOVERY=off`, no recovery folder): the quit asks about every unsaved tab and
  about the input, which the dialog names beside the tabs ("Unsaved changes in a.lean, the
  Scratchpad's input."); a quit with only the input asks too ("The Scratchpad's input has no
  recovery copy (recovery copies are off)." / "It cannot be saved to a file. Quitting loses it.",
  `[Quit] [Cancel]` with Cancel selected).
- *The window's close button and a quit request of the system*: below. *The menu's Quit, Cmd-Q and
  the terminal UI's Ctrl-Q* are the quit command.
- *A signal* (SIGTERM, SIGHUP) never waits: the copies are written at once (`keepCopies`); with
  copies off or a folder that cannot be written, a signal loses what no copy keeps.

**A copy that cannot be removed.** A quit removes the copies of the changes the user discarded,
and a save removes the copy of the saved file (`dropRecoveryOf`). When such a removal fails (a
folder that cannot be changed, a disk error), the copy stays, and the next start would restore it:
text the user discarded, or an older text over the saved file (with a "changed on disk" notice).
Each failed removal is recorded (`removeFailures`) and tried again at the quit. When a copy is
still there, the quit records it in the marker beside the recovery folder
(`<recovery folder>.discarded`, `Recovery.markDiscarded`; beside it, so that it can be written when
the folder itself cannot be changed) and tells the user before it ends (`State.removeFailedQuit`:
"IDEiL could not remove the recovery copies of a.lean." and "The next start does not restore
them.", or, when the marker could not be written either, "The next start restores them, because
IDEiL could not record this.", `[Quit] [Cancel]`). The marker names a copy by its file name, its
`time` and the FNV-1a hash of its text, so a later copy at the same name is restored as usual. The
next start (`Recovery.loadFor`) neither restores a copy the marker names nor keeps it when it can
remove it, and keeps in the marker only the lines of copies that are still there. A copy is named by
its path below the recovery folder (`inst-…/<name>` for an instance's copy). A line with an empty
name is dropped when read. The marker is never made larger than 1 MiB: a copy that would take it
past that is not recorded (the quit then says the next start restores it), and a marker found
larger, or one that is not a regular file (a link), is left untouched and read as naming nothing;
older lines are never dropped to make room. A file's open message names a leftover copy that the
marker names as one a quit discarded and could not remove (`A recovery copy of a.lean that a quit
discarded is still there …`), never as one to restore.

**The close button and the system's quit request** (the Dock's Quit, a log-out, a restart) arrive as
one close request (`Event.closeRequest`). The native window's delegate, which is also the app's,
notes the close button (`windowShouldClose:`) and the system's request (its handler of the Quit
Apple event, and `applicationShouldTerminate:`) as the same request and cancels AppKit's own quit;
the decision is Lean's (`c/ideil_native_window.m`). Since a system quit should not wait on a dialog,
the close request quits at once with copies kept (`closeRequestQuit`, which records nothing),
without the setting's question and even when a command runs in the terminal panel; the check above
still applies, because losing text without a word is the worse outcome, so a clean app quits
promptly at a log-out and an app whose copies hold everything hot-exits. Without copies a close
request is the quit command. Whenever a quit dialog opens (after a close request, the system's
quit, or a write or save the quit waited for: `quitDialogOpened`, in any step of the loop), the
window comes forward, as any macOS app with unsaved documents does (`Backend.bringForward`; a hidden
test instance never activates).

**Text an input method composes** (marked text, `State.composition`) is not in the tab yet: a tab
whose only change is marked text is clean. So every quit request of the GUI commits the marked text
into the tab first, as a text view does when it loses the focus: the close button
(`windowShouldClose:`), the system's quit (the Quit Apple event, `applicationShouldTerminate:`), a
menu item (Quit, Save All and every other: `c/ideil_gui_menu.m`), a key with Command and the focus
going (`c/ideil_native_keys.m`). The commit is queued before the request, so the quit's check sees
ordinary unsaved text, which a copy keeps or a dialog names. When a composition is still in the
editor when the quit's check runs (its commit did not reach the editor), the check names that tab
with `the text that the input method composes in it is not in the tab yet` (`composingEntries`), so
the quit asks instead of ending. The terminal UI has no composition of its own (the terminal
commits before it sends text). A dialog open at that moment closes without an answer, except a quit question, which
the request leaves open (`dialogLeave`, `quitDialogOpen`). A quit on a signal (SIGTERM,
SIGHUP) never waits.

### Sessions

One file per workspace root in the settings folder's `sessions/` (`IDEIL_SESSION=<dir>` overrides,
`off` reads and writes nothing), named by the hex of the canonical root's hash
(`Session.fileName`; `Session.canonical` resolves links, so two spellings of one folder name one
session). Its text
(`Ideil/UI/SessionText.lean`) is `UIConfig`'s grammar: the open text tabs with path, cursor, scroll
and group, the active tab, and the layout (side bar and infoview with their widths in points, the
panel's height, visibility and tab, the groups' proportions). A file of another `version`, or without
a `root`, reads as nothing, so the editor opens with no tabs rather than with another project's.

Only text tabs with a path inside the root are saved: not untitled tabs, tabs that failed to load,
tabs outside the root, previews, web tabs. A session is saved 2 s after a change (`sessionKick`,
`sessionDebounceMs`), at once on quit, before a workspace switch and on Close Folder; it is loaded at
a launch with a folder or a file (session tabs first, then the given files not among them, the first
given file active; missing files skipped with a count) and on every workspace switch. View: Reopen
Session Tabs re-applies the session as restored at load, only the tabs not open, without touching
the layout. The file is read by the bounded reader (`ConfigDir.sessionCap`); one that is unreadable
or of another version is moved aside to `<file>.bad`, so the next save does not overwrite it and the
message comes once.

### Saving and loading safely

`Document.load` reads through `Rt.IO.readUser` (`workspace-trust.md`): a directory, a FIFO, a device,
a link loop or a file over 256 MiB, and a file that is not UTF-8, load as an empty buffer with a load
error, and no save writes such a buffer. A save also refuses a path that names no
file (`isFilePath`: a special tab's `<…>` name, a web tab's `web:<n>`).

**What a tab records.** At load and after each save a document records what was at its path
(`Document.recorded`): the file, by its modification time, device, inode and size (`Stamp`, read
from the descriptor that read or wrote the bytes), or no file at all (a tab opened on a missing
path, a Save As target that was free, a file the tab saw go). A tab restored from a recovery copy
knows the time only.

**The decision.** Every save of a user's file (Save, Save All, the save of a close or a quit, Save As,
Replace in Files) goes through `Rt.IO.writeChecked`, which looks at the path (`observe`: absent, a
regular file and its identity, or something else) and follows `Core.SaveStep.decide`: nothing there
→ create; the recorded file there → replace; another regular file → conflict, nothing written;
anything else (a folder, a dangling link) → refused. A conflict opens "File Changed on Disk" with
`[Overwrite] [Revert] [Cancel]`, Cancel selected (Ctrl-S again does not answer it); a Save As onto a taken name opens
macOS's question "“made.lean” already exists. Do you want to replace it?" with `[Replace] [Cancel]`,
Cancel selected, and the tab keeps its untitled name until a write succeeds. The answer records the
file the conflict found (`Recorded.ofFound`, `EditorDoc.conflictFound`), so it replaces exactly that
file and a file changed once more is asked about again. A tool that rewrites the file with identical
content still triggers the question; that is the safe direction.

**The write.** Both a create and a replace write the text to a fresh file beside the path,
`.<name>.<clock>-<n>.save` (the monotonic clock in nanoseconds and a counter of the process, so the
name is new for each write; it starts with a dot, so a listing that hides such names hides it), and
flush it to the disk.

- *A create* (mode 0644 less the umask) then renames the fresh file to the path only while the name
  is free (`renamex_np(RENAME_EXCL)`, `Rt.IO.renameExclusive`). The path never shows an empty or a
  partly written file, even after a crash or a power cut in the middle of the save, and a file
  another program made between the look and the rename fails the rename: the fresh file is removed
  and the save is a conflict with what is there (the same question as a file found at the look). The
  alternative rejected is an exclusive create at the path (`O_CREAT | O_EXCL`, then the write): it
  refuses a file made before it too, but the path shows an empty or partly written file while the
  text is written, and keeps it so after a crash. A volume that cannot rename exclusively (`ENOTSUP`,
  `EINVAL`) gets that create.
- *A replace* (a symbolic link is followed to its file; the permission bits, the ACL and the
  extended attributes are copied, not the times or the ownership) takes a last look at the path, then
  exchanges the two names in one step (`renamex_np(RENAME_SWAP)`). After an exchange that reports
  success, the save examines the fresh file's name: (a) it holds the file of the look: done; (b) it
  holds another file (a program wrote between the last look and the exchange): the names are
  exchanged back, the new text removed, and the save is a conflict; (c) nothing is there and the
  path holds the new text: the save is done, with the last look
  as its check; (d) it still holds the new text: nothing was exchanged, and the save fails. A volume
  that reports the exchange as not supported (`ENOTSUP`, `EINVAL`) gets the last look and a plain
  rename; any other error of the exchange fails the save, and the file is as it was. The alternative
  rejected is to choose by the kind of volume (`statfs`, its file system name): a list needs upkeep
  and misses a volume it does not name, while the examination after the exchange needs no list. On a volume with a real exchange, no write by another program before the
  exchange is lost; on a volume without one (cases (c) and the plain rename), a write in the short
  time between the last look and the rename is replaced by the new text.
- The identity that the tab records next is the new file's, read from its own descriptor, or after a
  rename the one found at the path when its device, size and time are the new file's (some volumes
  give a renamed file another inode).
- A save that is cut off (a crash, a kill, a power cut) between the write of the fresh file and its
  rename leaves the fresh file beside the path, under its dot name. Nothing removes it: IDEiL cannot
  tell, without a record of its own, whether such a name is a leftover of its own or a file of the
  user, and it never deletes a file it did not write in this run. The user removes it.

A file with more than one name, or in a folder where IDEiL may not create a file, is written in
place through a descriptor checked against the identity first (then a failure in the middle of the
write can leave it partly written); a file IDEiL may not write (`access(W_OK)`) is refused. The
recovery copies are written in IDEiL's own recovery folder under other names (`.tmp`, `.bad`), never
beside the user's files, so they cannot meet a fresh file of a save.

**The disk check** (`RunDisk.decide`, every two seconds and on focus) compares the same record with
`observe`: a file found where the tab recorded none (a tab opened on a missing path) is a change like
any other, and so is a file of the same time with another inode or size. A read of a changed file
that fails (not UTF-8, too large, a folder in its place) keeps the tab's text, which then counts as
modified (`RunDisk.failedDoc`), says why once, and records `EditorDoc.reloadFailed`; the tab keeps
its record of the old file, so its next save asks.

**The other writers** of a user's file make or move it in one step: the Explorer's New File creates
exclusively (`Rt.IO.createExclusive`), its Rename and the Library's Get move with
`renameExclusive`, the theme export onto a free path renames exclusively (`writeDurable` with
`exclusive`). IDEiL's own files (settings, sessions, recovery copies, the scratch history) are
written with `writeDurable`; a damaged copy is set aside under the first free `.bad` name by an
exclusive rename, and a copy that cannot be renamed stays (never deleted).

Line endings: one sequence per document, as in VS Code (`editor-buffer.md`): the sequence most of the
file's line ends use (a lone `\r` counted with CRLF), every line end turned into `\n` on load and every
`\n` written back as the sequence; an LF or a CRLF file is kept byte for byte, a file with mixed ends is
saved with one sequence. A recovery copy holds the tab's text with its sequence (`Document.encode`, as a
save writes it), and a restored copy gives the tab that sequence back, at a start and by File ▸ Restore
from Recovery Copy alike (`Document.copyCrlf`: the copy's sequence when its text has a line end, the tab's
otherwise). A file with a carriage return that no line feed follows opens with unsaved changes
(`editor-buffer.md`): the tab of a start that restores a copy over such a file has them too, whatever the
copy holds; such a tab gets a copy of its own only once it holds a change, and takes the copy of an
earlier session until then ("Restore", the rule above). An existing file without a final newline is saved
without one (an empty file stays 0 bytes); a new file gets one.

### Logs and input caps

**Standard-error logs** (`c/ideil_errlog.c`): a Finder launch of the GUI and the terminal UI's raw
screen write their standard error to a fresh `<name>-<pid>.log` (`<name>-<pid>-<k>.log` when taken)
in the per-user temporary folder (the same rule as the copies' fallback; never a shared folder),
created with `O_EXCL`, `O_NOFOLLOW` and mode 0600: never through a link and never an existing file.

**Readers of other programs' output.** `Rt.IO.LineReader` returns a line of more than `maxLine` bytes
(`maxLineBytes`, 16 MiB) as its first 16 MiB followed by ` [line truncated at 16 MiB]`, and drops
the rest of that line; the next line is whole. A reader thus holds at most 16 MiB and one read, and
what was lost is said rather than hidden or turned into an error that would stop a build. The append
is linear (the buffer is taken out of its reference, the consumed prefix dropped only when it is at
least half the buffer). The language-server client refuses a `Content-Length` over 256 MiB before
reading the body, and its reader treats that as the end of the stream. The engine worker cuts each
message's text to `msgMaxBytes` (256 KiB) and a whole push or answer to `pushMaxBytes` (2 MiB) of
message text, with a line that says how many bytes are not shown (`Ideil/Engine/Worker.lean`), so a
diagnostics push always reaches the editor.

## Alternatives considered

- **Several instances.** Per-instance file names in one flat folder (the liveness of every copy read
  from its name, and the held descriptor shared by all instances' files) against one folder per
  instance (taken here: liveness is decided once per folder, the folder holds only its instance's
  files, so the held descriptor and the quit's removal of an empty folder are simple, and a restore
  after a crash reads ended folders as it read the one folder). Liveness by a lock on a file in the
  folder (`flock`, released by the system however the process ends) against the pid and its start
  time (taken: the id the copies record is then checkable by any reader, with no open file per
  instance). VS Code runs one main process per profile (a second launch hands its arguments to the
  first) and keeps the backups of each window's workspace apart; IDEiL allows several processes, so
  each gets the folder a VS Code window's workspace gets. Two ended instances' copies of one file:
  restoring only the newest (the older would be lost or stay unseen), or asking at the start which
  to keep (a dialog before the window); both are restored, the older in a tab of its own.
- **The computer's id.** A random id written once to a per-computer place outside the settings
  folder (it must not be synchronized with it; a home folder can itself be on a network, and the id
  is lost with that place), or the hardware UUID hashed (taken: stable, the same for every user and
  folder, nothing to store or lose; hashed so the UUID itself is never written into a folder that
  may be synchronized). A host name was rejected: it changes, two computers can share one, and it is
  personal data in a file name. When the UUID cannot be read: no id (rejected: the folders then look
  like an older IDEiL's, and another computer takes them for its own and may remove copies of an
  instance that runs elsewhere); a file inside the settings folder (rejected: a synchronized folder
  gives both computers the same file); the per-user temporary folder (rejected: the system removes
  old files there, and the id would change often); the platform's cache folder (taken: one per
  computer and user, never synchronized; if the system clears it, the id changes once, and this
  computer's older folders then count as another computer's: offered, never removed, which loses
  nothing).
- **Guarding the changes of another computer's copies.** A check at each call site (`foreign`
  flags beside each removal; rejected: a removal written without the check removes such a copy, and
  two such guards had no test), or one checked value that every change by path takes (`Ours`, made only
  by `ours?`; taken: a new removal of a file under the recovery folder must go through it). Code outside
  the file that makes `Ours` is held to it by the reach gate's recovery rule (a declaration that names
  a recovery function and changes a path by itself), not by an opaque path type: the recovery paths go
  through the UI as plain paths (a tab's copy, a restore item, the copies to remove at a save), and a
  type of their own would change every one of those places. The rule's limit (a path handed to a helper
  that names no recovery function) is stated above.
- **A damaged computer-id file.** Leaving it (every start then takes a random id, and its copies pile
  up as another computer's); replacing it in place (two starts could each write their own id);
  renaming it aside exclusively and writing a new one exclusively (rejected: a start that renamed it
  aside on a stale read could move a good id that another start had written and returned, and then
  remove it, so live instances carried ids the file no longer held; 16 starts at once failed this);
  a lock file made with `O_EXCL` and a rule for stale locks by the holder's process id and start time
  (rejected: breaking a stale lock is a second race, and a lock left by a killed start must wait for
  the rule); a `flock` on a lock file beside the id, under which only the holder replaces a damaged
  file after it read it again, and exclusive renames into an empty name (taken: the system releases
  the lock when its process ends, and a good id is never replaced or removed by construction).
- **Another computer's copies.** Removing them after the restore, as this computer's (that loses
  the text of a live instance on the other computer); asking at each start; a command that discards
  them; never changing them here (taken: the smallest behaviour that loses nothing, and the start
  says once that they stay until IDEiL on that computer removes them). The cost: such a copy is
  offered at every start until that computer starts again.
- **A save of a file whose copy another, ended instance left.** Removing every copy of that file:
  it would remove text that a hot-exited instance kept and nobody had been shown. Removing a copy that the
  message of the opened file named: nobody answers a message, so the text would go without a question.
  A save removes this instance's copy, a leftover whose text a tab took (`toldCopies`), and a named
  leftover that has the text of the saved file (`namedCopies`).
- **The quit's check of a copy.** Trusting the record of the last write (`copyOutcomes`): a copy
  another program changed after it was written counted as current. Reading every kept copy at the
  quit costs one read per unsaved buffer, once.
- **A recovery folder swapped for a link.** Checking the folder's identity before each write only
  (a moment remains between the check and the write); writing relative to a descriptor opened once
  (taken), with the identity check added so that a folder moved away (the descriptor follows it,
  but the next start cannot find it) is reported too.
- **The quit dialog's keys.** The quit key answering Discard (a second press after a dialog shown
  for milliseconds lost text); a letter per button (macOS's Cmd-D for Don't Save): the dialogs keep
  their existing keys, Enter, Tab, the arrows, Esc and Ctrl-S.
- **A long list in a dialog.** Two names and a count, which could hide the Scratchpad's input in the
  count; a list that scrolls, with the count and a hint when it does not fit.

- **Where copies live.** Beside the file with a `.gitignore` entry (still inside the repository, and
  a write where the user may not want one); the platform cache folder (the system may empty it, and
  unsaved work is not a cache); the per-user temporary folder (emptied by a restart, which is when a
  copy is needed) except as the fallback when there is no settings folder. For the fallback,
  `$TMPDIR` as the logs once took it (a `$TMPDIR` naming a shared folder would put copies there), only
  `confstr`'s folder (a user's private `$TMPDIR` would be ignored), or a per-user name in any
  temporary folder (unnecessary once the base is checked to be this user's alone).
- **Durability.** `fsync` alone (not durable on macOS); writing in place after `ftruncate` (a power cut
  can leave the copy empty); one journal file for all copies (a single point of damage and a format of
  its own; one file per buffer is what VS Code does).
- **The delay.** A shorter delay would spend the drive's flushes on every pause in typing; VS Code's
  one second after the last change, with a three-second bound while typing that VS Code does not
  have.
- **Deciding at the quit in the reducer** from a per-tab "has a current copy" flag: the copy of the
  last keystrokes is written at the quit, so the flag is always one step behind and would ask on most
  quits. Asking only when copies are off: a failure for one buffer (its name, its size) leaves the
  folder writable.
- **VS Code's second form** (an error dialog, OK / Quit Anyway, when the backup throws). One form,
  the quit dialog's, serves both cases.
- **Acting on the state when a button is pressed** (what the dialog would name at that moment), not
  on the record taken when it opened: a copy write that fails while the dialog is open then made the
  dialog's Discard drop the Scratchpad's newest input, which the dialog on screen had not named.
- **Naming the Scratchpad's input in every asking dialog**: with copies writable the input keeps a
  current copy, so naming it would ask about text that is not at risk, and Save All could not save
  it. It is named when no copy keeps it (copies off, or copies that cannot be written).
- **Removing a copy and saying nothing when the removal fails**: the next start then restored text
  the user discarded, or an older text over a saved file. Skipping, at the start, every copy older
  than its file was rejected too: after a crash the user's unsaved text in a copy is older than a
  file another program changed, and it must still come back.
- **Ageing out copies of a folder that is gone.** It deletes text that may exist nowhere else.
- **Reading other workspaces' copies in a task after the first frame.** The opened root's copies are
  needed before it, and the others need only their headers.
- **On an external change:** writing a conflict copy beside the file instead of asking. Asking keeps
  one file of truth.
- **How a save replaces a file.** In place (open, truncate, write), as many editors
  do: a failed or interrupted write leaves the file cut short, and another program's write between
  the check and the open is lost. A plain rename after a second look: the moment between the look and
  the rename remains. The swap (`RENAME_SWAP`) checks the file it moved aside, so a write in that
  moment is put back; it costs a second rename only when it finds one. The swap gives the file a new
  inode, so a file with several names is written in place instead, and a file whose folder IDEiL
  cannot write too.
- **What a tab records.** The modification time alone (one replaced by a file of the same time went
  unnoticed); the content's hash (a read of the whole file on every check). Device, inode, size and
  time are one `stat`.
- **A read-only file.** VS Code offers to overwrite it; IDEiL refuses, and the user changes the
  permission.
- **Long lines:** dropping a line silently, or ending the stream with an error. The first hides that
  output was lost, the second stops a build for one long line.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

**A durable write of a copy** (November 2026, with no other timed run at once, one-minute load 47 to
50; machine not recorded): 20 to 30 ms on the writing task for 1 KB and for 7 MB alike, the flush
dominating. So the bound on what a crash loses is the last completed copy: about one second after
the last change (three while typing without a pause) plus that write.

**The keystroke cost of moving the copies to a task** (same session; `IDEIL_LARGE_FILE_BENCH`, the
code without and with the task chain interleaved three times, best medians for a file of 500,001
lines): typing at the end 3557 / 3152 µs, at the start 4357 / 4165 µs, in the middle 3509 /
3591 µs.

**Reading only the headers of other workspaces' copies** (November 2026, interleaved runs, load 23 to
25; machine not recorded): 200 copies of 1 MiB of another workspace, start to first frame 839 to
908 ms when every copy was read in full, 298 to 401 ms when only headers are read.

## What is tested and what is proved

Tested:

- copies, restore and hot exit: `LeanTests/HotExit.lean` (the format both ways, damaged and hostile
  copies, durability through a stand-in that fails at each step, `TestHooks.durableStandIn`),
  `LeanTests/UnsavedWork.lean` (the uncopied-tab quit, `backupsOn`, restoring a file that cannot be
  read as text, which copies each quit route removes, a full disk and a read-only folder while the
  quit dialog is open, copies off, a copy that cannot be removed and the marker),
  `LeanTests/QuitRule.lean` (the quit rule over every combination of none to six unsaved tabs, the
  input or not, copies on or off, mixes of current, stale and failed copies, a removal that works or
  fails, and the route; each dialog lists every named item, the input first, with the count; a
  second quit key or a close request answers nothing; a list taller than the terminal says it
  scrolls, on a row of its own drawn whole at 80 × 24, 60 × 16 and 40 × 10; a terminal too small for
  the list, or too narrow for its buttons, offers Cancel alone; two tabs of one name told apart, a
  long name shortened in the middle; two paths that differ inside the shortened middle and two long
  untitled names get distinct labels; a wide name shortened by display columns, its end kept; a
  combining mark kept with its base; distinct names always get distinct labels over generated families
  of names; the rows of the list drawn apart at every width in the terminal and the GUI, numbered
  where no shortened name can show the difference), `tests/pty/test_unsaved_work.py` (the Scratchpad's input after the quit dialog's Save All
  and Discard), `tests/pty/test_quit_names_unsaved.py` (each case ends with a start on the same
  settings folder: Discard after the input's copy failed while the dialog was open, copies off, a
  copy that cannot be removed after Discard, after Save All and after the no-recovery-copy dialog,
  nothing writable, six unsaved items each listed, and Ctrl-Q twice in one write that loses
  nothing; two folders that differ inside the shortened middle listed apart, a wide name and a
  combined name shortened by their columns, a 30-column terminal too narrow for the buttons that
  offers Cancel alone, two names that differ in the middle drawn apart in a 40-column terminal, and
  names that drew alike listed apart), `tests/gui/app-flows.sh` flow `quit-names` (the GUI's rows of
  the list, one line each and apart, at the smallest window), `tests/pty/test_hot_exit.py` (twenty files and a SIGKILL among its cases;
  the rule for a tab that is unsaved when a copy arrives: a file with a lone carriage return and an
  edit is restored after a kill and saved, the same file without an edit gets no copy and a quit keeps
  nothing, an edit undone drops its copy, a CRLF file's edit comes back as CRLF, and the Restore command
  reads an earlier session's copy before this session's own; a line break typed at the end of a file
  without a final newline, and in an empty file, restored, undone to the file's bytes and redone),
  `LeanTests/HotExit.lean` `restoreChecks` (each row of the table of that rule, and a copy whose
  sequence is not the file's), `LeanTests/LineEndings.lean` "final newline" (every sequence of at most
  four operations among edits, Undo, Redo, Save and copies restored at a start and by the command, on
  seven file texts: a tab without unsaved changes holds the text Lean reads from its file and a save of
  it writes the text that was loaded or saved; each copy of at most eight characters into a tab with
  and without a final newline; both directions of the final newline, Undo, Redo, Save, copies on and
  off), `tests/pty/test_verdict_ground.py` `test_restored_line_end_undone_agrees_with_lake` (the real
  engine and Lake on the bytes on disk after the restore and Undo), the flow `hotexit-newline`
  (`tests/gui/final_newline_edit.txt`, `final_newline_restore.txt`: the same in the hidden GUI, with the
  toolchain's `lean` on the file), the theorems of `proofs/IdeilProofs/Core/Document.lean`,
  `tests/pty/test_crash.py` (the crash handler and the standard-error log), `tests/gui/app-flows.sh` flows
  `hotexit`, `hotexit-quit` and `recover` (`tests/gui/hotexit_edit.txt`,
  `hotexit_restore.txt`, `hotexit_quit.txt`, `hotexit_nocopy.txt`,
  `hotexit_noname.txt`, `recover_edit.txt`, `recover_offer.txt`,
  `recover_offer_nohome.txt`; the close button, the quit key and the menu's Quit while a quit dialog
  is open answer nothing), the flow `system-quit` (`tests/gui/system_quit_clean.txt`,
  `system_quit_dirty.txt`, `system_quit_ask.txt`: the app's own Quit Apple event from the test-only
  `c/ideil_selfquit.c`, loaded into the hidden instance only: a clean window quits, unsaved text with
  copies on hot-exits with its copy kept, with copies off the dialog opens and the app stays),
  `tests/pty/test_instances.py` (two instances on one settings folder: the same file, untitled tabs,
  Scratchpad inputs, one hot-exits and one is killed, both killed, a live instance's copies never
  taken, a save of the other instance; a copy truncated, rewritten, removed or replaced by a link,
  written again at the quit or named with why; the recovery folder swapped for a link, never written
  through; two computers staged by the test build's `IDEIL_TEST_HOST_ID`: computer B hot-exits,
  types, saves or discards in the quit dialog after it restored A's copy, A's copy is still there
  and A's next start shows its text; a folder without a computer's id counts as this computer's),
  `LeanTests/SharedSettingsFolder.lean` (the folder names parsed strictly, odd folders that hold
  copies offered, another computer's copies never removed, set aside or marked by the recovery code, every order of
  events; at a start, another computer's copy that the marker names, an older one of another computer
  with the newest copy's text, this computer's older copy when the newest is another computer's,
  another computer's older copy of another text (opened from where it is, not written again), and
  another computer's old temporary file and its folder all stay; File ▸ Restore from Recovery Copy of another computer's copy and a save leave that copy;
  `ours?` refuses another computer's copy and folder and a write of such a copy throws; when the
  hardware UUID cannot be read, the kept random id, the same at the next start, and a random one per
  process when none can be kept; a removed instance folder held again, a folder flush that fails once
  and twice), `tests/pty/test_instances.py` (two computers whose hardware ids cannot be read, each
  with a home of its own: each folder carries an id, B shows A's copy as another computer's and leaves
  it, A's next start takes its folder as its own), `tests/gui/ime_quit_check.sh` (marked text at the
  close button, the menu's Quit chosen without a key, `terminate:` and the Quit Apple event: kept by
  hot exit and restored, or named by the quit dialog; one case for each of the four places that commit
  it), the flow `quit-save-all` (`tests/gui/quit_save_all.txt` and
  `tests/gui/quit_save_all_restore.txt`: the input's copy is the one left after Save All),
  `tests/parity/vscode/hotexit.mjs` with `tests/parity/vscode/run.sh`
  (VS Code's behaviour observed in its pinned test copy, for the comparison);
- the fuzz targets `recovery-copy` and `settings-session` (`LeanTests/Fuzz/Project.lean`, run by
  `LeanTests/Fuzz/Runner.lean`): structured generators
  mixed with byte mutations; each must reach its oracle on at least 35 % of its inputs (at seed 7 and
  2,000 inputs, 49 % and 52 %), and the self-test plants a writer bug in each round trip;
- the folders: `LeanTests/LocalHardening.lean` (the recovery folder's modes, a shared temporary
  folder refused),
  `LeanTests/NoSettingsFolder.lean`, `tests/pty/test_nohome.py`;
- sessions: `LeanTests/SessionRestore.lean`, `LeanTests/SessionFolderRegressions.lean`,
  `tests/scenarios/84_session_restore.txt`, `tests/gui/session_mouse_1.txt` and
  `tests/gui/session_mouse_2.txt` through `scripts/gui-session-check.sh`;
- saving and loading: `tests/scenarios/crlf_edit_end_of_line.txt`, `tests/pty/test_line_endings.py`,
  `external_change_not_overwritten.txt`, `open_invalid_utf8_or_dir.txt`,
  `empty_file_roundtrip.txt`, `save_appeared_file.txt`, `save_as_existing_file.txt`,
  `LeanTests/UserFileOpen.lean`, `LeanTests/SafeSave.lean` (the writer on real files: a file that
  appeared, the races through a stand-in for another program between the look and the write,
  `TestHooks.saveStandIn`, links, hard links, modes, read-only files, folders, the answers, and sixty
  cases of the writer against the decision), `LeanTests/EditorFileRegressions.lean` (the disk
  check), `tests/pty/test_unsaved_work.py` (a reload that fails), `tests/gui/app-flows.sh` flow
  `saveconflict` (`tests/gui/save_conflict.txt`: both questions by mouse).

Proved: `proofs/IdeilProofs/Project/Recovery.lean`: `fileName_one_component` (a copy's name is a
single path component, never `.` or `..`), `dirFrom_eq_some_iff`, `root_some`;
`proofs/IdeilProofs/UI/BackupText.lean`: `decode_valid` (whatever `decode` accepts is `valid`). The
round trip `decode (encode b) = .ok b` is checked by the fuzz target, not proved.
`proofs/IdeilProofs/Core/SaveCheck.lean`: `decide_writes_iff` (a save writes exactly where nothing
is or the recorded file is), `decide_replace`, `decide_absent_file`, `decide_ofFound` (the answer
replaces that file and asks again about another), `disk_keep_file` (the disk check is quiet about a
regular file only when it recorded it or already said its notice). That the create is exclusive and
the swap checks what it moved aside is the system's part, tested, not proved.
`proofs/IdeilProofs/UI/QuitRule.lean`, about the quit rule's pure decision and the state functions
that use it: `named_or_kept` (when `mustName` gives no entry, each entry's item is named by the
record and in `removes`, or the entry's copy is `current` and its item in `keeps`); `mem_removes`,
`mem_keeps` and `not_mem_keeps_of_mem_removes` (an item is in `removes` exactly when the record
names it and an entry has it, in `keeps` exactly when the record does not name it and an entry has
it, never in both, also for two lists of entries); `mem_mustName`; `has_ofItems` and
`quitNamedNow_has` (the record of the quit question names an item exactly when it is the item of a
row of `State.quitItems`); `quitDialog_of_tab`, `quitDialog_inputOnly` and
`quitCommand_record_dialog` (when a row is a tab the dialog offers Save All and lists the names of
exactly the rows, in order; it is the input's `[Quit] [Cancel]` only when every row is the input;
the quit command makes the record and the dialog from the same rows); `has_union` and
`uncopiedQuit_has` (the record after the no-recovery-copy dialog names an item exactly when the
record before it does or one of the dialog's entries has it); `listed_perm` and
`listed_input_first` (the order of a dialog's list is a permutation of the entries, with no tab
before the Scratchpad's input); `rowsApart_spec` and `fitRows_apart` (two equal rows that `fitRows`
gives a dialog's list are rows of equal lines); `composingEntries_mustName` and
`composingEntries_current` (a
composition that is not in its tab makes `mustName` give that tab, and the check makes no copy
current that was not current in the entries given). They stop at the shell and speak of the entries
and the record they are given. Tested above, not proved: that the entries cover every unsaved item
and say truly what each copy holds after the quit's writes (`quitEntries`, `copyTrouble`); that the
record is that of a dialog the user answered; that the shell removes and keeps the copies these
functions name; that a quit on a signal, which skips `quitChecked`, writes the copies at once; that
the view draws the dialog's body; and that two different items get different labels (`labels`),
so that, with `fitRows_apart`, they are never drawn as the same row.

## Known limits

- A real power cut and a real log-out or restart of macOS were not staged; the write path is tested
  with a stand-in that fails at each step, and the system's quit request with the Quit Apple event a
  hidden test instance sends itself (the flow `system-quit`), which is what the Dock's Quit and a
  log-out send.
- A power loss before a copy's flush completes loses that copy's newest text (the older copy, or
  none, is what the disk holds): the bound on what a crash loses is the last flushed copy.
- A log-out while a quit dialog is open: IDEiL cancels the system's quit and waits for the answer,
  so macOS shows its own message that the log-out was interrupted by IDEiL; the user answers the
  dialog and logs out again.
- Another computer's copies are offered at every start of this computer until IDEiL on that
  computer removes them (it removes them when it restores them, or when its user saves or discards
  that text); this computer never removes them. Whether the other computer's IDEiL still runs is
  not known here, so a restored copy of a live instance there may be older than its text there.
- When the system cannot tell the hardware UUID and the platform's cache folder is cleared, the kept
  id changes once: this computer's older folders then count as another computer's (offered at every
  start, never removed). When no id can be kept at all, each process has an id of its own, and its
  copies are offered and never removed by the next start, so they stay in the folder.
- A folder of an older IDEiL (no computer's id) on a settings folder that two computers share counts
  as each computer's own: an older IDEiL that still runs on the other computer can lose such a copy.
- A quit on a signal with no copy possible (copies off, a folder that cannot be written) loses that
  text without a word, as above.
- What a crash loses is bounded by the delay above (the copy interval), not zero.
- The terminal's crash handler serializes a tab of more than 10,000 lines in a task, so for a few
  hundred milliseconds after an edit its text may be older than the chain's last durable copy; a
  fatal signal in that window replaces the newer copy with the older text, whole.
- Each instance holds its folder open, but the terminal's crash handler writes its copy by its path
  (`c/ideil_term.c`, inside a signal handler): a folder swapped for a link at the moment of a fatal
  signal can be written through once.
- An instance whose start time cannot be read (0) counts as running while a process of its pid
  exists, so its copies wait until that pid is free.
- A quit on a signal never waits: with copies off, or a recovery folder that cannot be written, it
  loses what no copy keeps, without a word. With copies on it writes each copy whose text changed,
  at once; what remains for a signal is the text typed since the last change it saw, and a
  composition of an input method (a signal commits nothing).
- A copy that the marker names is not restored at a start, but a file's open message still names a
  leftover copy and File ▸ Restore from Recovery Copy still reads it, until a start removes it.
- When nothing can be written (the recovery folder and its parent), the quit says so and the next
  start restores the discarded copies, as the quit said.
- Revert on a restored tab whose file cannot be read does nothing; Overwrite and Cancel work.
- A save replaces the file by a new one (a new inode): a program that holds the old file open and
  writes to it after the swap writes into the file set aside, which is removed. A file with several
  names keeps them by a write in place, which a failure can leave partly written. The buffer's
  recovery copy is removed after the save returned (`Ideil/UI/App/Commands.lean`), so a crash during
  the write still leaves the copy.
- Between the swap and the check of what it moved aside, a reader of the path may see the new text
  for an instant before it is put back.
- A file replaced by another with the same modification time, size and inode is not noticed; a tab
  restored from a recovery copy records the modification time only, so for it a file of the same
  time is not noticed either.
- On a volume that cannot swap two names in one step, the replace is a second look and a plain
  rename: a write by another program between the two is lost.
- A crash between the write of the new text and the swap leaves the new text beside the file
  (`.<name>.<clock>-<n>.save`); nothing removes it.
- The ACL and the extended attributes are copied where the system allows; a failure there is not
  reported. The file's flags and its creation date are not kept.
- A file of another user that IDEiL may write becomes the file of IDEiL's user when it is replaced
  (a rename cannot keep another user's ownership).
- A session file is named by Lean's `String.hash` of the root, which IDEiL does not define (the
  copies use FNV-1a for that reason); a toolchain whose `String.hash` differed would not find an
  earlier session.
