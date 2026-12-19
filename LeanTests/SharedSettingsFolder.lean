/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.UnsavedWork
import Ideil.Rt.TestBuild

/-!
# Recovery copies in a settings folder that two computers share

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=SharedSettingsFolder.run`). A
settings folder can be synchronized between two computers or lie on a network volume; whether an
IDEiL of the other computer still runs cannot be told on this one. Each instance's folder carries
its computer's id (`Recovery.hostId`), and this file stages the second computer in one process by
setting that id (`Recovery.hostRef`) between two starts (`Recovery.startOver`):

1. **Folder names** are parsed strictly (`Instance.ofName?`): an older name without a computer's id
   and a new one with it are instances, a sign, a `_`, a leading zero, capitals or another length
   are not; a folder with such a name that holds a copy is offered as copies directly in the
   recovery folder are (`Recovery.oddFolders`).
2. **Another computer's copies** are offered, marked `foreign`, and never removed, set aside or
   written by the recovery code (`Recovery.foreignCopy`, `removeCopy`, `markDiscarded`).
3. **The other computer's text survives every order of events**: computer B starts while A's copy
   is there and hot-exits, saves the file, discards the tab in the quit dialog, or quits with a
   copy of its own; A's copy is still there after each, and A's next start restores its text.
4. **The instance's own folder removed while IDEiL runs** is made and held again at the next write
   (`Recovery.hold`, `takeReheld`), and every copy is written again.
5. **A write whose folder flush fails** is made once more, and is not current when the flush fails
   again (`Recovery.writeChecked`).
-/

namespace LeanTests.SharedSettingsFolder

open Ideil.UI Ideil.Core Ideil.Term LeanTests.Support IdeilGui
open LeanTests.UnsavedWork (stepKeys stepCopies instanceFolders)

/-- Computer A's id. -/
def hostA : String := "aaaaaaaaaaaaaaaa"

/-- Computer B's id. -/
def hostB : String := "bbbbbbbbbbbbbbbb"

/-- The next start, on the computer `h`: a new instance (the one before counts as ended) whose
copies carry `h`. -/
def startOn (h : String) : IO Unit := do
  Ideil.Project.Recovery.startOver
  Ideil.Project.Recovery.hostRef.set (some h)
  copyReports.set #[]
  copyOutcomes.set {}
  removeFailures.set #[]

/-- The texts of the copies in the folders of computer `h`'s instances in `rdir`. -/
def textsOf (rdir : System.FilePath) (h : String) : IO (Array String) := do
  let mut out := #[]
  for f in ← instanceFolders rdir do
    let some i := Ideil.Project.Recovery.Instance.ofName? (f.fileName.getD "") | continue
    unless i.host == h do continue
    for n in ← Ideil.Rt.IO.listDir f do
      unless Ideil.Project.Recovery.isCopyName n do continue
      if let .ok (some b) ← Ideil.Project.Recovery.readCopy (f / n) then out := out.push b.text
  return out

/-! ## 1. Folder names -/

/-- Strict names: what `Instance.name` writes parses back, anything else does not. -/
def nameChecks (check : Check) : IO Unit := do
  let old : Ideil.Project.Recovery.Instance := { pid := 412, start := 1796600067430394,
                                                 nonce := "abcdefab" }
  let new := { old with host := hostA }
  let back := (Ideil.Project.Recovery.Instance.ofName? old.name,
    Ideil.Project.Recovery.Instance.ofName? new.name)
  check "names: an older name and a name with a computer's id parse back"
    (back == (some old, some new) && new.name == s!"inst-{hostA}-412-1796600067430394-abcdefab")
    s!"{repr back}"
  let odd := #["inst-0412-5-abcdefab", "inst-1_412-5-abcdefab", "inst-+412-5-abcdefab",
    "inst-412-5-ABCDEFAB", "inst-412-5-abcdefabc", "inst-412-5-abcd", "inst-412--5-abcdefab",
    "inst-412-5-ab-cdefab", "inst-AAAAAAAAAAAAAAAA-412-5-abcdefab", "inst-aaaa-412-5-abcdefab",
    "inst-412-5-abcdefag", "inst-412-5"]
  let parsed := odd.filter fun n => (Ideil.Project.Recovery.Instance.ofName? n).isSome
  check "names: a sign, a _, a leading zero, capitals, another length are no instance's"
    parsed.isEmpty s!"{parsed}"
  check "names: the computer's id is a hash of the hardware UUID, 16 hex digits, never the UUID"
    (Ideil.Project.Recovery.goodHostId (Ideil.Project.Recovery.hostIdOf "0e5a-uuid") &&
      Ideil.Project.Recovery.hostIdOf "0e5a-uuid" == Ideil.Project.Recovery.hostIdOf "0e5a-uuid" &&
      Ideil.Project.Recovery.hostIdOf "0e5a-uuid" != Ideil.Project.Recovery.hostIdOf "0e5b-uuid" &&
      Ideil.Project.Recovery.hostIdOf "" == "") ""
  let me ← Ideil.Project.Recovery.hostId
  check "names: this computer has an id (its hardware UUID can be read)"
    (Ideil.Project.Recovery.goodHostId me) me

/-- The variable that makes this executable a start of its own that only makes the computer's id
(`idChild`). -/
def idChildVar : String := "IDEIL_TEST_HOST_ID_CHILD"

/-- True if `home` is a scratch folder: under `/tmp`, `/private/tmp`, `/private/var/folders` or the
real `$TMPDIR`. The id child refuses any other home, so it never writes the user's cache folder. -/
def scratchHome (home : String) : IO Bool := do
  let tmp ← match ← IO.getEnv "TMPDIR" with
    | some t => if t.isEmpty then pure #[] else
        pure #[t, ← Ideil.Project.ConfigDir.canonical t]
    | none => pure #[]
  let roots := #["/tmp/", "/private/tmp/", "/private/var/folders/"] ++
    tmp.map (fun t => if t.endsWith "/" then t else t ++ "/")
  return !home.isEmpty && !(home.splitOn "/").contains ".." && roots.any (home.startsWith ·)

/-- The id child of this executable, when `idChildVar` is set: its exit code (`none`: not a
child). It makes the computer's id as a start of the test build does (`Recovery.hostId`, with the
test build's hooks, so `IDEIL_TEST_HOST_ID=unread` stands for a hardware UUID that cannot be read)
and prints it. `kill:<step>` kills this process with `SIGKILL` at that step of a durable write
(`TestHooks.durableStandIn`: `data`, `rename`, `dir`). It refuses (exit 2) unless `HOME` is a
scratch folder (`scratchHome`) and the hook says `unread`. -/
def idChild : IO (Option UInt32) := do
  let some v ← IO.getEnv idChildVar | return none
  let home := (← IO.getEnv "HOME").getD ""
  unless (← scratchHome home) && (← IO.getEnv "IDEIL_TEST_HOST_ID") == some "unread" do
    IO.eprintln s!"id child: refused (HOME {home})"
    return some 2
  Ideil.Rt.TestBuild.install
  if v.startsWith "kill:" then
    let step := (v.drop 5).toString
    Ideil.Rt.TestHooks.durableStandIn.set (some fun s => do
      if s == step then
        discard <| Ideil.Rt.IO.sysKill (← Ideil.Project.ConfigDir.selfPid).toUInt64 9
        -- the signal may land after `kill` returns: nothing of the write runs meanwhile
        IO.sleep 10000)
  IO.println (← Ideil.Project.Recovery.hostId)
  return some 0

/-- Starts `n` id children (`idChild`) at once with the home `home` and the mode `mode`, and waits
for each: what each printed (`""` when it printed no id; with what it said on standard error when it
failed) and its exit status. -/
def idChildren (home : System.FilePath) (n : Nat) (mode : String := "print") :
    IO (Array (String × UInt32)) := do
  let exe ← IO.appPath
  let mut cs := #[]
  for _ in [0:n] do
    let c ← Ideil.Rt.IO.spawnUngated
      { cmd := exe.toString,
        env := #[(idChildVar, some mode), ("HOME", some home.toString),
                 ("IDEIL_TEST_HOST_ID", some "unread"), ("XDG_CACHE_HOME", none),
                 ("IDEIL_TEST_UNITS", none), ("IDEIL_TEST_SHARD", none)] }
    cs := cs.push (c, ← Ideil.Rt.IO.drainTask c.stdout?, ← Ideil.Rt.IO.drainTask c.stderr?)
  let mut out := #[]
  for (c, t, e) in cs do
    let code ← c.wait
    let s := match ← IO.wait t with | .ok s => s.trimAscii.toString | .error _ => ""
    -- (what a child that failed said, for the check's message)
    let err := match ← IO.wait e with | .ok s => s | .error _ => ""
    out := out.push (if code == 0 || code == 137 then s else s!"{s} [{err.trimAscii}]", code)
  return out

/-- The text of the file `f` without its spaces and line end (`""`: no such file). -/
def kept (f : System.FilePath) : IO String :=
  try pure (← IO.FS.readFile f).trimAscii.toString catch _ => pure ""

/-- Why `Recovery.storedHostIdWhy` kept no id (`none`: it gave an id). -/
def whyOf (r : Except Ideil.Project.Recovery.IdMiss String) :
    Option Ideil.Project.Recovery.IdMiss :=
  match r with
  | .error m => some m
  | .ok _ => none

/-- The names in the folder of `f` other than the id file and its lock: what a write left. -/
def leftBeside (f : System.FilePath) : IO (Array String) := do
  let some d := f.parent | return #[]
  let names := (← System.FilePath.readDir d).map (·.fileName)
  return names.filter fun n => n != "id" && n != Ideil.Project.Recovery.idLockName

/-- When the hardware UUID cannot be read, the computer's id is a random one kept in its file
(`Recovery.idFile`, here a scratch one), the same at each start; when that file cannot be written,
each process has an id of its own; never empty. Every start returns the id the file holds when it
decides, and a good id in the file is never replaced: starts at once in one process (tasks) and in
many (this executable's `idChild`), a start killed at each step of its write, a link or a folder at
the file, a folder that takes no file. -/
def unreadIdChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.idFileOverride.get
  try
    let f := tmp / "cache" / "host" / "id"
    Ideil.Project.Recovery.idFileOverride.set (some f)
    let a ← Ideil.Project.Recovery.hostIdFrom ""
    let b ← Ideil.Project.Recovery.hostIdFrom ""
    let mode ← try pure (← f.metadata).byteSize catch _ => pure 0
    check "computer's id: when the hardware UUID cannot be read, a random id kept in its file, the \
      same at the next start"
      (Ideil.Project.Recovery.goodHostId a && a == b && (← kept f) == a && mode == 17)
      s!"{a} {b} {← kept f}"
    let me ← Ideil.Project.Recovery.hostIdFrom "0e5a-uuid"
    check "computer's id: a hardware UUID that can be read gives its hash, as before"
      (me == Ideil.Project.Recovery.hostIdOf "0e5a-uuid") me
    -- a damaged file (upper-case digits, a wrong length, other text, nothing) is replaced once by a
    -- new id, which the next start reads again
    for (what, text, k) in [("upper-case digits", "AAAAAAAAAAAAAAAA\n", 1),
        ("15 digits", "aaaaaaaaaaaaaaa\n", 2), ("17 digits", "aaaaaaaaaaaaaaaaa\n", 3),
        ("other text", "not an id at all\n", 4), ("nothing", "", 5)] do
      let h := tmp / s!"damaged-{k}" / "host" / "id"
      IO.FS.createDirAll (h.parent.getD tmp)
      IO.FS.writeFile h text
      Ideil.Project.Recovery.idFileOverride.set (some h)
      let x ← Ideil.Project.Recovery.hostIdFrom ""
      let y ← Ideil.Project.Recovery.hostIdFrom ""
      let left ← leftBeside h
      check s!"computer's id: a file with {what} is replaced once by a new id, which the next \
        start reads"
        (Ideil.Project.Recovery.goodHostId x && x == y && (← kept h) == x && left.isEmpty)
        s!"{x} {y} {← kept h} {left}"
    -- a start that read a damaged file (or none) while another start wrote an id before this one
    -- took the lock: it keeps the other's id, which stays in the file
    for (what, damaged) in [("a damaged file", true), ("no file", false)] do
      let h := tmp / s!"between-{damaged}" / "host" / "id"
      IO.FS.createDirAll (h.parent.getD tmp)
      if damaged then IO.FS.writeFile h "DAMAGED\n"
      let other ← IO.mkRef ""
      let first ← IO.mkRef true
      let mine ← Ideil.Project.Recovery.storedHostId h (beforeLock := do
        if ← first.get then
          first.set false
          other.set ((← Ideil.Project.Recovery.storedHostId h).getD ""))
      let o ← other.get
      check s!"computer's id: a start that read {what} while another wrote an id before it took \
        the lock keeps the other's id"
        (Ideil.Project.Recovery.goodHostId o && mine == some o && (← kept h) == o)
        s!"{mine} {o} {← kept h}"
    -- starts at once in one process, on a damaged file, on no file and on a good id: each returns
    -- the id the file holds afterwards, and a good id is never replaced
    let good := "0123456789abcdef"
    let mut agree := true
    let mut seen := ""
    for k in [0:50] do
      let h := tmp / s!"race-{k}" / "host" / "id"
      IO.FS.createDirAll (h.parent.getD tmp)
      match k % 3 with
      | 0 => IO.FS.writeFile h "DAMAGED\n"
      | 1 => pure ()
      | _ => IO.FS.writeFile h (good ++ "\n")
      let ts ← (List.range 16).mapM fun _ => IO.asTask (Ideil.Project.Recovery.storedHostId h)
      let ids := ts.map fun t => match t.get with | .ok (some i) => i | _ => ""
      let now ← kept h
      let left ← leftBeside h
      unless ids.all (· == now) && Ideil.Project.Recovery.goodHostId now && left.isEmpty &&
          (k % 3 != 2 || now == good) do
        agree := false
        seen := s!"round {k}: {ids} {now} {left}"
    check "computer's id: 16 starts at once in one process (50 rounds) all keep the one id the \
      file holds; a good id is never replaced"
      agree seen
    -- starts at once in separate processes of the test build, each in the same scratch home
    let mut pagree := true
    let mut pseen := ""
    for k in [0:12] do
      let home := tmp / s!"home-{k}"
      let h := home / "Library" / "Caches" / "ideil-cad" / "host" / "id"
      IO.FS.createDirAll (h.parent.getD tmp)
      if k % 2 == 0 then IO.FS.writeFile h "DAMAGED\n"
      let outs ← idChildren home 8
      let now ← kept h
      unless outs.all (fun (s, c) => c == 0 && s == now) &&
          Ideil.Project.Recovery.goodHostId now && (← leftBeside h).isEmpty do
        pagree := false
        pseen := s!"round {k}: {outs} {now} {← leftBeside h}"
    check "computer's id: 8 test-build processes started at once (12 rounds) all keep the one id \
      the file holds"
      pagree pseen
    -- a start killed at each step of its write: the next start keeps one id and leaves nothing
    for step in ["data", "rename", "dir"] do
      for damaged in [true, false] do
        let home := tmp / s!"kill-{step}-{damaged}"
        let h := home / "Library" / "Caches" / "ideil-cad" / "host" / "id"
        IO.FS.createDirAll (h.parent.getD tmp)
        if damaged then IO.FS.writeFile h "DAMAGED\n"
        let killed ← idChildren home 1 s!"kill:{step}"
        let outs ← idChildren home 3
        let now ← kept h
        check s!"computer's id: a start killed at the step {step} of its write \
          ({if damaged then "a damaged file" else "no file"}): the next starts keep one id, no \
          temporary file is left and no lock blocks"
          (killed.all (·.2 != 0) && outs.all (fun (s, c) => c == 0 && s == now) &&
            Ideil.Project.Recovery.goodHostId now && (← leftBeside h).isEmpty)
          s!"{killed} {outs} {now} {← leftBeside h}"
    -- a link at the file: never followed, never replaced; each process gets an id of its own
    let lk := tmp / "linked" / "host" / "id"
    IO.FS.createDirAll (lk.parent.getD tmp)
    let target := tmp / "linked" / "elsewhere"
    IO.FS.writeFile target (good ++ "\n")
    discard <| Ideil.Rt.IO.runUngated
      { cmd := "/bin/ln", args := #["-s", target.toString, lk.toString] }
    let viaLink ← Ideil.Project.Recovery.storedHostId lk
    check "computer's id: a link at the file is not followed and not replaced: no id is kept"
      (viaLink.isNone && (← Ideil.Rt.IO.isLink lk) && (← kept target) == good)
      s!"{viaLink} {← kept target}"
    -- a link at the lock: a damaged file is not replaced (no lock), an empty name still takes one
    let ll := tmp / "lock-linked" / "host" / "id"
    IO.FS.createDirAll (ll.parent.getD tmp)
    discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/ln", args := #["-s", target.toString,
      ((ll.parent.getD tmp) / Ideil.Project.Recovery.idLockName).toString] }
    IO.FS.writeFile ll "DAMAGED\n"
    let r1 ← Ideil.Project.Recovery.storedHostId ll
    let still ← kept ll
    IO.FS.removeFile ll
    let r2 ← Ideil.Project.Recovery.storedHostId ll
    check "computer's id: with a link at the lock, a damaged file is left as it is and an empty \
      name takes a new id exclusively"
      (r1.isNone && still == "DAMAGED" && r2.isSome && r2 == some (← kept ll) &&
        (← kept target) == good)
      s!"{r1} {still} {r2} {← kept ll}"
    -- a folder that takes no file: no id can be kept; a good id already there is read
    let ro := tmp / "read-only" / "host"
    IO.FS.createDirAll ro
    discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["500", ro.toString] }
    let r3 ← Ideil.Project.Recovery.storedHostId (ro / "id")
    discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["700", ro.toString] }
    IO.FS.writeFile (ro / "id") (good ++ "\n")
    discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["500", ro.toString] }
    let r4 ← Ideil.Project.Recovery.storedHostId (ro / "id")
    discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["700", ro.toString] }
    check "computer's id: a folder that takes no file keeps no id; a good id already there is read"
      (r3.isNone && r4 == some good) s!"{r3} {r4}"
    let w3 ← do
      discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["700", ro.toString] }
      IO.FS.removeFile (ro / "id")
      discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["500", ro.toString] }
      let w ← Ideil.Project.Recovery.storedHostIdWhy (ro / "id")
      discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["700", ro.toString] }
      pure w
    check "computer's id: the reason for a folder that takes no file is that it cannot be written"
      (whyOf w3 == some .notWritable) s!"{repr (whyOf w3)}"
    -- a file that cannot be read (mode 000) holding a good id: left as it is, no id kept, the
    -- reason said
    let ur := tmp / "unreadable" / "host" / "id"
    IO.FS.createDirAll (ur.parent.getD tmp)
    IO.FS.writeFile ur (good ++ "\n")
    discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["000", ur.toString] }
    let u1 ← Ideil.Project.Recovery.storedHostIdWhy ur
    let u2 ← Ideil.Project.Recovery.storedHostIdWhy ur
    discard <| Ideil.Rt.IO.runUngated { cmd := "/bin/chmod", args := #["600", ur.toString] }
    check "computer's id: an id file that cannot be read is left as it is and keeps no id"
      (whyOf u1 == some .unreadable && whyOf u2 == some .unreadable && (← kept ur) == good &&
        (← leftBeside ur).isEmpty)
      s!"{repr (whyOf u1)} {repr (whyOf u2)} {← kept ur} {← leftBeside ur}"
    -- the lock held by another holder all along: a damaged file is left, the reason is the lock,
    -- and the start gives up after its count of tries
    let hl := tmp / "held-lock" / "host" / "id"
    let hdir := hl.parent.getD tmp
    IO.FS.createDirAll hdir
    IO.FS.writeFile hl "DAMAGED\n"
    IO.FS.writeFile (hdir / Ideil.Project.Recovery.idLockName) ""
    let holder ← IO.FS.Handle.mk (hdir / Ideil.Project.Recovery.idLockName) .read
    let held ← holder.tryLock
    let tries ← IO.mkRef 0
    let hw ← Ideil.Project.Recovery.storedHostIdWhy hl (beforeLock := tries.modify (· + 1))
    holder.unlock
    check "computer's id: a lock held all along: the damaged file is left, the reason is the \
      lock, after the count of tries"
      (held && whyOf hw == some .lockBusy && (← kept hl) == "DAMAGED" &&
        (← tries.get) == Ideil.Project.Recovery.idRounds)
      s!"{held} {repr (whyOf hw)} {← kept hl} {← tries.get}"
    check "computer's id: each reason for keeping no id is said in words"
      ([Ideil.Project.Recovery.IdMiss.unreadable, .notPlain, .lockBusy, .damagedNoLock,
        .notWritable].map Ideil.Project.Recovery.IdMiss.text ==
        ["the id file cannot be read",
         "something other than a plain file is at the id file's name",
         "the lock beside the id file is held longer than the bound",
         "the id file holds no id and its folder gives no file lock",
         "the id file's folder cannot be written"]) ""
    -- a file that cannot be kept: a folder where the file should be
    let g := tmp / "blocked" / "id"
    IO.FS.createDirAll g
    Ideil.Project.Recovery.idFileOverride.set (some g)
    let c ← Ideil.Project.Recovery.hostIdFrom ""
    let d ← Ideil.Project.Recovery.hostIdFrom ""
    check "computer's id: when no id can be kept, each process gets a random one, never empty"
      (Ideil.Project.Recovery.goodHostId c && Ideil.Project.Recovery.goodHostId d && c != d)
      s!"{c} {d}"
  finally
    Ideil.Project.Recovery.idFileOverride.set saved

/-- A copy of `file` (canonical path `canon`, root `root`) with the text `text`, written at `time`
into the folder `f` (made when missing). -/
def plant (f : System.FilePath) (canon root text : String) (time : Nat) : IO System.FilePath := do
  IO.FS.createDirAll f
  let b : Backup := { kind := .file, path := canon, root, time, text }
  let p := f / Ideil.Project.Recovery.fileName canon
  IO.FS.writeFile p b.encode
  return p

/-- An odd folder that holds a copy is offered; an ended instance's folder of this computer is
offered and emptied; another computer's folder is offered and left as it is. -/
def oddChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.dirOverride.get
  let rdir := tmp / "recover"
  Ideil.Project.Recovery.dirOverride.set (some rdir)
  try
    startOn hostA
    let proj := tmp / "proj"
    IO.FS.createDirAll proj
    let root ← Ideil.Project.ConfigDir.canonical proj.toString
    let mut planted := #[]
    for (n, i) in #["inst-1_412-5-abcdefab", "old", "inst-0412-5-abcdefab"].zipIdx do
      let file := proj / s!"f{i}.lean"
      IO.FS.writeFile file "def f := 1\n"
      let canon ← Ideil.Project.Recovery.canonicalOf file
      planted := planted.push (← plant (rdir / n) canon root s!"-- odd folder {i}\n" (100 + i))
    let (items, bad) ← Ideil.Project.Recovery.loadFor root
    let texts := (items.map (·.backup.text)).qsort (· < ·)
    check "odd folders: a folder whose name is no instance's but that holds copies is offered"
      (texts == #["-- odd folder 0\n", "-- odd folder 1\n", "-- odd folder 2\n"] && bad.isEmpty &&
        items.all (!·.foreign)) s!"{texts} {bad}"
  finally
    Ideil.Project.Recovery.dirOverride.set saved

/-! ## 2 and 3. Another computer's copies, in every order of events -/

/-- Computer A edits `a.lean` and its copy is written (A keeps running or ends: it cannot be told
on B). Then computer B starts on the same settings folder and runs `bSteps`; afterwards A's copy is
still there with its text, and A's next start restores that text. -/
def order (check : Check) (tmp : System.FilePath) (name : String) (keys : Array Key)
    (setup : State → State := id) : IO Unit := do
  let rdir := tmp / s!"recover-{name}"
  Ideil.Project.Recovery.dirOverride.set (some rdir)
  let a := tmp / s!"{name}.lean"
  IO.FS.writeFile a "def a := 1\n"
  let tr ← Stub.new 60 12
  -- computer A: an edit, its copy written
  startOn hostA
  let some sh ← stepKeys tr { st := ← initialState #[a] "" 60 12 }
    | check s!"order of events: {name}: A" false ""
  let some sh ← stepKeys tr sh #[.char 'A'] | check s!"order of events: {name}: A types" false ""
  let some _ ← stepCopies tr sh | check s!"order of events: {name}: A's copy" false ""
  let aText := "Adef a := 1\n"
  check s!"order of events: {name}: A's copy is written in A's folder"
    ((← textsOf rdir hostA) == #[aText]) ""
  -- computer B starts on the same settings folder
  startOn hostB
  let st ← initialState #[a] "" 60 12
  check s!"order of events: {name}: B restores A's text, and says it is another computer's \
    copy, which stays"
    (st.cur.buf.lines == #["Adef a := 1"] && st.cur.doc.dirty &&
      (st.message.splitOn "another computer's copy, which stays in the recovery folder until \
        IDEiL on that computer removes it").length == 2) st.message
  check s!"order of events: {name}: B does not take A's copy over" st.restoredCopies.isEmpty ""
  let mut sh : Shell := { st := setup st }
  let mut quit := false
  for k in keys do
    match ← stepKeys tr sh #[k] with
    | some sh' => sh := sh'
    | none => quit := true; break
  unless quit do
    let some sh' ← stepCopies tr sh | quit := true
    if !quit then
      let r ← stepKeys tr sh' #[.ctrl 'q']
      if r.isNone then quit := true
      else
        -- a dialog asks: Discard
        let r2 ← stepKeys tr (r.getD sh') #[.tab, .enter]
        quit := r2.isNone
  check s!"order of events: {name}: B quit" quit ""
  check s!"order of events: {name}: A's copy is still there with A's text after B"
    ((← textsOf rdir hostA) == #[aText])
    s!"{← textsOf rdir hostA}"
  -- computer A starts again
  startOn hostA
  let st ← initialState #[a] "" 60 12
  let tabs := st.allDocs.filter (·.doc.dirty)
  let disk ← IO.FS.readFile a
  check s!"order of events: {name}: A's next start restores A's text (or B saved it into the file)"
    (disk == aText || tabs.any fun d => d.buf.lines == #["Adef a := 1"])
    s!"{tabs.map (·.buf.lines)} {st.message}"

/-- The orders of events: B hot-exits after restoring A's copy, B types and hot-exits, B saves the
file, B discards in the quit dialog. -/
def orderChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.dirOverride.get
  try
    order check tmp "hot-exit" #[]
    order check tmp "typed" #[.char 'B']
    order check tmp "saved" #[.ctrl 's']
    order check tmp "discarded" #[] fun st =>
      { st with configSaved := { st.configSaved with askToSaveOnQuit := some true } }
    -- a direct removal of another computer's copy is refused, and the marker never names it
    let rdir := tmp / "recover-direct"
    Ideil.Project.Recovery.dirOverride.set (some rdir)
    startOn hostB
    let c ← plant (rdir / s!"inst-{hostA}-7-1-0000abcd") "/w/x.lean" "/w" "x" 1
    let gone ← removeCopy c
    let marked ← Ideil.Project.Recovery.markDiscarded #[c]
    check "foreign: a removal of another computer's copy leaves it, and is no failure"
      (gone && (← c.pathExists) && (← removeFailures.get).isEmpty) ""
    check "foreign: the marker never names another computer's copy"
      (marked && (← Ideil.Project.Recovery.readMarker rdir) == some #[]) ""
    -- the removal of a copy that is gone, from another computer's empty folder, leaves the folder
    let empty := rdir / s!"inst-{hostA}-8-1-0000abce"
    IO.FS.createDirAll empty
    let gone2 ← removeCopy (empty / "0000000000000000-z.lean")
    check "foreign: another computer's empty instance folder stays after a removal in it"
      (gone2 && (← empty.isDir)) ""
    -- another computer's copy that cannot be read is left where it is, not set aside
    let bad := rdir / s!"inst-{hostA}-7-1-0000abcd" / "0000000000000000-y.lean"
    IO.FS.writeFile bad "damaged"
    let (_, refused) ← Ideil.Project.Recovery.loadFor "/w"
    check "foreign: a damaged copy of another computer is left where it is"
      ((← bad.pathExists) && refused.isEmpty) s!"{refused}"
  finally
    Ideil.Project.Recovery.dirOverride.set saved

/-! ## Another computer's copies at a start and at a save -/

/-- At a start on computer B, each of another computer's copies stays: one that the marker names,
an older one with the text of the newest copy of its place, and this computer's older copy when the
newest copy of its place is another computer's; File ▸ Restore from Recovery Copy of another
computer's copy, then a save of the file, leaves that copy too. -/
def foreignStartChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.dirOverride.get
  try
    let proj := tmp / "proj"
    IO.FS.createDirAll proj
    let root ← Ideil.Project.ConfigDir.canonical proj.toString
    let fileAt (n : String) : IO String := do
      IO.FS.writeFile (proj / n) "def x := 1\n"
      Ideil.Project.Recovery.canonicalOf (proj / n)
    let aDir (rdir : System.FilePath) := rdir / s!"inst-{hostA}-7-1-0000abcd"
    -- an ended instance of this computer (B): pid 7 did not start at time 1
    let bDir (rdir : System.FilePath) := rdir / s!"inst-{hostB}-7-1-0000beef"
    -- 1. the marker names another computer's copy: it stays
    let rdir := tmp / "recover-marked"
    Ideil.Project.Recovery.dirOverride.set (some rdir)
    startOn hostB
    let c ← plant (aDir rdir) (← fileAt "m.lean") root "-- A's text\n" 5
    let line := match ← Ideil.Project.Recovery.readCopy c with
      | .ok (some b) => Ideil.Project.Recovery.markLine (Ideil.Project.Recovery.markName rdir c) b
      | _ => ""
    discard <| Ideil.Project.Recovery.writeMarker rdir #[line]
    discard <| Ideil.Project.Recovery.loadFor root
    check "foreign at a start: a copy of another computer that the marker names stays"
      (!line.isEmpty && (← c.pathExists)) line
    -- 2. an older copy of another computer with the newest copy's text: it stays
    let rdir := tmp / "recover-same"
    Ideil.Project.Recovery.dirOverride.set (some rdir)
    startOn hostB
    let canon ← fileAt "s.lean"
    let older ← plant (aDir rdir) canon root "-- the same text\n" 1
    let newer ← plant (bDir rdir) canon root "-- the same text\n" 2
    let (items, _) ← Ideil.Project.Recovery.loadFor root
    check "foreign at a start: an older copy of another computer with the newest copy's text stays"
      ((← older.pathExists) && (← newer.pathExists) && items.size == 1) s!"{items.size}"
    -- 3. this computer's older copy, when the newest copy is another computer's: it stays
    let rdir := tmp / "recover-local"
    Ideil.Project.Recovery.dirOverride.set (some rdir)
    startOn hostB
    let canon ← fileAt "l.lean"
    let localOld ← plant (bDir rdir) canon root "-- kept text\n" 1
    let foreignNew ← plant (aDir rdir) canon root "-- kept text\n" 2
    discard <| Ideil.Project.Recovery.loadFor root
    check "foreign at a start: this computer's older copy stays when the newest is another \
      computer's" ((← localOld.pathExists) && (← foreignNew.pathExists)) ""
    -- 5. another computer's older copy of another text than the newest copy: opened from where it
    -- is, never written again as an untitled copy or removed
    let rdir5 := tmp / "recover-other-text"
    Ideil.Project.Recovery.dirOverride.set (some rdir5)
    startOn hostB
    let canon5 ← fileAt "o.lean"
    let fOld ← plant (aDir rdir5) canon5 root "-- A's older text\n" 1
    discard <| plant (bDir rdir5) canon5 root "-- B's newer text\n" 2
    let (items5, _) ← Ideil.Project.Recovery.loadFor root
    let aNames ← Ideil.Rt.IO.listDir (aDir rdir5)
    check "foreign at a start: another computer's older copy of another text opens from where it \
      is, and is not written again or removed"
      ((← fOld.pathExists) && aNames.size == 1 &&
        items5.any (·.copy == fOld.toString)) s!"{aNames} {items5.map (·.copy)}"
    -- 6. another computer's folder that holds only an old temporary file: both stay
    let rdir6 := tmp / "recover-temp"
    Ideil.Project.Recovery.dirOverride.set (some rdir6)
    startOn hostB
    IO.FS.createDirAll (aDir rdir6)
    let stale := aDir rdir6 / ".x.lean.1-0.tmp"
    IO.FS.writeFile stale "half"
    discard <| Ideil.Rt.IO.runUngated
      { cmd := "/usr/bin/touch", args := #["-t", "200001010000", stale.toString] }
    discard <| Ideil.Project.Recovery.loadFor root
    check "foreign at a start: another computer's old temporary file and its folder stay"
      ((← stale.pathExists) && (← (aDir rdir6).pathExists)) ""
    -- the one gate of every change by path: another computer's copy and folder are refused
    let refusedC := (← Ideil.Project.Recovery.ours? foreignNew).isNone
    let refusedF := (← Ideil.Project.Recovery.ours? (aDir rdir)).isNone
    let acceptedL := (← Ideil.Project.Recovery.ours? localOld).isSome
    let wrote ← try Ideil.Project.Recovery.writeChecked foreignNew "x".toUTF8; pure true
      catch _ => pure false
    check "foreign: another computer's copy and folder cannot be changed (ours? refuses them, a \
      write throws and leaves the copy), this computer's can"
      (refusedC && refusedF && acceptedL && !wrote &&
        (← IO.FS.readFile foreignNew).endsWith "-- kept text\n")
      s!"{refusedC} {refusedF} {acceptedL} {wrote}"
    -- 4. File ▸ Restore from Recovery Copy of another computer's copy, then a save
    let rdir := tmp / "recover-told"
    Ideil.Project.Recovery.dirOverride.set (some rdir)
    startOn hostB
    let r := proj / "r.lean"
    IO.FS.writeFile r "def r := 1\n"
    let tr ← Stub.new 60 12
    let some sh ← stepKeys tr { st := ← initialState #[r] "" 60 12 }
      | check "foreign at a save: B starts" false ""
    -- A writes its copy while B runs, so B's start did not restore it
    let ca ← plant (aDir rdir) (← Ideil.Project.Recovery.canonicalOf r) root "def r := 2\n" 9
    let mut cur ← runJob {} sh (.readRecovery r)
    for _ in [0:50] do
      if cur.st.cur.buf.lines == #["def r := 2"] then break
      IO.sleep 10
      let some s2 ← stepKeys tr cur | break
      cur := s2
    let loaded := cur.st.cur.buf.lines == #["def r := 2"]
    let told := (← toldCopies.get).contains ca
    let some after ← stepKeys tr cur #[.ctrl 's'] | check "foreign at a save: B saves" false ""
    discard <| stepCopies tr after
    check "foreign at a save: Restore from Recovery Copy loads another computer's copy, and a save \
      of the file leaves that copy" (loaded && told && (← IO.FS.readFile r) == "def r := 2\n" &&
        (← ca.pathExists))
      s!"loaded {loaded}, told {told}, file {← IO.FS.readFile r}, copy kept {← ca.pathExists}"
  finally
    Ideil.Project.Recovery.dirOverride.set saved

/-! ## 4 and 5. The instance's folder removed, a folder flush that fails -/

/-- A removed instance folder is held again at the next write; a write whose folder flush fails
twice is not current. -/
def heldChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.dirOverride.get
  let rdir := tmp / "recover"
  Ideil.Project.Recovery.dirOverride.set (some rdir)
  try
    startOn hostA
    let some d ← Ideil.Project.Recovery.dir | check "held: a folder" false ""
    let b : Backup := { kind := .scratch, root := "/p", text := "one" }
    Ideil.Project.Recovery.writeChecked (d / "c1") b.encode.toUTF8
    discard <| Ideil.Project.Recovery.takeReheld
    Ideil.Rt.IO.removeAll d
    let r ← try Ideil.Project.Recovery.writeChecked (d / "c1") b.encode.toUTF8; pure ""
      catch e => pure (toString e)
    check "held: a removed instance folder is made and held again at the next write"
      (r.isEmpty && (← (d / "c1").pathExists) && (← Ideil.Project.Recovery.takeReheld)) r
    check "held: … and that is said once" (!(← Ideil.Project.Recovery.takeReheld)) ""
    -- the folder's flush fails once: written again, current
    let fails ← IO.mkRef 1
    Ideil.Rt.TestHooks.durableStandIn.set (some fun s => do
      if s == "dir" && (← fails.get) > 0 then
        fails.modify (· - 1)
        throw (IO.userError "stand-in: the flush failed"))
    let r1 ← try Ideil.Project.Recovery.writeChecked (d / "c2") b.encode.toUTF8; pure ""
      catch e => pure (toString e)
    check "flush: a folder flush that fails once is made again, and the copy is current"
      r1.isEmpty r1
    -- it fails every time: the write fails with why
    fails.set 1000
    let r2 ← try Ideil.Project.Recovery.writeChecked (d / "c3") b.encode.toUTF8; pure ""
      catch e => pure (toString e)
    check "flush: a folder flush that fails again makes the copy not current, with why"
      (r2.startsWith "the recovery folder could not be flushed to the disk (stand-in") r2
  finally
    Ideil.Rt.TestHooks.durableStandIn.set none
    Ideil.Project.Recovery.dirOverride.set saved

/-- Every check of this file. -/
def run (check : Check) : IO Unit := do
  let host ← Ideil.Project.Recovery.hostRef.get
  try
    nameChecks check
    unreadIdChecks check
    oddChecks check
    orderChecks check
    foreignStartChecks check
    heldChecks check
  finally
    Ideil.Project.Recovery.startOver
    Ideil.Project.Recovery.hostRef.set host

end LeanTests.SharedSettingsFolder
