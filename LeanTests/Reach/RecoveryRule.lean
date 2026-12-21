/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.Reach.Graph

/-!
# The recovery rule of the reach gate

A recovery copy, or the folder of an instance, of another computer is never removed, renamed or
written by IDEiL's recovery code (`docs/SECURITY.md` S-11); the Explorer acts on the files that the
user selects. In `Ideil/Project/Recovery.lean` every such
change takes an `Ours` (`Recovery.ours?`), whose constructor is private to that file. This rule
holds the code outside that file to it, on the built environment of the programs: no declaration
outside `Ideil.Project.Recovery` refers both to a constant of `Ideil.Project.Recovery` and to a
function that removes, renames, writes or changes the permissions of a file by its path, unless
`LeanTests/Reach/Allow.lean` (`recoveryAllow`) names it with its reason. So a path that the code
gets from the recovery functions and changes in the same declaration is a finding: it must go
through `Recovery.ours?`. The functions that change a path are found by what they do, not by a list
of wrappers:

* the primitives: IDEiL's C bindings that remove or rename a path or create a file
  (`rtBindings`), its `sysOpen` with a kind that writes (`sysOpenKinds`), and the toolchain's
  removals, rename and permission change (`changePrims`) and its handle opened in a mode to write
  (`modeOpeners`), each found in a value by `opensToWrite` when its mode or kind is not a constant
  that reads;
* every function of the toolchain from which a primitive is reachable through the toolchain's own
  values (`toolchainChangers`: `IO.FS.writeFile`, `IO.FS.removeDirAll` and their wrappers);
* every function of IDEiL's runtime (`Ideil.Rt`) from which a primitive or a toolchain changer is
  reachable through the runtime's own values (`runtimeChangers`: `Rt.IO.writeFile`,
  `Rt.IO.writeChecked`, `Rt.IO.Fd.openWrite` and every later wrapper there);
* the Explorer's moves to the Trash (`explorerChangers`).

What it does not see:

* a recovery path handed to a helper outside `Ideil.Rt` that does not itself refer to the recovery
  functions (the helper changes it unseen), or a path kept in a structure and changed elsewhere;
* a change through a descriptor that another declaration opened (`Rt.IO.sysWrite`,
  `sysFtruncate`, `sysCopyMeta` on a descriptor handed in): only the open that can write is a
  change here;
* the creation of a missing folder (`mkdir`, `ensureDir`, `ensureRoot`): it removes and overwrites
  nothing.
-/

open Lean

namespace LeanTests.Reach.RecoveryRule

/-- The module whose constants are the recovery folder's functions. -/
def recoveryModule : Name := `Ideil.Project.Recovery

/-- IDEiL's C bindings that remove or rename a file or a folder by its path, or create or open a
file to change it in place: the primitives of the runtime's changers (`runtimeChangers`). Its
`sysOpen` takes a kind and is a primitive only with a kind that writes (`sysOpenKinds`). -/
def rtBindings : Array Name :=
  #[`Ideil.Rt.IO.sysUnlink, `Ideil.Rt.IO.sysRmdir, `Ideil.Rt.IO.sysRename,
    `Ideil.Rt.IO.sysRenameExcl, `Ideil.Rt.IO.sysRemoveTree, `Ideil.Rt.IO.sysOpenExcl,
    `Ideil.Rt.IO.sysOpenInPlace, `Ideil.Rt.IO.sysRenameSwap]

/-- The Explorer's moves to the Trash (`Ideil.Project.Tree.trash`, `trashWith`,
`Library.trashOrRemove`), which ask the system to move a path: named, because the move is not a
call of a binding above. -/
def explorerChangers : Array Name :=
  #[`Ideil.Project.Tree.trash, `Ideil.Project.Tree.trashWith,
    `Ideil.Project.Library.trashOrRemove]

/-- The named changers, each of which an environment checked must hold (`lines` reports the ones
it holds, so a stale name is seen): the bindings (`rtBindings`), `Rt.IO.sysOpen` and the Explorer's
moves to the Trash (`explorerChangers`). -/
def changers : Array Name := rtBindings.push `Ideil.Rt.IO.sysOpen ++ explorerChangers

/-- `Ideil.Rt.IO.sysOpen` (index of its kind argument: 1) and the kinds that only read
or lock (0, 4, 5 and 6 in `c/ideil_sys.c`). A call with
any other kind, or with a kind that is not a literal, opens the path to write
(`O_WRONLY | O_CREAT` and `O_TRUNC` or `O_APPEND`). -/
def sysOpenKinds : Name × Nat × Array Nat := (`Ideil.Rt.IO.sysOpen, 1, #[0, 4, 5, 6])

/-- Whether `e` is the literal natural number `k` of a numeric type (`OfNat.ofNat _ k _`, or a raw
literal). -/
def literalNat? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal k) => some k
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).consumeMData with
      | .lit (.natVal k) => some k
      | _ => none
    else none

/-- The toolchain's functions that open a path in the mode given by an argument, each with that
argument's index: `IO.FS.Handle.mk` (the primitive) and `IO.FS.withFile`, which hands its mode on
to it. Such a call changes a file unless its mode is the constant `IO.FS.Mode.read`
(`opensToWrite`). -/
def modeOpeners : Array (Name × Nat) :=
  #[(``IO.FS.Handle.mk, 1), (``IO.FS.withFile, 2)]

/-- The toolchain's primitives that remove or rename a file or a folder by its path, or change its
permissions. -/
def changePrims : Array Name :=
  #[``IO.FS.removeFile, ``IO.FS.removeDir, ``IO.FS.rename, ``IO.setAccessRights]

/-- Whether `e` opens a path to change it: an application of a `modeOpeners` function whose mode
is not the constant `IO.FS.Mode.read`, or of `Rt.IO.sysOpen` whose kind is not a literal kind that
reads (`sysOpenKinds`), or such a function passed as a value (its mode then unknown). -/
partial def opensToWrite (e : Expr) : Bool :=
  let (so, si, reads) := sysOpenKinds
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match modeOpeners.find? (f.isConstOf ·.1) with
    | some (_, i) => args.size ≤ i || !args[i]!.isConstOf ``IO.FS.Mode.read || args.any opensToWrite
    | none =>
      if f.isConstOf so then
        args.size ≤ si || !((literalNat? args[si]!).any reads.contains) || args.any opensToWrite
      else opensToWrite f || args.any opensToWrite
  | .const n _ => modeOpeners.any (·.1 == n) || n == so
  | .lam _ t b _ | .forallE _ t b _ => opensToWrite t || opensToWrite b
  | .letE _ t v b _ => opensToWrite t || opensToWrite v || opensToWrite b
  | .mdata _ b | .proj _ _ b => opensToWrite b
  | _ => false

/-- The opener a finding of `opensToWrite` names: `Rt.IO.sysOpen` when `e` refers to it, else the
toolchain's handle (`IO.FS.Handle.mk`, which `IO.FS.withFile` hands its mode on to). -/
def writeOpener (e : Expr) : Name :=
  if (e.find? (·.isConstOf sysOpenKinds.1)).isSome then sysOpenKinds.1 else ``IO.FS.Handle.mk

/-- The toolchain's changers of `w`: every constant of the toolchain from which a removal, a
rename or a change of permissions by path (`changePrims`) or an open to change a file
(`opensToWrite`, outside the `modeOpeners` themselves) is reachable through the toolchain's own
values (`World.reach`: the search does not go into IDEiL's code), each with the constant it
reaches it through. So `IO.FS.writeFile`, `IO.FS.writeBinFile`, `IO.FS.removeDirAll` and any
wrapper of them are changers by what they do, not by a list of names. -/
def toolchainChangers (w : World) (users : Std.HashMap Name (Array Name)) :
    Std.HashMap Name Name := Id.run do
  let mut base := changePrims.filter w.env.contains
  for (n, ci) in w.env.constants.map₁ do
    if w.isSubject n || modeOpeners.any (·.1 == n) then continue
    if (ci.value?.map opensToWrite).getD false then base := base.push n
  let via := World.reach users base w.isSubject
  let mut out : Std.HashMap Name Name := {}
  for (n, next) in via do
    unless w.isSubject n do out := out.insert n next
  return out

/-- Whether `n` is a constant of IDEiL's runtime (a module under `Ideil.Rt`). -/
def inRuntime (w : World) (n : Name) : Bool := (`Ideil.Rt).isPrefixOf (w.moduleOf n)

/-- The runtime's changers of `w`: every constant of IDEiL's runtime (`inRuntime`) from which a
binding of `rtBindings`, an open to change a file (`opensToWrite`: `Rt.IO.sysOpen` with a kind that
writes, a handle opened to write), a toolchain primitive (`changePrims`) or a toolchain changer
(`tc`, `toolchainChangers`) is reachable through the runtime's own values (the search does not
leave `Ideil.Rt`), each with the constant it reaches it through. So `Rt.IO.writeFile`,
`Rt.IO.remove`, `Rt.IO.writeChecked` and each new wrapper of them are changers by what they do. -/
def runtimeChangers (w : World) (users : Std.HashMap Name (Array Name))
    (tc : Std.HashMap Name Name) : Std.HashMap Name Name := Id.run do
  let mut base := (rtBindings ++ changePrims).filter w.env.contains
  for (n, _) in tc do base := base.push n
  for (n, ci) in w.env.constants.map₁ do
    if inRuntime w n && n != sysOpenKinds.1 && (ci.value?.map opensToWrite).getD false then
      base := base.push n
  let via := World.reach users base (!inRuntime w ·)
  let mut out : Std.HashMap Name Name := {}
  for (n, next) in via do
    if inRuntime w n then out := out.insert n next
  return out

/-- The findings of `w`, as `R <module> <declaration> <recovery constant> <changer>` lines: each
declaration outside the recovery module (and outside the toolchain and the tests) that refers to a
constant of the recovery module and to a changer (a runtime changer, `runtimeChangers`; a toolchain
changer, `toolchainChangers`; one of `explorerChangers`) or holds an open to change a file
(`opensToWrite`), by the declaration that holds it (`World.owners`); and `RM <changer>` for each
named changer (`changers`) that `w` holds (so a stale name is seen). -/
def lines (w : World) (users : Std.HashMap Name (Array Name)) : Array String := Id.run do
  let own := w.owners
  let tc := toolchainChangers w users
  let rc := runtimeChangers w users tc
  let mut out : Std.HashSet String := {}
  for (n, ci) in w.env.constants.map₁ do
    unless w.isSubject n do continue
    let m := w.moduleOf n
    if m == recoveryModule || (`LeanTests).isPrefixOf m then continue
    let uses := w.uses ci
    let some r := uses.find? (w.moduleOf · == recoveryModule) | continue
    let byOpen := (ci.value?.map opensToWrite).getD false
    let some c := (uses.find? fun u =>
          explorerChangers.contains u || rc.contains u || tc.contains u).orElse fun _ =>
        if byOpen then some (writeOpener ci.value!) else none
      | continue
    let decl := (privateToUserName (own.getD n n)).eraseMacroScopes
    out := out.insert s!"R\t{m}\t{decl}\t{privateToUserName r}\t{c}"
  for c in changers do
    if w.env.contains c then out := out.insert s!"RM\t{c}"
  return out.toArray

end LeanTests.Reach.RecoveryRule
