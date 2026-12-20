/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Pass3DCamera
import IdeilGui.MaskStore

/-!
# The meshes that the GPU holds

Pure. The 3D pass keeps a mesh on the GPU from its upload until Lean lets it go; a frame sends
only a draw (`IdeilGui.Pass3D`). This module decides which meshes are held, as the texture caches
decide which textures are (`IdeilGui.MaskStore`, whose store it uses), and writes each decision as
commands. The C side does what the commands say and checks them again; it decides nothing.

* A mesh is held under a key that its caller gives (the hash of the scene's file, say) and a mesh
  id that this module gives: ids count up from 1 and are never 0. An id is not given again while
  its mesh is held.
* `Meshes.frame`: the commands of one frame for one view. A key that is held draws at once (no
  upload): its use is noted. A key that is not held is uploaded first, from the mesh that the caller
  makes only then.
* The GPU holds at most `Pass3D.maxMeshes` meshes and `Pass3D.capBytes` bytes; a mesh of more than
  `Pass3D.meshMaxBytes` bytes is refused, and `Meshes.frame` then gives no commands. When a new mesh
  does not fit, the least recently used meshes are let go (a `Pass3D.Cmd.free` each, before the
  upload) until it fits. A view whose mesh was let go uploads it again at its next frame, from the
  scene that the view still holds.
* `Meshes.release`: a key let go (a view closed), with its `Pass3D.Cmd.free`.
* `Meshes.answer`: the C side's answers read back. A mesh whose upload was refused or found the
  pass unavailable is let go here too, so the store holds only meshes that the GPU holds.

## Main definitions

* `Meshes`, `Meshes.frame`, `Meshes.release`, `Meshes.answer`.
-/

namespace IdeilGui.Pass3DMeshes

open IdeilGui.Pass3D IdeilGui.Pass3DCamera

/-- The meshes held: the store of their keys, bytes and ids (its texture ids are the mesh ids), and
the next mesh id to try. -/
structure Meshes where
  /-- The store: at most `maxMeshes` meshes, `capBytes` bytes, `meshMaxBytes` bytes each, keys of
  at most 255 bytes. -/
  store : MaskStore.Store :=
    { maxEntries := maxMeshes, maxBytes := capBytes, maxOne := meshMaxBytes, maxKey := 255 }
  /-- The next mesh id to try. -/
  next : UInt32 := 1
deriving Inhabited

namespace Meshes

/-- Whether the mesh id `i` is held. -/
def holds (st : Meshes) (i : UInt32) : Bool := st.store.ents.any fun _ e => e.tex == i

/-- A free mesh id (not 0, not held) and the meshes with the next id after it. At most
`maxMeshes` ids are held, so at most that many are skipped. -/
def freshId (st : Meshes) : UInt32 × Meshes := Id.run do
  let mut i := st.next
  for _ in [0:maxMeshes + 2] do
    if i == 0 || st.holds i then i := i + 1
  return (i, { st with next := i + 1 })

/-- The free commands of the meshes that the store let go, and the store without them. -/
def flushFreed (st : Meshes) : Array Cmd × Meshes :=
  let (freed, store) := st.store.takeFreed
  (freed.map fun (i, _) => .free i, { st with store })

/-- The mesh id of `key`, if it is held. -/
def idOf (st : Meshes) (key : String) : Option UInt32 := st.store.ents[key]?.map (·.tex)

/-- The commands of one frame of a view whose mesh is held under `key` and drawn into the target
`target` (`w × h` pixels) with `cam` over the box `box` and the style `style`, and the meshes after
them. A held key gives one draw, with its use noted. Another key gives the frees of the meshes let
go to make room, the upload of `make ()` (made only then), and the draw. A mesh over
`meshMaxBytes` bytes, or a key over 255 bytes, gives no commands. The mesh must be recentred on
`box.centre` (`Pass3D.Mesh.ofFloats`). -/
def frame (st : Meshes) (key : String) (make : Unit → Mesh) (cam : Camera) (box : Bounds)
    (target : UInt32) (w h : Nat) (style : Style) : Array Cmd × Meshes :=
  let (clip, normal) := cam.matrices box w h
  let drawWith (i : UInt32) : Cmd := .draw { mesh := i, target, clip, normal, style }
  match st.idOf key with
  | some i => (#[drawWith i], { st with store := st.store.touch key })
  | none =>
    let m := make ()
    if m.byteSize > meshMaxBytes then (#[], st) else
    let (i, st) := st.freshId
    let st := { st with store := st.store.put key m.byteSize (tex := i) }
    if !st.store.ents.contains key then (#[], st) else
    let (frees, st) := st.flushFreed
    (frees ++ #[.upload i m, drawWith i], st)

/-- The meshes with `key` let go, and its free command (none when `key` is not held). -/
def release (st : Meshes) (key : String) : Array Cmd × Meshes :=
  { st with store := st.store.drop key }.flushFreed

/-- The meshes after the C side answered `answers` to `cmds` (`Pass3D.answers`): the key of each
upload that was not done is let go without a command (the GPU does not hold it). -/
def answer (st : Meshes) (cmds : Array Cmd) (answers : Array Answer) : Meshes := Id.run do
  let mut st := st
  for (c, a) in cmds.zip answers do
    if let .upload i _ := c then
      if a != .done then
        if let some (k, _) := st.store.ents.toList.find? (·.2.tex == i) then
          st := { st with store := { st.store.drop k with freed := st.store.freed } }
  return st

end Meshes

end IdeilGui.Pass3DMeshes
