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
  upload): its use is noted. A key that is neither held nor failed is uploaded first, from the mesh
  that the caller makes only then (`Meshes.needsMesh` says whether a frame would make it). A
  frame also carries the frees of the meshes let go since the last frame.
* The GPU holds at most `Pass3D.maxMeshes` meshes and `Pass3D.capBytes` bytes. When a new mesh
  does not fit, the least recently used meshes are let go (a `Pass3D.Cmd.free` each, before the
  upload) until it fits. A view whose mesh was let go uploads it again at its next frame, from the
  scene that the view still holds. Views that together need more than the caps (more than
  `Pass3D.maxMeshes` of them drawn in turn, or their meshes over `Pass3D.capBytes`) let go each
  other's meshes and upload them again at every frame: the caller keeps the views that it draws
  within the caps.
* A key fails when its mesh cannot be held: a mesh over `Pass3D.meshMaxBytes` bytes or a key over
  255 bytes (found by `Meshes.frame`, which then sends nothing), an upload that the C side refused
  or found the pass unavailable for, or a draw that the C side refused just after the upload of its
  mesh (`Meshes.answer`). A failed key sends nothing and makes no mesh at later frames, so that no
  frame's work grows with the mesh; `Meshes.failure?` tells the caller, which then shows its
  picture from the CPU. The failure lasts until the caller lets the key go (`Meshes.release`) or
  draws under a new key. At most `failedMax` failures are kept, the oldest forgotten first.
* `Meshes.release`: a key let go (a view closed, or a failure to try again), with its
  `Pass3D.Cmd.free`.
* `Meshes.answer`: the C side's answers read back. A mesh whose upload was not done is let go here
  too, so the store holds only meshes that the GPU holds. A draw refused for a mesh uploaded at an
  earlier frame means that the C side no longer holds it (its meshes are freed when the window
  closes): the mesh is let go, and the next frame uploads it once more.

## Main definitions

* `Meshes`, `Meshes.frame`, `Meshes.release`, `Meshes.answer`, `Meshes.failure?`.
-/

namespace IdeilGui.Pass3DMeshes

open IdeilGui.Pass3D IdeilGui.Pass3DCamera

/-- The most failed keys that `Meshes` keeps: one for each mesh that the GPU can hold and as many
again, for the views that could not hold theirs. -/
def failedMax : Nat := 2 * maxMeshes

/-- The meshes held: the store of their keys, bytes and ids (its texture ids are the mesh ids), the
next mesh id to try, and the keys that failed. -/
structure Meshes where
  /-- The store: at most `maxMeshes` meshes, `capBytes` bytes, `meshMaxBytes` bytes each, keys of
  at most 255 bytes. -/
  store : MaskStore.Store :=
    { maxEntries := maxMeshes, maxBytes := capBytes, maxOne := meshMaxBytes, maxKey := 255 }
  /-- The next mesh id to try. -/
  next : UInt32 := 1
  /-- The keys whose mesh the GPU does not hold and will not be sent, each with the answer that
  failed it, the most recent last; at most `failedMax`. -/
  failed : Array (String × Answer) := #[]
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

/-- The key held under the mesh id `i`, if any. -/
def keyOf (st : Meshes) (i : UInt32) : Option String :=
  (st.store.ents.toList.find? (·.2.tex == i)).map (·.1)

/-- Why the mesh of `key` is not drawn, when its key failed: `Answer.refused` (a mesh over
`meshMaxBytes`, a key over 255 bytes, an index past its count, no room on the C side, or a draw
refused just after the upload) or `Answer.unavailable` (no 3D pass). The caller then shows its
picture from the CPU. -/
def failure? (st : Meshes) (key : String) : Option Answer :=
  (st.failed.find? (·.1 == key)).map (·.2)

/-- Whether the next `frame` of `key` would make its mesh: the key is neither held nor failed. -/
def needsMesh (st : Meshes) (key : String) : Bool :=
  (st.idOf key).isNone && (st.failure? key).isNone

/-- The meshes with `key` failed by the answer `a`, the oldest failure forgotten past
`failedMax`. -/
def fail (st : Meshes) (key : String) (a : Answer) : Meshes :=
  let fs := (st.failed.filter (·.1 != key)).push (key, a)
  { st with failed := fs.extract (fs.size - failedMax) fs.size }

/-- The meshes with `key` no longer held, its free command queued (`free`) or not (the GPU does
not hold it). -/
def forget (st : Meshes) (key : String) (free : Bool) : Meshes :=
  let store := st.store.drop key
  { st with store := if free then store else { store with freed := st.store.freed } }

/-- The commands of one frame of a view whose mesh is held under `key` and drawn into the target
`target` (`w × h` pixels) with `cam` over the box `box` and the style `style`, and the meshes after
them. The frees of the meshes let go since the last frame come first. A held key gives one draw,
with its use noted. A failed key gives nothing more and does not make its mesh. Another key gives
the frees of the meshes let go to make room, the upload of `make ()` (made only then), and the
draw; a key over 255 bytes (before `make`) or a mesh over `meshMaxBytes` bytes (after it) gives
nothing more and fails the key (`failure?`). The mesh must be recentered on `box.center`
(`Pass3D.Mesh.ofFloats`). The draw marks the runs `faces` and `edges` (`Pass3D.Span`); a change of
them alone is a change of the draw. -/
def frame (st : Meshes) (key : String) (make : Unit → Mesh) (cam : Camera) (box : Bounds)
    (target : UInt32) (w h : Nat) (style : Style)
    (faces edges : Array Span := #[]) : Array Cmd × Meshes :=
  let (frees, st) := st.flushFreed
  let (clip, normal) := cam.matrices box w h
  let drawWith (i : UInt32) : Cmd := .draw { mesh := i, target, clip, normal, style, faces, edges }
  if let some i := st.idOf key then
    (frees.push (drawWith i), { st with store := st.store.touch key })
  else if !st.needsMesh key then (frees, st)
  else if key.utf8ByteSize > st.store.maxKey then (frees, st.fail key .refused)
  else
    let m := make ()
    if m.byteSize > st.store.maxOne then (frees, st.fail key .refused) else
    let (i, st) := st.freshId
    let st := { st with store := st.store.put key m.byteSize (tex := i) }
    if !st.store.ents.contains key then (frees, st.fail key .refused) else
    let (evicted, st) := st.flushFreed
    (frees ++ evicted ++ #[.upload i m, drawWith i], st)

/-- The meshes with `key` let go and its failure forgotten, and its free command (none when `key`
is not held). -/
def release (st : Meshes) (key : String) : Array Cmd × Meshes :=
  { st with store := st.store.drop key, failed := st.failed.filter (·.1 != key) }.flushFreed

/-- The meshes after the C side answered `answers` to `cmds` (`Pass3D.answers`). The key of an
upload that was not done is let go without a command (the GPU does not hold it) and fails. The key
of a draw that was not done is let go with its free: it fails when its mesh was uploaded among
`cmds` (the draw itself is refused), and is uploaded again at its next frame otherwise (the C side
no longer holds the mesh). -/
def answer (st : Meshes) (cmds : Array Cmd) (answers : Array Answer) : Meshes := Id.run do
  let fresh := cmds.filterMap fun | .upload i _ => some i | _ => none
  let mut st := st
  for (c, a) in cmds.zip answers do
    if a != .done then
      match c with
      | .upload i _ =>
        if let some k := st.keyOf i then st := (st.forget k false).fail k a
      | .draw d =>
        if let some k := st.keyOf d.mesh then
          st := if fresh.contains d.mesh then (st.forget k true).fail k a else st.forget k true
      | .free _ => pure ()
  return st

end Meshes

end IdeilGui.Pass3DMeshes
