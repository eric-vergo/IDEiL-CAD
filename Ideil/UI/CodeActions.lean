/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Reduce
import Ideil.UI.RunPanel

/-!
# Code actions in the UI

The reducer side of the code actions of the engine:

* `State.codeActionsKick` (one hook line in `State.update`). On each tick, when the (line,
  generation) of the cursor stayed the same for `debounceMs`, an automatic
  `NavKind.codeActions line` request goes into `State.navReq?`. This occurs only when the slot is
  free: the latest request has an answer, is itself a code-action request, or is older than
  `slotTimeoutMs`. It never occurs while a completion is pending.
* `State.codeActionsAnswer` (from `RunNav.handleAnswer`). The answer is stored as
  `EditorDoc.codeActions (line, generation, actions)` for the line and generation of the request.
  `currentCodeActions` shows it only while both are still those of the cursor.
* The lightbulb (`View`) and the status part `N fixes (Alt-Enter)` (`fixesStatus`).
* The "Quick Fix…" command (Alt-Enter, or Ctrl-. or Cmd-. in the GUI) and its quick pick. Preferred
  actions come first, and unavailable actions show their reason.
* `applyCodeAction` (one undo group, with the cursor at the end of the first edit in the document).
* "CAD: Change the Loft's Kind…" (`loftKindCmd`): the same pick with only the kinds of the loft at
  the cursor, which the CAD library offers as code actions (`CadView.Cad.LoftKind`).
* `Try exact? here` (`CodeActions.tryExactTitle`): an action without edits that asks again at the
  `sorry` (`UICodeAction.runAt?`), where the engine runs `exact?`. Its answer comes first and
  opens the pick.

## References

* `docs/design/lean-features.md`: code actions.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace CodeActions

/-- The cursor must stay on a (line, generation) for this time before IDEiL asks about it. -/
def debounceMs : Nat := 300
/-- A navigation request with no answer stops holding the slot after this time. -/
def slotTimeoutMs : Nat := 5000
/-- Shown while a Quick Fix request waits for its answer. -/
def lookingMessage : String := "Looking for code actions…"
/-- Shown when the engine is off (`engine: off`). -/
def engineOffMessage : String := "No code actions (engine off)"
/-- Shown when the tab has no engine (`engine: -`). -/
def noEngineTabMessage : String := "No code actions (no engine for this tab)"
/-- Shown when the answer has no actions for the line. -/
def noneMessage : String := "No code actions here"
/-- The start of the titles of the kinds of a loft (`CadView.Cad.LoftKind.titlePrefix`). -/
def loftPrefix : String := "Loft "
/-- The title of the pick of the kinds of a loft. -/
def loftPickTitle : String := "The Loft's Kind (Enter applies, Esc closes)"
/-- Shown when the cursor's line has no call of `Loft.through`. -/
def noLoftMessage : String :=
  "No loft here: put the cursor on a line of a call of Loft.through, in a file without errors in it"
/-- The title of the Quick Fix pick. -/
def pickTitle : String := "Quick Fix (Enter applies, Esc closes)"
/-- The `Try exact? here` action of the engine (`Ideil.Engine.Embedded.tryExactTitle`). -/
def tryExactTitle : String := "Try exact? here"
/-- Shown while `Try exact? here` runs. -/
def exactRunningMessage : String := "Running exact?… (the pick opens with its suggestion)"

/-- Where the text of `es` (applied together) ends for the edit that comes first in the document.
This is its start plus the extent of its new text. -/
def endOfFirstEdit? (es : Array UITextEdit) : Option Pos :=
  let first? := es.foldl (fun acc e => match acc with
    | some a => if e.start < a.start then some e else some a
    | none => some e) none
  first?.map fun e =>
    let parts := e.newText.splitOn "\n"
    if parts.length ≤ 1 then ⟨e.start.line, e.start.col + e.newText.length⟩
    else ⟨e.start.line + parts.length - 1, (parts.getLastD "").length⟩

/-- Preferred actions first, else in the order of the engine, with their indices in `cas`. -/
def ordered (cas : Array UICodeAction) : Array (Nat × UICodeAction) :=
  let ix := cas.zipIdx.map fun (c, i) => (i, c)
  ix.filter (·.2.isPreferred) ++ ix.filter (!·.2.isPreferred)

/-- The quick-pick rows. Each row shows the title. The detail is the reason why the action is
unavailable (dimmed), or the kind. -/
def pickItems (cas : Array UICodeAction) : Array PickItem :=
  (ordered cas).map fun (i, c) =>
    match c.unavailable? with
    | some why => { label := c.title, detail := s!"unavailable: {why}", action := .codeAction i }
    | none => { label := c.title, detail := c.kind?.getD "", action := .codeAction i }

end CodeActions

/-- The id of an answer. -/
def NavAnswer.id : NavAnswer → Nat
  | .hover i _ | .definitions i _ | .completions i _ | .renameEdits i _
  | .symbols i _ | .goalHover i _ | .codeActions i _ => i
  | .references i _ _ => i
  | .docs i _ _ => i
  | .scratch i _ => i

namespace State

/-- The code actions of the cursor line, when the stored answer is for this line and this version
of the text. Else `#[]`. -/
def currentCodeActions (s : State) : Array UICodeAction :=
  match s.cur.codeActions with
  | some (l, g, cas) => if l == s.buf.cur.line && g == s.cur.editGen then cas else #[]
  | none => #[]

/-- True if the cursor line has current code actions. -/
def hasCodeActions (s : State) : Bool := !s.currentCodeActions.isEmpty

/-- The buffer line of the lightbulb (that of the cursor) when the line has code actions. -/
def lightbulbLine? (s : State) : Option Nat :=
  if s.hasCodeActions then some s.buf.cur.line else none

/-- The status-bar part: `1 fix (Alt-Enter)`, `3 fixes (Alt-Enter)` (GUI: `Cmd-.`). It is `""`
when there are none. -/
def fixesStatus (s : State) : String :=
  let n := s.currentCodeActions.size
  if n == 0 then "" else
  let key := KeyMap.keyName s.isGui .quickFix
  s!"{n} {if n == 1 then "fix" else "fixes"} ({key})"

/-- Puts a code-action request for `line` into the navigation slot. `auto` means that the request
comes from the debounce, not from a command. `point?` asks at that position, for
`Try exact? here`. -/
def requestCodeActions (s : State) (line : Nat) (auto : Bool) (point? : Option Pos := none) :
    State :=
  let id := s.navNextId
  let pos : Pos := point?.getD ⟨line, (s.buf.getLine line).length⟩
  let s := { s with navReq? := some { id, kind := .codeActions line, pos, path := s.doc.path, auto,
                                      point := point?.isSome },
                    navNextId := id + 1 }
  let g := s.cur.editGen
  s.modifyDoc fun d =>
    let t := { d.caTrack with req? := some (id, line, g), asked? := some (line, g), due? := none,
                              point? }
    { d with caTrack := t }

/-- The quick pick of the code actions of the cursor line, or with `loftOnly` of those that change
the kind of a loft. -/
def openQuickFixPick (s : State) (loftOnly : Bool := false) : State :=
  let cas := s.currentCodeActions
  let items := CodeActions.pickItems cas
  let items := if loftOnly then items.filter (·.label.startsWith CodeActions.loftPrefix) else items
  if items.isEmpty then
    s.withMessage (if loftOnly then CodeActions.noLoftMessage else CodeActions.noneMessage) else
  let title := if loftOnly then CodeActions.loftPickTitle else CodeActions.pickTitle
  let q := ({ mode := .symbols, symbols := items, gui := s.isGui,
              titleOverride? := some title } : QuickPickState).refresh
  { s with overlay := some (.quickPick q), hover? := none, completion? := none }

/-- "Quick Fix…" opens the pick when the answer for this line and text is in. Else it asks now, and
the pick opens when the answer comes. With `loftOnly` the pick has only the kinds of a loft. -/
def quickFixCmd (s : State) (loftOnly : Bool := false) : State × Array Cmd :=
  let c := s.buf.cur
  let fresh := match s.cur.codeActions with
    | some (l, g, _) => l == c.line && g == s.cur.editGen
    | none => false
  if fresh then (s.openQuickFixPick loftOnly, #[]) else
  -- no engine will answer: say so at once rather than `Looking…` for ever
  if s.readOnly || s.cur.kind != .text || !s.cur.lang.hasEngine || s.doc.loadError.isSome then
    s.say CodeActions.noEngineTabMessage else
  if s.engineLabel.startsWith "engine:" then s.say CodeActions.engineOffMessage else
  let s := s.requestCodeActions c.line (auto := false)
  let s := s.modifyDoc fun d =>
    { d with caTrack := { d.caTrack with openOnAnswer := true, loftOnly } }
  s.say CodeActions.lookingMessage

/-- An answer of the engine (request `id`). IDEiL keeps it for the line and generation of the
request. -/
def codeActionsAnswer (s : State) (id : Nat) (cas : Array UICodeAction) : State :=
  match s.cur.caTrack.req? with
  | some (rid, l, g) =>
    if rid != id then s else
    let openIt := s.cur.caTrack.openOnAnswer
    let loftOnly := s.cur.caTrack.loftOnly
    let point? := s.cur.caTrack.point?
    -- a point answer (`exact?` ran) goes first; the line's other actions stay
    -- (not the `Try exact? here` placeholders)
    let stored := match point?, s.cur.codeActions with
      | some _, some (l', g', old) =>
        if l' == l && g' == g then
          cas ++ old.filter (fun c => c.runAt?.isNone && !cas.contains c)
        else cas
      | _, _ => cas
    let s := s.modifyDoc fun d =>
      let t := { d.caTrack with
        req? := none, openOnAnswer := false, loftOnly := false, point? := none }
      { d with codeActions := some (l, g, stored), caTrack := t }
    let here := l == s.buf.cur.line && g == s.cur.editGen
    if point?.isSome then
      -- `exact?` found nothing (or timed out, or the text changed): the reason, no pick
      match cas.find? (fun c => c.title == CodeActions.tryExactTitle && c.unavailable?.isSome) with
      | some c => s.withMessage (c.unavailable?.getD "")
      | none =>
        if here && !stored.isEmpty && s.overlay.isNone then
          { s.openQuickFixPick with message := "" }
        else s.clearMessage
    else
    if !openIt then s else
    if here && !cas.isEmpty && s.overlay.isNone then
      s.openQuickFixPick loftOnly
    else if s.message.isEmpty || s.message == CodeActions.lookingMessage then
      s.withMessage (if loftOnly then CodeActions.noLoftMessage else CodeActions.noneMessage)
    else s
  | none => s

/-- Applies code action `i` of the cursor line as one undo group. The cursor goes to the end of the
first edit in the document. -/
def applyCodeAction (s : State) (i : Nat) : State × Array Cmd :=
  match s.currentCodeActions[i]? with
  | none => s.say "The code action is no longer current"
  | some ca =>
    match ca.unavailable? with
    | some why => s.say s!"Cannot apply \"{ca.title}\": {why}"
    | none =>
      -- `Try exact? here` asks at the `sorry`, where the engine runs `exact?`
      if let some p := ca.runAt? then
        let s := s.requestCodeActions p.line (auto := false) (point? := some p)
        let s := s.modifyDoc fun d => { d with caTrack := { d.caTrack with openOnAnswer := true } }
        s.say CodeActions.exactRunningMessage else
      if ca.edits.isEmpty then s.say CodeActions.noneMessage else
      let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
      let stop := CodeActions.endOfFirstEdit? ca.edits
      match s.tryRanges ca.edits stop with
      | .error why => s.say s!"Not applied: {ca.title}: {why}"
      | .ok (s, cs) =>
      let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup, codeActions := none }
      (s.withMessage s!"Applied: {ca.title}", cs)

/-- The hook in `State.update` (after the reducer). It records when IDEiL first saw the latest
navigation request. On ticks, it asks for the code actions of the cursor line when the cursor
stayed for `debounceMs` and the slot is free. -/
def codeActionsKick (s : State) (e : Event) (_cmds : Array Cmd) : State :=
  let rid := (s.navReq?.map (·.id)).getD 0
  let s := if rid != s.navSeenAt.1 then { s with navSeenAt := (rid, s.nowMs) } else s
  match e with
  | .tick _ => Id.run do
    if s.readOnly || s.mode != .normal then return s
    let key := (s.buf.cur.line, s.cur.editGen)
    let t := s.cur.caTrack
    if t.asked? == some key then return s
    match t.due? with
    | some (l, g, due) =>
      if (l, g) != key then
        return s.modifyDoc fun d =>
          { d with caTrack :=
              { d.caTrack with due? := some (key.1, key.2, s.nowMs + CodeActions.debounceMs) } }
      if s.nowMs < due then return s
      let free := s.completionPending?.isNone && s.navReq?.all fun r =>
        r.id ≤ s.navAnswered || (r.kind matches .codeActions _) ||
          s.nowMs ≥ s.navSeenAt.2 + CodeActions.slotTimeoutMs
      if !free then return s
      return s.requestCodeActions key.1 (auto := true)
    | none =>
      return s.modifyDoc fun d =>
        { d with caTrack :=
            { d.caTrack with due? := some (key.1, key.2, s.nowMs + CodeActions.debounceMs) } }
  | _ => s

end State

namespace CodeActions

/-- "CAD: Change the Loft's Kind…": the choices at the call of `Loft.through` on the cursor's line.
In a CAD view it goes first to the line of the solid that the view shows. -/
def loftKindCmd (s : State) : State × Array Cmd :=
  match s.cur.kind.cadSrc? with
  | none => s.quickFixCmd (loftOnly := true)
  | some src =>
    let pane := s.cur.cad
    let line? := (pane.solids.find? fun d => some d.decl == pane.pick).bind (·.line?)
    let isSrc (d : EditorDoc) := d.kind == .text && d.doc.path == src
    let (s, c₀) := s.toGroupWith isSrc
    match s.docs.findIdx? isSrc with
    | none => s.say "The file of this CAD view is closed"
    | some i =>
      let (s, c₁) := s.switchTab i
      let (s, c₂) := match line? with
        | some l => s.jumpTo ⟨l, 0⟩
        | none => (s, #[])
      let (s, c₃) := s.quickFixCmd (loftOnly := true)
      (s, c₀ ++ c₁ ++ c₂ ++ c₃)

/-- The Quick Fix command and the one for the kinds of a loft. It gives `none` for each other
command. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .quickFix =>
    -- with the find bar's replace row open, Alt-Enter is the find bar's Replace All
    if s.find?.any (·.showReplace) then some s.replaceAllMatches else some s.quickFixCmd
  | .cadLoftKind => some (loftKindCmd s)
  | _ => none

end CodeActions

end Ideil.UI
