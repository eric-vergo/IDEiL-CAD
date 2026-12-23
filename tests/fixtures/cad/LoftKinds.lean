/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The kinds of a loft in the menu

Each choice of the menu at a call of `Loft.through` is applied to the text, and the new text is
elaborated: the choice is then in force, and the other arguments are as they were. Applying the
default gives the text without the argument.
-/

open LeanKernel CadView.Cad.LoftKind Lean Elab

/-- Elaborate `src` after the imports of this file; `f` at the smallest call that has a place in
common with the line of `mark`. -/
def at_ {α : Type} (src mark : String) (f : Call → MetaM α) : Command.CommandElabM α := do
  let env ← getEnv
  let ctx := Parser.mkInputContext src "<loft>"
  let st := { Command.mkState env {} {} with infoState.enabled := true }
  let s ← IO.processCommands ctx {} st
  if s.commandState.messages.hasErrors then
    throwError "{src}: {← s.commandState.messages.toList.mapM (·.data.toString)}"
  let start := ((src.splitOn mark).headD "").utf8ByteSize
  let range : Lean.Syntax.Range := ⟨⟨start⟩, ⟨start + mark.utf8ByteSize⟩⟩
  let some c := s.commandState.infoState.trees.toArray.findSome? (call? src range)
    | throwError "no call at {mark} in {src}"
  c.info.runMetaM c.ctx (f c)

/-- The text after the choice `title` at `mark`, or the reason why there is none. -/
def choose (src mark title : String) : Command.CommandElabM (Except String String) :=
  at_ src mark fun c => do
    let some (_, new) := (← offers c).find? (·.1 == title) | throwError "no {title}"
    return new.map fun t => String.Pos.Raw.extract src 0 c.range.start ++ t ++
      String.Pos.Raw.extract src c.range.stop src.rawEndPos

def head : String :=
  "open LeanKernel in\ndef x := Loft.through -- the outlines\n    [.square 40 0, .square 20 40]"

run_cmd do
  let mut done := 0
  for rest in #["", " .straight", " (matching := .inOrder)", " .smooth .byDirection .free",
      " (below := .square) (above := .leaning 15 (hold := 5))", " (skin := .straight)",
      "\n    (above := .leaning 7)  /- why -/ (matching := .starting [0, 1])"] do
    let src := head ++ rest ++ "\n"
    let titles ← at_ src "Loft.through" fun c => return (← offers c).map (·.1)
    unless titles.size ≥ 17 do throwError "{titles}"
    for t in titles do
      match ← choose src "Loft.through" t with
      | .error why => unless why.length > 5 do throwError "no reason"
      | .ok new =>
        done := done + 1
        unless new.startsWith head do throwError "the outlines changed: {new}"
        -- what is chosen is now in force, and each other choice in force still is
        let inForce (src : String) : Command.CommandElabM (Array String) :=
          at_ src "Loft.through" fun c => return (← offers c).filterMap fun (t, r) =>
            match r with
              | .error "it is the choice now" => some t
              | _ => none
        let (old, now) := (← inForce src, ← inForce new)
        let bare := t.endsWith ", and both ends free"
        let same (a b : String) := (a.splitOn ":").head? == (b.splitOn ":").head?
        let numbered := t.endsWith "number" || t.endsWith "by hand"
        unless numbered || bare || now.contains t do throwError "{t} is not in force in {new}"
        unless bare do for o in old do
          unless same o t || now.contains o do throwError "{o} is lost in {new}"
  unless done > 70 do throwError "only {done} choices"

/-- The text after the choice `title`, with what was given after the outlines. -/
def shown (rest title : String) : Command.CommandElabM Unit := do
  match ← choose (head ++ rest) "Loft.through" title with
  | .ok s => IO.println s!"{title}:{(s.drop head.length).toString}"
  | .error why => IO.println s!"{title}: ({why})"

run_cmd shown "" "Loft skin: straight"
run_cmd shown " (skin := .straight)" "Loft skin: smooth"
run_cmd shown " .straight (matching := .inOrder)" "Loft skin: smooth"
run_cmd shown " (below := .square)" "Loft skin: straight"
run_cmd shown " (below := .square) (matching := .inOrder)" "Loft skin: straight, and both ends free"
run_cmd shown " (skin := .straight)" "Loft lower end: leaning by 15 degrees"
run_cmd shown "" "Loft matching: from the corners you number"
run_cmd shown "" "Loft matching: by hand"
run_cmd shown "" "Loft matching: least twist"
#eval IO.println "CAD loft kinds passed"
