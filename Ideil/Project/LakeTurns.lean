/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.Permit

/-!
# The turns of the questions to Lake

A question to Lake about a document (`Setup.lean`) takes tens of seconds and much of a core for a
file that imports Mathlib on a busy machine. Questions beside each other make the machine slower,
and so each other. Thus each question of this process waits for its turn (`withTurn`):

* a document has one question at a time. The next one starts when the one before it ended;
* `limit` questions run at a time. The document in front (`setFront`) has the next turn, and then
  the newest question.

A question that nobody waits for any more ends, also when it waits for its turn
(`Ideil.Rt.Permit.withEnd`). The asker says so (`ProjectInfo.endCheck`), or the editor when it
closes the document (`endFor`). An engine's worker that asks Lake before an import is another
process. Its question is not counted here. It has one for each import, and the import waits for it.

One question can run two Lakes beside each other: a file with a `module` header has a second one,
and the first lookup of a project reads its search path beside the question.
-/

namespace Ideil.Project.LakeTurns

/-- A question that runs or waits for its turn. -/
structure Question where
  /-- Its number. A newer question has a greater one. -/
  id : Nat
  /-- The path of the document as the asker gave it, or the folder of the project for a question
  about the project. -/
  document : String
  /-- It has its turn. -/
  running : Bool := false
  /-- Nobody waits for its answer any more. -/
  ended : Bool := false
  deriving Inhabited

/-- The questions of this process. -/
structure Turns where
  /-- Those that run or wait, the oldest first. -/
  questions : Array Question := #[]
  /-- The number of the next question. -/
  next : Nat := 0
  /-- The document in front, as in `Question.document`. -/
  front : String := ""
  deriving Inhabited

/-- The questions that can run at a time. -/
def limit : Nat := 2

/-- The question that has the next turn. The result is `none` while `limit` questions run, and when
each question that waits is about a document that has one that runs. -/
def Turns.turn? (t : Turns) : Option Question :=
  let running := t.questions.filter (·.running)
  if running.size ≥ limit then none else
  let free := t.questions.filter fun q =>
    !q.running && !q.ended && !running.any (·.document == q.document)
  free.find? (·.document == t.front) <|> free.back?

private initialize turns : IO.Ref Turns ← IO.mkRef {}

/-- The document at `path` is the one in front. -/
def setFront (path : System.FilePath) : BaseIO Unit :=
  turns.modify ({ · with front := path.toString })

/-- Ends each question about the document at `path`. -/
def endFor (path : System.FilePath) : BaseIO Unit :=
  turns.modify fun t => { t with questions := t.questions.map fun q =>
    { q with ended := q.ended || q.document == path.toString } }

/-- Why a question ends that nobody waits for. -/
def endedWhy : String := "nobody waits for this answer any more"

/-- Runs `use` when a question about `document` has its turn, with a permit that also ends when the
question does. `fail` gets the reason when the permit ends before that. -/
def withTurn {α : Type} {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (document : System.FilePath) (fail : String → IO α) (use : Ideil.Rt.Permit e → IO α) :
    IO α := do
  let id ← turns.modifyGet fun t =>
    let q : Question := { id := t.next, document := document.toString }
    (q.id, { t with next := t.next + 1, questions := t.questions.push q })
  let p := p.withEnd do
    return if (← turns.get).questions.any (fun q => q.id == id && q.ended) then some endedWhy
      else none
  try
    repeat
      if let some why ← p.stillHeld then return ← fail why
      let mine ← turns.modifyGet fun t =>
        if t.turn?.any (·.id == id) then
          (true, { t with questions := t.questions.map fun q =>
            if q.id == id then { q with running := true } else q })
        else (false, t)
      if mine then break
      IO.sleep 20
    use p
  finally turns.modify fun t => { t with questions := t.questions.filter (·.id != id) }

end Ideil.Project.LakeTurns
