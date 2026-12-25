/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadOps

/-!
# Picks of edges and faces, as terms and in words

A document says which edges and faces an operation changes by a list of picks, such as
`[.edge "base.top" "base.right", .around "lid.top" 4]`. The writer of picks is the CAD worker
(`Ideil.Core.Cad.PartPicks`). This module reads them back, tells them in words for a person, and
says which feature made a face.

## Main definitions

* `Ideil.Core.Cad.PickTerm`, `Ideil.Core.Cad.PickTerm.read?`: a pick, from its text.
* `Ideil.Core.Cad.pickTermsOf?`: the picks of a list.
* `Ideil.Core.Cad.faceWords`, `Ideil.Core.Cad.PickTerm.words`: a face and a pick in words.
* `Ideil.Core.Cad.featureOfName`: the feature that a name of a face begins with.

## References

* `docs/design/form.md`: the form that shows them.
-/

namespace Ideil.Core.Cad

/-- A pick of a document. -/
inductive PickTerm where
  /-- The edges between the faces `a` and `b`: `count` of them, or only the `nth` when that is above
  0, or only those that end at the faces `ends`. -/
  | edge (a b : String) (nth : Nat := 0) (count : Nat := 1) (ends : Array String := #[])
  /-- All `count` edges of the face `a`. -/
  | around (a : String) (count : Nat)
  /-- The face `a`, which is one face with the faces `also`; `count` faces of that name. -/
  | face (a : String) (also : Array String := #[]) (count : Nat := 1)
  deriving Repr, BEq, Inhabited

namespace PickTerm

/-- The text between the quotes of `t`, when `t` is one plain text in quotes. -/
private def quoted? (t : String) : Option String := do
  let #[a] ← Op.textsOf? s!"[{t}]" | none
  return a

/-- The arguments `(param := value)` in `ts`, `none` when one of `ts` is something else. -/
private def options? (ts : List String) : Option (List (String × String)) :=
  ts.mapM fun t => do
    guard (t.startsWith "(" && t.endsWith ")")
    match (bare t).splitOn ":=" with
    | [p, v] => some (p.trimAscii.toString, v.trimAscii.toString)
    | _ => none

/-- The pick that the text `t` is, `none` when it is written in another way. -/
def read? (t : String) : Option PickTerm := do
  let pieces ← piecesOf (bare t)
  let number (os : List (String × String)) (id : String) (dflt : Nat) : Option Nat :=
    match os.lookup id with
    | some v => v.toNat?
    | none => some dflt
  let names (os : List (String × String)) (id : String) : Option (Array String) :=
    match os.lookup id with
    | some v => Op.textsOf? v
    | none => some #[]
  match pieces with
  | ".edge" :: a :: b :: rest => do
    let os ← options? rest
    guard (os.all fun (p, _) => ["nth", "count", "ends"].contains p)
    return .edge (← quoted? a) (← quoted? b) (← number os "nth" 0) (← number os "count" 1)
      (← names os "ends")
  | [".around", a, n] => return .around (← quoted? a) (← n.toNat?)
  | ".face" :: a :: rest => do
    let os ← options? rest
    guard (os.all fun (p, _) => ["also", "count"].contains p)
    return .face (← quoted? a) (← names os "also") (← number os "count" 1)
  | _ => none

end PickTerm

/-- The members of the list `t` of picks, each with its text; `none` when `t` is no list or has a
member that is written in another way. -/
def pickTermsOf? (t : String) : Option (Array (String × PickTerm)) := do
  let t := bare t
  guard (t.startsWith "[" && t.endsWith "]")
  (membersOf ((t.drop 1).dropEnd 1).toString).mapM fun m => return (m, ← PickTerm.read? m)

/-! ### In words -/

/-- The name `n` of a face as the feature that made it and the face there: `base` and `top` for
`base.top`. A name without a full stop has no feature. -/
def nameParts (n : String) : String × String :=
  match (n.splitOn ".").reverse with
  | last :: rest => if rest.isEmpty then ("", n) else (".".intercalate rest.reverse, last)
  | [] => ("", n)

/-- The feature that the name `n` of a face begins with, empty when it has none. -/
def featureOfName (n : String) : String := (nameParts n).1

/-- The face called `n` in words: `top of base`. A face that a round or a chamfer made is called by
the two faces beside it, and the inner side of a shell by the face in front of it. -/
def faceWords (n : String) : String :=
  let plain (f side : String) : String := if f.isEmpty then side else s!"{side} of {f}"
  -- a name inside another one has a colon in the place of its full stop
  let inner (t : String) : String × String :=
    match (t.splitOn ":").reverse with
    | last :: rest => if rest.isEmpty then ("", t) else (".".intercalate rest.reverse, last)
    | [] => ("", t)
  let (f, side) := nameParts n
  match (side.splitOn "&").map inner with
  | [("", _)] => plain f side
  | [(g, s)] => s!"{f} behind {plain g s}"
  | l =>
    -- the sides of one feature together: `front and right of base and front of wall`
    let made := l.foldl (init := (#[] : Array (String × Array String))) fun out (g, s) =>
      match out.findIdx? (·.1 == g) with
      | some i => out.modify i fun (g, ss) => (g, ss.push s)
      | none => out.push (g, #[s])
    let one : String × Array String → String := fun (g, ss) =>
      plain g (" and ".intercalate ss.toList)
    s!"{f} at {" and ".intercalate (made.map one).toList}"

/-- The faces called `a` and `b` in words: `top and right of base`. -/
def pairWords (a b : String) : String :=
  let ((f, s), (g, t)) := (nameParts a, nameParts b)
  if f == g && !f.isEmpty && !(s ++ t).any (fun c => c == ':' || c == '&') then
    s!"{s} and {t} of {f}"
  else s!"{faceWords a} and {faceWords b}"

/-- The sentence `t` of leancad with each name of a face in it told in words (`faceWords`):
`the face base.right` becomes `the face right of base`. -/
def plainNames (t : String) : String :=
  let word (w : String) : String :=
    let core := (w.dropEndWhile fun c => c == ',' || c == ';' || c == '.' || c == ':').toString
    let isName : Bool := match core.splitOn "." with
      | a :: b :: rest => (a :: b :: rest).all (fun s => !s.isEmpty) &&
          (a.toList.headD '0').isAlpha && ((rest.getLast?.getD b).toList.headD '0').isAlpha &&
          core.all fun c => c.isAlphanum || c == '_' || c == '.' || c == ':' || c == '&' ||
            c == '\'' || c == '-'
      | _ => false
    if isName then faceWords core ++ (w.drop core.length).toString else w
  " ".intercalate ((t.splitOn " ").map word)

/-- The pick in words, as a line of a form. -/
def PickTerm.words : PickTerm → String
  | .edge a b nth count ends =>
    let w := pairWords a b
    if nth > 0 then s!"{w}, {nth} of {count}"
    else if !ends.isEmpty then
      s!"{w}, at {" and ".intercalate (ends.map faceWords).toList}"
    else if count > 1 then s!"{w}, all {count}" else w
  | .around a n => s!"all {n} edges of {faceWords a}"
  | .face a also count =>
    let w := " and ".intercalate ((#[a] ++ also).map faceWords).toList
    if count > 1 then s!"{w}, all {count}" else w

end Ideil.Core.Cad
