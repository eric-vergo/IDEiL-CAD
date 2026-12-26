/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.FeatureJson
import LeanTests.Support

/-!
# The features of a part between the CAD worker and the interface

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.FeatureJson.run`). The
package `cadview` writes and reads the JSON that Lean derives, and `Ideil.Engine.FeatureJson` writes
its own instances. The checks send each word and each constructor both ways between the two.
The derived instances are declared in the middle of this file, and hold from there on.
-/

namespace LeanTests.FeatureJson

open Lean Ideil.Core.Cad Ideil.Engine.Protocol
open LeanTests.Support (Check)

private def sp (n : Nat) : Span := ⟨⟨n, n + 1⟩, ⟨n + 2, n + 3⟩⟩

/-- Arguments of every kind, with every field written and with none. -/
def args : List Arg :=
  { name := "bare" } ::
    [.number, .point, .check, .choice, .text, .solid, .sketch, .edges, .faces, .rule, .list,
      .other].map fun kind =>
    { name := "é \"q\"", kind, span? := some (sp 3), text := "a\nb", named := true, plain := false,
      feature? := some 5, calls := #[6, 7] }

/-- Features of every kind and grade. -/
def feats : List Feature :=
  let call : Call := { operation := "block", callee := "K.block", span := sp 9,
                       args := args.toArray, parent? := some 2 }
  { decl := `a, name := "a", span := sp 0 } ::
    [.solid, .bodies, .loft, .sketch, .function, .group].flatMap fun kind =>
      [.full, .partly, .code].map fun grade =>
        { decl := `A.b, name := "b", kind, doc := "d", span := sp 1, nameSpan? := some (sp 2),
          bodySpan? := some (sp 4), calls := #[call, { operation := "same", span := sp 6 }],
          uses := #[0, 8], grade, suppressed := true, broken := kind == .loft,
          theorems := #[⟨"A.t", "t", some 11⟩, ⟨"A.u", "u", none⟩] }

/-- A whole answer about a file, with every kind of command, and an empty one. -/
def parts : List Features :=
  let cmds := [.header, .feature, .shown, .statement, .definition, .setting, .note, .code].map
    fun kind => (⟨sp 5, kind, "n", #[1, 2]⟩ : Ideil.Core.Cad.Command)
  [{}, { version := 7, commands := cmds.toArray, features := feats.toArray }]

/-- Every state of a feature. -/
def states : List Built :=
  [.notChecked, .built .exact #[] (.sameAs #[`a]), .built .exact #[] .nothing,
    .built .exact #["a", "b"] (.overlap #[("a", "b")]),
    .built .exact #["a", "b"] (.overlap #[("a", "b")] true),
    .built .exact #[], .built .rounded #["a", "b"], .built .approximate #[],
    .refused "why" "op" (some `A.b), .refused "why" "" none, .broken, .notEvaluated "why",
    .outOfDate, .sketched .fixed 0 "", .sketched .free 3 "", .sketched .conflict 0 "why"]

/-- Every change of a feature. -/
def edits : List FeatureEdit :=
  let make : Make := { op := "o", stem := "s", decl := "d", sign := "∪", input := "i",
                       other := "p", method := true,
                       args := #[⟨"a", "1", true, false⟩, ⟨"b", "2", false, true⟩]
                       on := "k", several := "e", bodies := #["b.inside"], also := #["f"] }
  [.insert make "n" "f" .one, .insert make "n" "f" .all, .insert make "n" "f" .none,
    .change "f" make, .rename "f" "n", .delete "f" true, .delete "f" false, .suppress "f" true,
    .move "f" "g" true]

/-- The JSON of all values above, by the instances in scope. -/
macro "wire%" : term => `((toJson parts, toJson states, toJson edits))

/-- True if a triple of texts reads back as the values above, by the instances in scope. -/
macro "reads%" t:term : term => `(
  let back {α : Type} [FromJson α] [BEq α] (j : Json) (a : α) : Bool :=
    match Json.parse j.compress >>= fromJson? (α := α) with
    | .ok b => a == b
    | .error _ => false
  back ($t).1 parts && back ($t).2.1 states && back ($t).2.2 edits)

/-- What the interface writes. -/
def ours : Json × Json × Json := wire%

/-- True if the interface reads `t`. -/
def weRead (t : Json × Json × Json) : Bool := reads% t

/-- True if a state with a word that does not exist is an error. -/
def strict : Bool :=
  [Json.str "proved", .null, toJson [("built", "proved")], Json.mkObj [("proved", .null)],
    Json.mkObj [("built", Json.mkObj [("mark", "proved"), ("bodies", Json.arr #[])])]].all
      fun j => (fromJson? (α := Built) j).toOption.isNone

deriving instance ToJson, FromJson for Ideil.Core.Pos
deriving instance ToJson, FromJson for Ideil.Core.Cad.Span
deriving instance ToJson, FromJson for Grade
deriving instance ToJson, FromJson for FeatureKind
deriving instance ToJson, FromJson for ArgKind
deriving instance ToJson, FromJson for Arg
deriving instance ToJson, FromJson for Call
deriving instance ToJson, FromJson for LinkedTheorem
deriving instance ToJson, FromJson for Feature
deriving instance ToJson, FromJson for CommandKind
deriving instance ToJson, FromJson for Ideil.Core.Cad.Command
deriving instance ToJson, FromJson for Features
deriving instance ToJson, FromJson for ShapeMark
deriving instance ToJson, FromJson for Drawn
deriving instance ToJson, FromJson for Built
deriving instance ToJson, FromJson for MakeArg
deriving instance ToJson, FromJson for Make
deriving instance ToJson, FromJson for Follow
deriving instance ToJson, FromJson for FeatureEdit

/-- What the derived instances write. -/
def derived : Json × Json × Json := wire%

/-- True if the derived instances read `t`. -/
def derivedRead (t : Json × Json × Json) : Bool := reads% t

/-- The checks. -/
def run (check : Check) : IO Unit := do
  let text (t : Json × Json × Json) := [t.1.compress, t.2.1.compress, t.2.2.compress]
  check "feature json: the interface writes what Lean derives" (text ours == text derived)
    s!"{text ours}\n{text derived}"
  check "feature json: the interface reads what the CAD worker writes" (weRead derived) ""
  check "feature json: the CAD worker reads what the interface writes" (derivedRead ours) ""
  check "feature json: a state with an unknown word is an error and no state" strict ""

end LeanTests.FeatureJson
