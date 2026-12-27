/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean.Data.Json
import Ideil.Core.CadFeature
import Ideil.Core.CadPicks
import Ideil.Core.CadWrite

/-!
# The features of a part as JSON

The types that the interface and the CAD worker share about the features of a part
(`Ideil.Core.Cad.Features`, `Ideil.Core.Cad.Built`, `Ideil.Core.Cad.PartPicks`,
`Ideil.Core.Cad.FeatureEdit`) belong to the core, which imports nothing of the `Lean` library. Their
`ToJson` and `FromJson` are here, for `Ideil.Engine.Protocol` and for the entries of the package
`cadview`.

`cadview` has these types as well, and derives their JSON, so the instances here are what Lean
derives. A structure is the object of its fields, each under its name without a `?` at its end, and
a field that is `none` is left out. A constructor without data is its name, and one with data is
the object that has the object of its arguments under its name. `LeanTests.FeatureJson` compares
the two. Each `toJson` takes its value apart by all its fields, so that a new field does not compile
until it is written here.
-/

namespace Ideil.Engine.Protocol

open Lean Ideil.Core Ideil.Core.Cad

/-- The member of `all` whose JSON is `j`: the reader of a type whose values have no data. -/
def wordOf? {α : Type} [ToJson α] (all : List α) (j : Json) : Except String α :=
  match all.find? (toJson · == j) with
  | some a => .ok a
  | none => .error s!"no word of this type: {(j.compress.take 80).toString}"

/-- The JSON of the constructor `name` with the arguments `args`. -/
def withData (name : String) (args : List (String × Json)) : Json :=
  Json.mkObj [(name, Json.mkObj args)]

instance : ToJson Pos := ⟨fun ⟨line, col⟩ =>
  Json.mkObj <| [("line", toJson line), ("col", toJson col)]⟩
instance : FromJson Pos := ⟨fun j => do
  let line ← j.getObjValAs? _ "line"
  let col ← j.getObjValAs? _ "col"
  return { line, col }⟩

instance : ToJson Span := ⟨fun ⟨start, stop⟩ =>
  Json.mkObj <| [("start", toJson start), ("stop", toJson stop)]⟩
instance : FromJson Span := ⟨fun j => do
  let start ← j.getObjValAs? _ "start"
  let stop ← j.getObjValAs? _ "stop"
  return { start, stop }⟩

instance : ToJson Grade := ⟨fun
  | .full => "full"
  | .partly => "partly"
  | .code => "code"⟩
instance : FromJson Grade := ⟨wordOf? [.full, .partly, .code]⟩

instance : ToJson FeatureKind := ⟨fun
  | .solid => "solid"
  | .bodies => "bodies"
  | .loft => "loft"
  | .sketch => "sketch"
  | .function => "function"
  | .group => "group"⟩
instance : FromJson FeatureKind := ⟨wordOf? [.solid, .bodies, .loft, .sketch, .function, .group]⟩

instance : ToJson ArgKind := ⟨fun
  | .number => "number"
  | .point => "point"
  | .check => "check"
  | .choice => "choice"
  | .text => "text"
  | .solid => "solid"
  | .sketch => "sketch"
  | .edges => "edges"
  | .faces => "faces"
  | .rule => "rule"
  | .list => "list"
  | .other => "other"⟩
instance : FromJson ArgKind := ⟨wordOf? [.number, .point, .check, .choice, .text, .solid, .sketch,
    .edges, .faces, .rule, .list, .other]⟩

instance : ToJson Arg := ⟨fun ⟨name, kind, span?, text, named, plain, feature?, calls⟩ =>
  Json.mkObj <| [("name", toJson name), ("kind", toJson kind), ("text", toJson text),
    ("named", toJson named), ("plain", toJson plain), ("calls", toJson calls)] ++
    Json.opt "span" span? ++ Json.opt "feature" feature?⟩
instance : FromJson Arg := ⟨fun j => do
  let name ← j.getObjValAs? _ "name"
  let kind ← j.getObjValAs? _ "kind"
  let span? ← j.getObjValAs? _ "span"
  let text ← j.getObjValAs? _ "text"
  let named ← j.getObjValAs? _ "named"
  let plain ← j.getObjValAs? _ "plain"
  let feature? ← j.getObjValAs? _ "feature"
  let calls ← j.getObjValAs? _ "calls"
  return { name, kind, span?, text, named, plain, feature?, calls }⟩

instance : ToJson Call := ⟨fun ⟨operation, callee, span, args, parent?⟩ =>
  Json.mkObj <| [("operation", toJson operation), ("callee", toJson callee), ("span", toJson span),
    ("args", toJson args)] ++
    Json.opt "parent" parent?⟩
instance : FromJson Call := ⟨fun j => do
  let operation ← j.getObjValAs? _ "operation"
  let callee ← j.getObjValAs? _ "callee"
  let span ← j.getObjValAs? _ "span"
  let args ← j.getObjValAs? _ "args"
  let parent? ← j.getObjValAs? _ "parent"
  return { operation, callee, span, args, parent? }⟩

instance : ToJson LinkedTheorem := ⟨fun ⟨decl, name, line?⟩ =>
  Json.mkObj <| [("decl", toJson decl), ("name", toJson name)] ++
    Json.opt "line" line?⟩
instance : FromJson LinkedTheorem := ⟨fun j => do
  let decl ← j.getObjValAs? _ "decl"
  let name ← j.getObjValAs? _ "name"
  let line? ← j.getObjValAs? _ "line"
  return { decl, name, line? }⟩

instance : ToJson Feature := ⟨fun ⟨decl, name, kind, doc, span, nameSpan?, bodySpan?, calls, uses,
    grade, suppressed, broken, theorems⟩ =>
  Json.mkObj <| [("decl", toJson decl), ("name", toJson name), ("kind", toJson kind),
    ("doc", toJson doc), ("span", toJson span), ("calls", toJson calls), ("uses", toJson uses),
    ("grade", toJson grade), ("suppressed", toJson suppressed), ("broken", toJson broken),
    ("theorems", toJson theorems)] ++
    Json.opt "nameSpan" nameSpan? ++ Json.opt "bodySpan" bodySpan?⟩
instance : FromJson Feature := ⟨fun j => do
  let decl ← j.getObjValAs? _ "decl"
  let name ← j.getObjValAs? _ "name"
  let kind ← j.getObjValAs? _ "kind"
  let doc ← j.getObjValAs? _ "doc"
  let span ← j.getObjValAs? _ "span"
  let nameSpan? ← j.getObjValAs? _ "nameSpan"
  let bodySpan? ← j.getObjValAs? _ "bodySpan"
  let calls ← j.getObjValAs? _ "calls"
  let uses ← j.getObjValAs? _ "uses"
  let grade ← j.getObjValAs? _ "grade"
  let suppressed ← j.getObjValAs? _ "suppressed"
  let broken ← j.getObjValAs? _ "broken"
  let theorems ← j.getObjValAs? _ "theorems"
  return { decl, name, kind, doc, span, nameSpan?, bodySpan?, calls, uses, grade, suppressed,
           broken, theorems }⟩

instance : ToJson CommandKind := ⟨fun
  | .header => "header"
  | .feature => "feature"
  | .shown => "shown"
  | .statement => "statement"
  | .definition => "definition"
  | .setting => "setting"
  | .note => "note"
  | .code => "code"⟩
instance : FromJson CommandKind := ⟨wordOf? [.header, .feature, .shown, .statement, .definition,
    .setting, .note, .code]⟩

instance : ToJson Cad.Command := ⟨fun ⟨span, kind, name, features⟩ =>
  Json.mkObj <| [("span", toJson span), ("kind", toJson kind), ("name", toJson name),
    ("features", toJson features)]⟩
instance : FromJson Cad.Command := ⟨fun j => do
  let span ← j.getObjValAs? _ "span"
  let kind ← j.getObjValAs? _ "kind"
  let name ← j.getObjValAs? _ "name"
  let features ← j.getObjValAs? _ "features"
  return { span, kind, name, features }⟩

instance : ToJson Features := ⟨fun ⟨version, commands, features⟩ =>
  Json.mkObj <| [("version", toJson version), ("commands", toJson commands),
    ("features", toJson features)]⟩
instance : FromJson Features := ⟨fun j => do
  let version ← j.getObjValAs? _ "version"
  let commands ← j.getObjValAs? _ "commands"
  let features ← j.getObjValAs? _ "features"
  return { version, commands, features }⟩

instance : ToJson ShapeMark := ⟨fun
  | .exact => "exact"
  | .rounded => "rounded"
  | .approximate => "approximate"⟩
instance : FromJson ShapeMark := ⟨wordOf? [.exact, .rounded, .approximate]⟩

instance : ToJson Effect := ⟨fun
  | .untold => "untold"
  | .nothing => "nothing"
  | .sameAs of => withData "sameAs" [("of", toJson of)]
  | .mixed skipped pairs seems unresolved limited => withData "mixed"
      [("skipped", toJson skipped), ("pairs", toJson pairs), ("seems", toJson seems),
       ("unresolved", toJson unresolved), ("limited", toJson limited)]
  | .overlap pairs seems => withData "overlap" [("pairs", toJson pairs), ("seems", toJson seems)]⟩
instance : FromJson Effect := ⟨fun j => do
  if let .str _ := j then return ← wordOf? [.untold, .nothing] j
  if let some d := (j.getObjVal? "mixed").toOption then
    return .mixed (← d.getObjValAs? _ "skipped") (← d.getObjValAs? _ "pairs")
      (← d.getObjValAs? _ "seems") (← d.getObjValAs? _ "unresolved") (← d.getObjValAs? _ "limited")
  if let some d := (j.getObjVal? "overlap").toOption then
    return .overlap (← d.getObjValAs? _ "pairs") (← d.getObjValAs? _ "seems")
  return .sameAs (← (← j.getObjVal? "sameAs").getObjValAs? _ "of")⟩

instance : ToJson Drawn := ⟨fun
  | .fixed => "fixed"
  | .free => "free"
  | .conflict => "conflict"⟩
instance : FromJson Drawn := ⟨wordOf? [.fixed, .free, .conflict]⟩

instance : ToJson Built := ⟨fun
  | .notChecked => "notChecked"
  | .built mark bodies effect =>
    withData "built" [("mark", toJson mark), ("bodies", toJson bodies), ("effect", toJson effect)]
  | .refused why operation origin? =>
    withData "refused" [("why", toJson why), ("operation", toJson operation),
      ("origin?", toJson origin?)]
  | .broken => "broken"
  | .notEvaluated why =>
    withData "notEvaluated" [("why", toJson why)]
  | .outOfDate => "outOfDate"
  | .sketched state freedom why =>
    withData "sketched" [("state", toJson state), ("freedom", toJson freedom), ("why", toJson why)]⟩
instance : FromJson Built := ⟨fun j => do
  if let .str _ := j then return ← wordOf? [.notChecked, .broken, .outOfDate] j
  if let some d := (j.getObjVal? "built").toOption then
    return .built (← d.getObjValAs? _ "mark") (← d.getObjValAs? _ "bodies")
      (← d.getObjValAs? _ "effect")
  if let some d := (j.getObjVal? "refused").toOption then
    return .refused (← d.getObjValAs? _ "why") (← d.getObjValAs? _ "operation")
      (← d.getObjValAs? _ "origin?")
  if let some d := (j.getObjVal? "notEvaluated").toOption then
    return .notEvaluated (← d.getObjValAs? _ "why")
  if let some d := (j.getObjVal? "sketched").toOption then
    return .sketched (← d.getObjValAs? _ "state") (← d.getObjValAs? _ "freedom")
      (← d.getObjValAs? _ "why")
  throw "no state of a feature"⟩

instance : ToJson MakeArg := ⟨fun ⟨param, text, named, dflt⟩ =>
  Json.mkObj <| [("param", toJson param), ("text", toJson text), ("named", toJson named),
    ("dflt", toJson dflt)]⟩
instance : FromJson MakeArg := ⟨fun j => do
  let param ← j.getObjValAs? _ "param"
  let text ← j.getObjValAs? _ "text"
  let named ← j.getObjValAs? _ "named"
  let dflt ← j.getObjValAs? _ "dflt"
  return { param, text, named, dflt }⟩

instance : ToJson Make := ⟨fun ⟨op, stem, decl, sign, input, other, method, args, on, several,
    bodies, also⟩ =>
  Json.mkObj <| [("op", toJson op), ("stem", toJson stem), ("decl", toJson decl),
    ("sign", toJson sign), ("input", toJson input), ("other", toJson other),
    ("method", toJson method), ("args", toJson args), ("on", toJson on),
    ("several", toJson several), ("bodies", toJson bodies), ("also", toJson also)]⟩
instance : FromJson Make := ⟨fun j => do
  let op ← j.getObjValAs? _ "op"
  let stem ← j.getObjValAs? _ "stem"
  let decl ← j.getObjValAs? _ "decl"
  let sign ← j.getObjValAs? _ "sign"
  let input ← j.getObjValAs? _ "input"
  let other ← j.getObjValAs? _ "other"
  let method ← j.getObjValAs? _ "method"
  let args ← j.getObjValAs? _ "args"
  let on ← j.getObjValAs? _ "on"
  let several ← j.getObjValAs? _ "several"
  let bodies ← j.getObjValAs? _ "bodies"
  let also ← j.getObjValAs? _ "also"
  return { op, stem, decl, sign, input, other, method, args, on, several, bodies, also }⟩

instance : ToJson Follow := ⟨fun
  | .one => "one"
  | .all => "all"
  | .none => "none"⟩
instance : FromJson Follow := ⟨wordOf? [.one, .all, .none]⟩

instance : ToJson FeatureEdit := ⟨fun
  | .insert make name after follow =>
    withData "insert" [("make", toJson make), ("name", toJson name), ("after", toJson after),
      ("follow", toJson follow)]
  | .change feature make =>
    withData "change" [("feature", toJson feature), ("make", toJson make)]
  | .rename feature name =>
    withData "rename" [("feature", toJson feature), ("name", toJson name)]
  | .delete feature reconnect =>
    withData "delete" [("feature", toJson feature), ("reconnect", toJson reconnect)]
  | .suppress feature off =>
    withData "suppress" [("feature", toJson feature), ("off", toJson off)]
  | .move feature by_ below =>
    withData "move" [("feature", toJson feature), ("by_", toJson by_), ("below", toJson below)]⟩
instance : FromJson FeatureEdit := ⟨fun j => do
  if let some d := (j.getObjVal? "insert").toOption then
    return .insert (← d.getObjValAs? _ "make") (← d.getObjValAs? _ "name")
      (← d.getObjValAs? _ "after") (← d.getObjValAs? _ "follow")
  if let some d := (j.getObjVal? "change").toOption then
    return .change (← d.getObjValAs? _ "feature") (← d.getObjValAs? _ "make")
  if let some d := (j.getObjVal? "rename").toOption then
    return .rename (← d.getObjValAs? _ "feature") (← d.getObjValAs? _ "name")
  if let some d := (j.getObjVal? "delete").toOption then
    return .delete (← d.getObjValAs? _ "feature") (← d.getObjValAs? _ "reconnect")
  if let some d := (j.getObjVal? "suppress").toOption then
    return .suppress (← d.getObjValAs? _ "feature") (← d.getObjValAs? _ "off")
  if let some d := (j.getObjVal? "move").toOption then
    return .move (← d.getObjValAs? _ "feature") (← d.getObjValAs? _ "by_")
      (← d.getObjValAs? _ "below")
  throw "no change of a feature"⟩

instance : ToJson PickText := ⟨fun ⟨text, why⟩ =>
  Json.mkObj <| [("text", toJson text), ("why", toJson why)]⟩
instance : FromJson PickText := ⟨fun j => do
  let text ← j.getObjValAs? _ "text"
  let why ← j.getObjValAs? _ "why"
  return { text, why }⟩

instance : ToJson GroupPick := ⟨fun ⟨text, edges⟩ =>
  Json.mkObj <| [("text", toJson text), ("edges", toJson edges)]⟩
instance : FromJson GroupPick := ⟨fun j => do
  let text ← j.getObjValAs? _ "text"
  let edges ← j.getObjValAs? _ "edges"
  return { text, edges }⟩

instance : ToJson Heading := ⟨fun ⟨numbers, level⟩ =>
  Json.mkObj <| [("numbers", toJson numbers), ("level", toJson level)]⟩
instance : FromJson Heading := ⟨fun j => do
  let numbers ← j.getObjValAs? _ "numbers"
  let level ← j.getObjValAs? _ "level"
  return { numbers, level }⟩

instance : ToJson EdgeWay := ⟨fun ⟨pick, group, chain, heading, tip?⟩ =>
  Json.mkObj <| [("pick", toJson pick), ("group", toJson group), ("chain", toJson chain),
    ("heading", toJson heading)] ++ (tip?.map fun k => ("tip", toJson k)).toList⟩
instance : FromJson EdgeWay := ⟨fun j => do
  let pick ← j.getObjValAs? _ "pick"
  let group ← j.getObjValAs? _ "group"
  let chain ← j.getObjValAs? _ "chain"
  let heading ← j.getObjValAs? _ "heading"
  let tip? ← match j.getObjVal? "tip" with
    | .ok k => some <$> fromJson? k
    | .error _ => pure none
  return { pick, group, chain, heading, tip? }⟩

instance : ToJson FaceWay := ⟨fun ⟨pick, around, heading⟩ =>
  Json.mkObj <| [("pick", toJson pick), ("around", toJson around), ("heading", toJson heading)]⟩
instance : FromJson FaceWay := ⟨fun j => do
  let pick ← j.getObjValAs? _ "pick"
  let around ← j.getObjValAs? _ "around"
  let heading ← j.getObjValAs? _ "heading"
  return { pick, around, heading }⟩

instance : ToJson PartPicks := ⟨fun ⟨edges, faces⟩ =>
  Json.mkObj <| [("edges", toJson edges), ("faces", toJson faces)]⟩
instance : FromJson PartPicks := ⟨fun j => do
  let edges ← j.getObjValAs? _ "edges"
  let faces ← j.getObjValAs? _ "faces"
  return { edges, faces }⟩

end Ideil.Engine.Protocol
