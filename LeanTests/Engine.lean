/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Ideil.Engine.Embedded.Status
import Ideil.Kernel.Verify
import Ideil.Engine.Protocol
import Ideil.Engine.Embedded.Spans
import Ideil.Engine.Embedded.GoalHover
import Ideil.Engine.Embedded.CodeActions
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.Parts
import LeanTests.Support.Units
import LeanTests.Support.Permits
import LeanTests.EngineClient
import LeanTests.SpawnClass
import LeanTests.LakeReuse
import LeanTests.CachedImports
import LeanTests.CadEdits
import LeanTests.CadFeatures
import LeanTests.CadLinks
import LeanTests.DocumentIdentity
import LeanTests.LinkedFolders
import LeanTests.TextPlaces
import LeanTests.DocumentPool
import LeanTests.KeptEngines
import LeanTests.HeaderDiags
import LeanTests.EmbeddedRefusal
import LeanTests.LakeReuseProbe
import LeanTests.InputsCostProbe
import LeanTests.WorkerPreamble
import LeanTests.LakeServerSetup
import LeanTests.SharedRuntime
import LeanTests.ExternalEngine
import LeanTests.ExternalProbe
import LeanTests.ExternalNav
import LeanTests.FreshImports
import LeanTests.LeftRunning
import LeanTests.Initializers
import LeanTests.OtherToolchains
import LeanTests.PackageOverrides
import LeanTests.TypedBelow
import LeanTests.WorkerStop
import LeanTests.ToolchainSources
import LeanTests.ProjectToolchain
import LeanTests.AutoBlueprint
import LeanTests.Support.Args
import LeanTests.WorkspaceSymbolsEngine
import LeanTests.GoalsSlowTail
import LeanTests.GoalsSlowTail

/-!
# Engine unit tests

`ideil-engine-test`: unit tests of the embedded engine's pure helpers that need `Lean.*` (so they
cannot live in `LeanTests/Unit.lean`): `classify`, `declsOfStx` on parsed commands, `tagOf` on
hand-built messages; worker protocol JSON round trips, `WireTokens`, `importKey`; spans:
`flatten`, `ppExprSpans`. Run with `lake exe ideil-engine-test --all`.
-/

open Lean Ideil.Engine Ideil.Engine.Embedded

open LeanTests.Support (Result argsAnswered? count nothingAsked? unitPick withScratch)

/-- One check; a failure prints `FAIL: <name> (<detail>)`. -/
def check (r : IO.Ref Result) (name : String) (ok : Bool) (detail : String := "") : IO Unit :=
  count r name ok fun _ => s!"FAIL: {name}{if detail.isEmpty then "" else s!" ({detail})"}"

private def diag (sev : Severity) (tag? : Option DiagTag := none) : Diagnostic :=
  { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity := sev, message := "m", tag? }

/-- The checks of `classify`. -/
def classifyTests (r : IO.Ref Result) : IO Unit := do
  let err := diag .error
  let warn := diag .warning
  let sorryW := diag .warning (some .hasSorry)
  let acc := diag .info (some .goalsAccomplished)
  check r "classify: unfinished is pending" (classify false #[err] #[] #[] == .pending)
  check r "classify: error beats sorry" (classify true #[sorryW, err] #[] #[] == .error)
  check r "classify: hasSorry warning is sorry" (classify true #[sorryW] #[acc] #[] == .sorry)
  check r "classify: transitive sorryAx is sorry" (classify true #[] #[acc] #[``sorryAx] == .sorry)
  check r "classify: a plain warning with a proof is a warning"
      (classify true #[warn] #[acc] #[``propext] == .warning)
  check r "classify: a goals-accomplished message gives accomplished"
      (classify true #[diag .info] #[acc] #[``propext] ==
    .accomplished)
  check r "classify: nothing is ok" (classify true #[] #[] #[] == .ok)
  check r "classify: DeclState order is worst first" (compare DeclState.pending DeclState.ok == .lt)

private def parseCmd (env : Environment) (src : String) : Except String Syntax :=
  Parser.runParserCategory env `command src

/-- The checks of `declsOfStx` on parsed commands. -/
def declsTests (r : IO.Ref Result) (env : Environment) : IO Unit := do
  let mutualSrc := "mutual\n  def isEven : Nat → Bool | 0 => true | n + 1 => isOdd n\n  \
    def isOdd : Nat → Bool | 0 => false | n + 1 => isEven n\nend"
  match parseCmd env mutualSrc with
  | .error e => check r "declsOfStx: mutual parses" false e
  | .ok stx =>
    let ds := declsOfStx mutualSrc.toFileMap stx
    check r "declsOfStx: mutual gives two members" (ds.map (·.name) == #["isEven", "isOdd"])
      (toString (repr ds))
    check r "declsOfStx: mutual members are definitions"
      (ds.all (·.kind == .definition))
    check r "declsOfStx: mutual members start at their own lines"
        (ds.map (·.range.start) == #[⟨1, 2⟩, ⟨2, 2⟩])
      (toString (repr (ds.map (·.range))))
    check r "declsOfStx: mutual members select their names"
      (ds.map (·.selection) == #[⟨⟨1, 6⟩, ⟨1, 12⟩⟩, ⟨⟨2, 6⟩, ⟨2, 11⟩⟩])
      (toString (repr (ds.map (·.selection))))
  let instSrc := "instance : Inhabited Unit := ⟨()⟩"
  match parseCmd env instSrc with
  | .error e => check r "declsOfStx: instance parses" false e
  | .ok stx =>
    let ds := declsOfStx instSrc.toFileMap stx
    check r "declsOfStx: anonymous instance name"
      (ds.map (·.name) == #["instance : Inhabited Unit"]) (toString (repr ds))
    check r "declsOfStx: an anonymous instance has the instance kind"
        (ds.map (·.kind) == #[.instance])
  let namedSrc := "instance instFoo : Inhabited Nat := ⟨0⟩"
  match parseCmd env namedSrc with
  | .error e => check r "declsOfStx: named instance parses" false e
  | .ok stx =>
    let ds := declsOfStx namedSrc.toFileMap stx
    check r "declsOfStx: a named instance keeps its name"
        (ds.map (·.name) == #["instFoo"]) (toString (repr ds))
  let exSrc := "example : 1 = 1 := rfl"
  match parseCmd env exSrc with
  | .error e => check r "declsOfStx: example parses" false e
  | .ok stx =>
    let ds := declsOfStx exSrc.toFileMap stx
    check r "declsOfStx: an example has the example kind"
        (ds.map (fun d => (d.name, d.kind)) == #[("example", .example)])
  match parseCmd env "#check Nat" with
  | .error e => check r "declsOfStx: #check parses" false e
  | .ok stx => check r "declsOfStx: #check has no declaration"
                (declsOfStx "#check Nat".toFileMap stx).isEmpty
  -- what Lean elaborates as an example, whatever command holds it
  let kinds : Array (String × Bool) := #[("example : 1 = 1 := rfl", true),
    ("mutual\nexample : 1 = 1 := rfl\nend", true), ("theorem t : 1 = 1 := rfl", false),
    ("open Nat in example : 1 = 1 := rfl", false), ("#check Nat", false)]
  for (src, want) in kinds do
    match parseCmd env src with
    | .error e => check r s!"holdsExample: {src} parses" false e
    | .ok stx => check r s!"holdsExample: {src.replace "\n" " "} is {want}"
                  (holdsExample stx == want)
  -- one macro call made two theorems at one range: each constant goes to the one it names
  let at1 : Range := ⟨⟨4, 0⟩, ⟨4, 3⟩⟩
  let two : Array RawDecl := #[{ name := "a", kind := .theorem, range := at1, selection := at1 },
    { name := "b", kind := .theorem, range := at1, selection := at1 },
    { name := "example", kind := .example, range := at1, selection := at1 }]
  check r "ownerIn: of declarations at one range, a constant goes to the one it names"
    (ownerIn two (some ⟨4, 1⟩) (some `N.b) == some 1 &&
      ownerIn two (some ⟨4, 1⟩) (some `a) == some 0)
  check r "ownerIn: an example owns no constant"
    (ownerIn #[two[2]!] (some ⟨4, 1⟩) (some `c) == none && ownerIn #[two[2]!] none none == none)

private def msg (data : MessageData) (severity := MessageSeverity.warning) : Message :=
  { fileName := "<test>", pos := ⟨1, 0⟩, data, severity }

/-- The checks of `tagOf` on hand-built messages. -/
def tagTests (r : IO.Ref Result) : IO Unit := do
  check r "tagOf: the sorry warning is tagged hasSorry"
      (tagOf (msg (.tagged `hasSorry m!"declaration uses `sorry`")) ==
    some .hasSorry)
  check r "tagOf: the goals message is tagged goalsAccomplished"
    (tagOf (msg (.tagged `goalsAccomplished m!"Goals accomplished!") .information) ==
      some .goalsAccomplished)
  check r "tagOf: the unsolved goals error is tagged unsolvedGoals"
    (tagOf (msg (.tagged `Tactic.unsolvedGoals m!"unsolved goals") .error) == some .unsolvedGoals)
  check r "tagOf: the linter message is tagged unusedVariable"
    (tagOf (msg (.tagged Linter.linter.unusedVariables.name m!"unused")) == some .unusedVariable)
  check r "tagOf: the deprecation warning is tagged deprecated"
      (tagOf (msg (.tagged ``Linter.deprecatedAttr m!"deprecated")) ==
    some .deprecated)
  check r "tagOf: nested tag found" (tagOf (msg (m!"a" ++ .tagged `hasSorry m!"b")) ==
    some .hasSorry)
  check r "tagOf: goalsAccomplished beats hasSorry"
    (tagOf (msg (.tagged `hasSorry (.tagged `goalsAccomplished m!"x"))) == some .goalsAccomplished)
  check r "tagOf: a plain message has no tag" (tagOf (msg m!"plain")).isNone

/-- the declaration a con-leche reject/decline names. -/
def failingDeclTests (r : IO.Ref Result) : IO Unit := do
  let p := Ideil.Kernel.Verify.parseFailingDecl?
  check r "parseFailingDecl?: a declined theorem is named"
    (p
    "con-leche: not implemented yet: use of the sorryAx axiom in value of bad [at theorem bad, \
    fold position 302] (--verified) t=0.1s" == some `bad)
  check r "parseFailingDecl?: dotted name, def"
    (p "con-leche: invalid: type mismatch [at def Foo.bar, fold position 3] (--verified)" ==
    some `Foo.bar)
  check r "parseFailingDecl?: the tag is found on a later line"
    (p "progress 10\ncon-leche: declined: x [at axiom evil, fold position 1]\n" == some `evil)
  check r "parseFailingDecl?: an accepted run names no declaration" (p "con-leche: accepted 26 \
      declarations (--verified)").isNone
  check r "parseFailingDecl?: a malformed tag names no declaration" (p "error [at , x]").isNone
/-! ## Worker protocol -/

section Protocol
open Ideil.Engine.Protocol

private def roundTrip {α : Type} [ToJson α] [FromJson α] [BEq α] (a : α) : Bool :=
  let line := encodeLine a
  !line.contains '\n' && (decodeLine (α := α) line).toOption == some a

private def rg (l c l' c' : Nat) : Range := ⟨⟨l, c⟩, ⟨l', c'⟩⟩

/-- The worker protocol JSON round trips, `WireTokens` and `importKey`. -/
def protocolTests (r : IO.Ref Result) : IO Unit := do
  let p : Pos := ⟨3, 4⟩
  let reqs : List Req := [
    .openDoc "/tmp/a b/ö.lean" "theorem t : 1 = 1 := rfl\n-- \"quoted\" \t tab\n",
    .update 7 "x\r\ny", .refresh 8 "y\n", .goalsAt p, .waitIdle 60000, .shutdown, .hoverAt p,
    .definitionAt p, .completionsAt p 200 20, .semanticTokens, .symbols, .referencesAt p,
    .renameAt p "y'", .goalsStructuredAt p 80 true, .declStatus,
    .auditDecls none, .auditDecls (some "theorem t : True := trivial\n"),
    .verify "theorem t : True := trivial\n" .conLeche 30000, .verify "" .off 5,
    .evalScratch "#eval two + two\n#check Nat.add_comm"]
  for q in reqs do
    check r s!"Req round trip: {repr q}" (roundTrip q) (encodeLine q)
    check r s!"ReqMsg round trip: {repr q}" (roundTrip ({ id := 42, req := q } : ReqMsg))
  let diag : Diagnostic :=
    { range := rg 0 1 2 3, severity := .warning, message := "a\nb", tag? := some .hasSorry }
  let hyp : Hyp := { names := #["h", "h'"], type := "p ∧ q", value? := some "⟨hp, hq⟩",
                     isInserted := true }
  let goal : Goal :=
    { userName? := some "succ", hyps := #[hyp], type := "q ∧ p", isRemoved := true }
  let loc : Location :=
    { path := "/x/Init/Prelude.lean", range := rg 1 0 9 0, selection := rg 1 4 1 7,
                          module? := some `Init.Prelude, isFallback := true }
  let item : CompletionItem := { label := "succ", kind := .function, detail? := some "Nat → Nat",
                                 replace? := some (rg 1 1 1 3), sortText? := some "0" }
  let decl : DeclStatus := {
    name := "t", constants := #[`t], kind := .«theorem», range := rg 0 0 1 0
    selection := rg 0 8 0 9, status := .«sorry», kernel := .verified, axioms := #[``sorryAx] }
  let ds : DeclStatuses :=
    { decls := #[decl], version := 3, coveredThroughLine := 5, complete := true }
  let toks : Tokens := {
    tokens := #[⟨0, 0, 7, .keyword⟩, ⟨0, 8, 1, .function⟩, ⟨2, 3, 5, .sorryLike⟩,
      ⟨4, 0, 2, .«variable»⟩, ⟨5, 1, 1, .property⟩, ⟨6, 0, 3, .other⟩]
    version := 2, coveredThroughLine := 7, complete := false }
  let audit : AuditDecl := { name := `Foo.«bad name», kind := .«theorem», line := 4,
                             typeText := "∀ n, n = n", hasSorry := true,
                             axioms := #[``sorryAx, ``propext] }
  let verdict : Checked :=
    { outcome := .declined, code := some 4294967295, reason := "use of sorryAx", ms := 3,
      exportBytes := 1024, exportMs := 1, checker := .conLeche, failingDecl? := some `Foo.bad }
  let resps : List Resp := [
    .unit, .bool true, .bool false, .goals none,
      .goals (some { goals := #["⊢ 1 = 1"], isTermGoal := true }),
    .hover none,
      .hover (some { signature := "Nat.succ : Nat → Nat", doc := "doc", range := rg 1 2 1 6 }),
    .locations #[], .locations #[loc, { loc with module? := none, path := "" }],
    .completions none, .completions
      (some { items := #[item, { label := "x", kind := .keyword }], isIncomplete := true }),
    .tokens none, .tokens (some (WireTokens.ofTokens toks)),
    .symbols
      #[{ name := "Foo", kind := .«namespace», range := rg 0 0 9 0, selection := rg 0 10 0 13,
          depth := 0 }],
    .ranges #[rg 1 1 1 2, rg 3 0 3 4], .edits none,
      .edits (some #[{ range := rg 1 1 1 2, newText := "y" }]),
    .structured none,
    .structured
      (some { goals := #[goal], isTermGoal := true, termRange? := some (rg 1 1 1 5),
              accomplished := true }),
    .declStatus none, .declStatus (some ds), .error "boom",
    .audit none, .audit (some (#[], 0)),
      .audit (some (#[audit, { audit with hasSorry := false, axioms := #[] }], 1)),
    .verdict none,
      .verdict (some { outcome := .accepted, code := some 0, accepted := 26, ms := 12 }),
    .verdict (some verdict),
      .verdict (some { verdict with outcome := .timeout, code := none, checker := .off }),
      .verdict (some { verdict with outcome := .noAnswer, code := some 3, records := 82,
                                    judged := 8, reason := "fuel exhausted: whnfCore" }),
    .scratch #[], .scratch #[diag, Ideil.Engine.scratchError Ideil.Engine.scratchNotReadyMsg]]
  for (x, i) in resps.zipIdx do
    check r s!"Resp round trip {i}: {repr x}" (roundTrip x) (encodeLine x)
    check r s!"Msg.resp round trip {i}: {repr x}" (roundTrip (Msg.resp 9 x))
  let st : EngineStatus :=
    { busy := true, progressLine := some 12, lastError := some "x", label := "embedded",
                             note? := some "worker restarted at 4100 MB" }
  let notes : List Notify :=
    [.status 3 st, .status 0 { st with progressLine := none, lastError := none, note? := none },
    .diagnostics 1 #[diag, { diag with tag? := none, severity := .error }], .diagnostics 0 #[],
      .hello 1234]
  for (n, i) in notes.zipIdx do
    check r s!"Notify round trip {i}: {repr n}" (roundTrip n) (encodeLine n)
    check r s!"Msg.notify round trip {i}: {repr n}" (roundTrip (Msg.notify n))
  check r "WireTokens: tokens convert to the wire form and back"
      ((WireTokens.ofTokens toks).toTokens == toks)
  check r "WireTokens: four numbers per token" ((WireTokens.ofTokens toks).data.size == 4 *
    toks.tokens.size)
  check r "WireTokens: an empty token list round trips"
      ((WireTokens.ofTokens { toks with tokens := #[] }).toTokens ==
    { toks with tokens := #[] })
  -- importKey
  let k := importKey
  check r "importKey: a file without imports has an empty key"
      (k "theorem t : True := trivial\n" == "")
  check r "importKey: comments and layout ignored"
    (k "-- c\n/- block /- nested -/ -/\nimport  A.B   -- tail\nimport C\ntheorem t := 1" ==
     k "import A.B\n\nimport C\n/-- doc -/\ndef x := 1")
  check r "importKey: the imports are joined into one key"
      (k "import A.B\nimport C\ntheorem t := 1" == "import A.B import C")
    (k "import A.B\nimport C\ntheorem t := 1")
  check r "importKey: stops at the first command" (k "import A\nopen B\nimport C" == "import A")
  check r "importKey: several modules on one line" (k "import A B\ndef x := 1" == "import A B")
  check r "importKey: public import differs from import"
    (k "module\npublic import A\n" != k "module\nimport A\n")
  check r "importKey: public import words" (k "module\n\npublic import A.B\nimport all C\n" ==
    "module public import A.B import all C")
    (k "module\n\npublic import A.B\nimport all C\n")
  check r "importKey: a commented-out import is ignored" (k "-- import A\ndef x := 1" == "")
  check r "importKey: another imported module changes the key" (k "import A\n" != k "import A.B\n")
  check r "importKey: edit below the header" (k "import A\ndef x := 1" == k "import A\ndef x := 2")

end Protocol

/-! ## Spans -/

section Spans
open Lean.Widget

private def sp (s e : Nat) (k : SpanKind) : Span := { start := s, stop := e, kind := k }

/-- The checks of the span `flatten`. -/
def flattenTests (r : IO.Ref Result) : IO Unit := do
  -- "a fun x\n  y z": `a` untagged, tag 1 (other) holds `fun x\n  ` and tag 2 (local) `y`
  let tt : TaggedText (Nat × Nat) := .append #[.text "a ",
    .tag (1, 0) (.append #[.text "fun x\n  ", .tag (2, 2) (.text "y")]), .text " z"]
  let kindOf : Nat → TagKind := fun n => if n == 2 then { kind := .local } else {}
  let got := flatten kindOf tt
  check r "flatten: one array per line" (got.size == (tt.stripTags.splitOn "\n").length)
    (toString (repr got))
  check r "flatten: nested tags across a newline"
    (got == #[#[sp 0 1 .other, sp 2 5 .keyword, sp 6 7 .other], #[sp 2 3 .local, sp 4 5 .other]])
    (toString (repr got))
  -- same kind, same tag: merged across blanks; same kind, different tag: not merged
  let tt2 : TaggedText (Nat × Nat) :=
    .append #[.tag (1, 0) (.text "( a b )"), .tag (3, 0) (.text "c")]
  check r "flatten: merge same tag"
    (flatten (fun _ => {}) tt2 == #[#[sp 0 7 .other, sp 7 8 .other]])
    (toString (repr (flatten (fun _ => {}) tt2)))
  -- an application with a constant head: identifiers directly inside are that constant
  let tt3 : TaggedText (Nat × Nat) := .tag (1, 0)
    (.append #[.text "Nat.succ ", .tag (2, 0) (.text "n"), .text " + 1"])
  let k3 : Nat → TagKind := fun n => if n == 2 then { kind := .local } else
    { head? := some ``Nat.succ }
  check r "flatten: an application head becomes a constant span"
    (flatten k3 tt3 == #[#[sp 0 8 (.const ``Nat.succ), sp 9 10 .local, sp 11 14 .other]])
    (toString (repr (flatten k3 tt3)))
  check r "innermostTagAt: a position inside y finds the innermost tag"
      (innermostTagAt tt 1 2 == some (2, 2))
  check r "innermostTagAt: a position on fun finds the fun tag"
      (innermostTagAt tt 0 3 == some (1, 0))
  check r "innermostTagAt: an untagged position finds nothing" (innermostTagAt tt 0 0 == none)
  check r "innermostTagAt: past the line end" (innermostTagAt tt 0 40 == none)
  -- JSON round trips
  let kinds : List SpanKind := [.const `Nat.add, .const `Foo.«bad name», .local, .keyword, .sort,
    .literal, .mvar, .other]
  for k in kinds do
    check r s!"SpanKind JSON round trip: {repr k}"
      ((fromJson? (toJson k) : Except String SpanKind).toOption == some k) (toJson k).compress
    check r s!"Span JSON round trip: {repr k}"
      ((fromJson? (toJson (sp 3 9 k)) : Except String Span).toOption == some (sp 3 9 k))
  let g : Goal :=
    { hyps := #[{ names := #["k"], type := "Nat", value? := some "n",
                  typeSpans := #[#[sp 0 3 (.const `Nat)]],
                                valueSpans := #[#[sp 0 1 .local]] }], type := "a\nb",
                    typeSpans := #[#[sp 0 1 .local], #[]] }
  check r "Goal with spans JSON round trip" ((fromJson? (toJson g) : Except String Goal).toOption ==
    some g) (toJson g).compress
  check r "Protocol: structured goals with spans"
    (roundTrip (Ideil.Engine.Protocol.Resp.structured (some { goals := #[g] })))

/-- Elaborates `src` (a closed `∀ …, body`), opens the binders and runs `k` on the body. -/
def withBody {α : Type} (env : Environment) (src : String) (k : Expr → MetaM α) : IO
  (Except String α) := do
  match Parser.runParserCategory env `term src with
  | .error e => return .error e
  | .ok stx =>
    let act : Elab.TermElabM α := do
      let e ← Elab.Term.elabTerm stx none
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      Meta.forallTelescope e fun _ body => k body
    let ctx : Core.Context := { fileName := "<test>", fileMap := default, maxHeartbeats := 0 }
    try
      let (a, _) ← (act.run' {} |>.run' {} |>.toIO ctx { env })
      return .ok a
    catch e => return .error (toString e)

/-- The checks of `ppExprSpans`. -/
def ppSpansTests (r : IO.Ref Result) (env : Environment) : IO Unit := do
  -- features.lean's `pair` goal (`⊢ q ∧ n + m = m + n` with `p q : Prop`, `n m : Nat`), and a
  -- longer one that wraps at width 40
  let srcs := ["∀ (p q : Prop) (n m : Nat), q ∧ n + m = m + n",
    "∀ (p q : Prop) (n m : Nat), (q ∧ n + m = m + n) ∧ (p ∨ q) ∧ (fun x => x + n) m = m + n ∧ ∃ k, \
      k = n * m + m * n"]
  for (src, si) in srcs.zipIdx do
    for w in [40, 120] do
      match ← withBody env src fun b => do
          let (s, spans) ← ppExprSpans b w
          return (s, (← PrettyPrinter.ppExpr b).pretty w, spans) with
      | .error e => check r s!"ppExprSpans: elab {src}" false e
      | .ok (s, p, spans) =>
        check r s!"ppExprSpans: stripTags == pretty at {w}: {src}" (s == p) s!"{s} vs {p}"
        check r s!"ppExprSpans: one span array per line at {w} (expression {si + 1})"
            (spans.size == (s.splitOn "
").length)
        let lines := (s.splitOn "
").toArray
        let sorted := spans.toList.zip lines.toList |>.all fun (ls, line) =>
          (ls.toList.zip (ls.toList.drop 1)).all (fun (a, b) => a.stop ≤ b.start) &&
          ls.all (fun sp => sp.start < sp.stop && sp.stop ≤ line.length)
        check r s!"ppExprSpans: spans sorted, non-empty, inside the line at {w} (expression \
            {si + 1})" sorted
          (toString (repr spans))
  -- the long one wraps at 40
  match ← withBody env srcs[1]! fun b => do return (← ppExprSpans b 40) with
  | .error e => check r "ppExprSpans: wrap elab" false e
  | .ok (s, spans) =>
    check r "ppExprSpans: wraps at 40" (spans.size > 1) s
    let all := spans.flatten
    check r "ppExprSpans: the fun keyword gets a keyword span"
        (all.any fun sp => sp.kind == .keyword &&
      ((s.splitOn "
").toArray.any fun l => (l.drop sp.start |>.take (sp.stop - sp.start)).toString == "fun")) s
    check r "ppExprSpans: the exists symbol gets a keyword span"
        (all.any fun sp => sp.kind == .keyword &&
      ((s.splitOn "\n").toArray.any fun l =>
        (l.drop sp.start |>.take (sp.stop - sp.start)).toString == "∃")) s
    check r "ppExprSpans: bound variables get local spans" (all.any (·.kind == .local))
  -- constants and ∀
  match ← withBody env "Nat.add = Nat.add ∧ ∀ n : Nat, Nat.succ n = n + 1" fun b =>
    do return (← ppExprSpans b 120) with
  | .error e => check r "ppExprSpans: const elab" false e
  | .ok (s, spans) =>
    let all := spans.flatten
    let text (sp : Span) : String := ((s.splitOn "
")[0]!.drop sp.start |>.take (sp.stop - sp.start)).toString
    check r "ppExprSpans: Nat.add gets a constant span"
        (all.any fun sp => sp.kind == .const ``Nat.add &&
      text sp == "Nat.add")
      s!"{s} {repr spans}"
    check r "ppExprSpans: the forall symbol gets a keyword span"
        (all.any fun sp => sp.kind == .keyword && text sp == "∀")
      s!"{s} {repr spans}"
    check r "ppExprSpans: const Nat in a binder" (all.any fun sp => sp.kind == .const ``Nat &&
      text sp == "Nat")
      s!"{s} {repr spans}"
    check r "ppExprSpans: the number 1 gets a literal span"
        (all.any fun sp => sp.kind == .literal && text sp == "1")
      s!"{s} {repr spans}"

end Spans

/-! ### Hover inside goals -/

/-- The checks of the hover inside goals. -/
def goalHoverTests (r : IO.Ref Result) (env : Environment) : IO Unit := do
  for part in [GoalPart.target, .hyp 3, .value 0] do
    check r s!"GoalPart JSON round trip {repr part}"
      ((fromJson? (toJson part) : Except String GoalPart).toOption == some part)
        (toJson part).compress
  let rg : Range := ⟨⟨1, 0⟩, ⟨2, 3⟩⟩
  let loc : Location := { path := "/x/Init/Prelude.lean", range := rg, selection := rg }
  let loc := { loc with module? := some `Init.Prelude }
  let h : GoalTermHover :=
    { kind := "const", name? := some "Nat", typeText := "Type", doc? := some "d",
      defOf? := some loc }
  check r "GoalTermHover JSON round trip"
    ((fromJson? (toJson h) : Except String GoalTermHover).toOption == some h)
    (toJson h).compress
  check r "Protocol: hoverGoalTerm request round trip"
    (roundTrip (Ideil.Engine.Protocol.Req.hoverGoalTerm ⟨17, 23⟩ 0 (.hyp 1) 0 0 120))
  check r "Protocol: goalHover response round trip"
    (roundTrip (Ideil.Engine.Protocol.Resp.goalHover (some h)))
  let src := "∀ (n : Nat), Nat.succ n = n + 1"
  match ← withBody env src fun b => do
      let (s, spans) ← ppExprSpans b 120
      let line := (s.splitOn "\n")[0]!
      let colOf (k : SpanKind → Bool) : Option Nat := (spans[0]!.find? (k ·.kind)).map (·.start)
      let cConst := colOf (· matches .const _)
      let cLocal := colOf (· == .«local»)
      let cOther := colOf (· == .other)
      let hc ← cConst.mapM fun c => hoverInExpr b 120 0 c
      let hl ← cLocal.mapM fun c => hoverInExpr b 120 0 c
      let ho ← cOther.mapM fun c => hoverInExpr b 120 0 c
      let hb ← hoverInExpr b 120 0 (line.length + 5)
      return (s, hc, hl, ho, hb) with
  | .error e => check r "hoverInExpr: elab" false e
  | .ok (s, hc, hl, ho, hb) =>
    match hc with
    | some (some (hv, ts)) =>
      check r "hoverInExpr: a constant has its kind and name"
          (hv.kind == "const" && hv.name? == some "Nat.succ")
        s!"{s} {repr hv}"
      check r "hoverInExpr: a constant shows its type" (hv.typeText == "Nat → Nat") hv.typeText
      check r "hoverInExpr: const has a definition target"
        (ts.size == 1 && ts[0]!.module? == some `Init.Prelude)
    | _ => check r "hoverInExpr: const hover" false s
    match hl with
    | some (some (hv, _)) =>
      check r "hoverInExpr: local n : Nat" (hv.kind == "local" && hv.name? == some "n" &&
        hv.typeText == "Nat")
        s!"{s} {repr hv}"
    | _ => check r "hoverInExpr: local hover" false s
    check r "hoverInExpr: other is none" (ho matches some none) s
    check r "hoverInExpr: past the line end is none" hb.isNone s

/-- `uiGoalsOf` copies spans (kind words, constant names) and `accomplished`. -/
def uiGoalsOfTests (r : IO.Ref Result) : IO Unit := do
  let sp (a b : Nat) (k : SpanKind) : Span := { start := a, stop := b, kind := k }
  let h1 : Hyp := { names := #["n", "m"], type := "Nat", typeSpans := #[#[sp 0 3 (.const `Nat)]] }
  let h2 : Hyp := { h1 with names := #["k"], value? := some "n + 1" }
  let h2 := { h2 with valueSpans := #[#[sp 0 1 .local, sp 4 5 .literal]] }
  let g : Goal := { type := "n = m", hyps := #[h1, h2] }
  let g := { g with typeSpans := #[#[sp 0 1 .local, sp 2 3 .other, sp 4 5 .local]] }
  let u := Ideil.UI.EngineBridge.uiGoalsOf { goals := #[g] }
  let ug := u.goals[0]!
  check r "uiGoalsOf: the goal target carries its spans"
    (ug.typeSpans.map (·.map (·.kind)) == #[#["local", "other", "local"]])
  check r "uiGoalsOf: a constant span carries its name"
    (ug.hyps[0]!.typeSpans == #[#[{ start := 0, stop := 3, kind := "const", name? := some "Nat" }]])
  check r "uiGoalsOf: a hypothesis value carries its spans"
      (ug.hyps[1]!.valueSpans.map (·.map (·.kind)) ==
    #[#["local", "literal"]])
  check r "uiGoalsOf: open goals are not accomplished" (!u.accomplished)
  check r "uiGoalsOf: finished goals are accomplished"
    (Ideil.UI.EngineBridge.uiGoalsOf { goals := #[], accomplished := true }).accomplished

/-! ### Code actions -/

/-- a `sorry` that only comes from an errored declaration of the file is `ok`. -/
def dependentSorryTests (r : IO.Ref Result) : IO Unit := do
  let rng (a b : Nat) : Range := ⟨⟨a, 0⟩, ⟨b, 0⟩⟩
  let d (n : String) (a b : Nat) (st : DeclState) : DeclStatus :=
    { name := n, kind := .theorem, range := rng a b, selection := rng a a, status := st }
  let ds : DeclStatuses := { decls := #[d "bad" 0 2 .error, d "dep" 4 5 .sorry, d "own" 7 8 .sorry],
                             version := 1, coveredThroughLine := 9, complete := true }
  let sorryW : Diagnostic :=
    { range := rng 7 7, severity := .warning, message := "declaration uses 'sorry'",
      tag? := some .hasSorry }
  let out := Ideil.UI.EngineBridge.demoteDependentSorry ds #[sorryW]
  check r "dependant of an errored decl is ok, own sorry stays"
    (out.decls.map (·.status) == #[.error, .ok, .sorry]) s!"{repr (out.decls.map (·.status))}"
  let noErr := { ds with decls := ds.decls.extract 1 3 }
  check r "without an error in the file, sorryAx alone stays sorry"
    ((Ideil.UI.EngineBridge.demoteDependentSorry noErr #[]).decls.map (·.status) ==
      #[.sorry, .sorry]) ""

open Ideil.Engine.Supervised in
/-- the supervised watchdog's rule on made-up samples. -/
def watchdogTests (r : IO.Ref Result) : IO Unit := do
  let cfg : WatchCfg := { growthMb := 2048, hardMb := 14000, graceMs := 5000, minGapMs := 60000 }
  let base : WatchSample := { nowMs := 100000, rssMb := 5500, idle := true, spawnedMs := 0,
                              baseline? := some 5500 }
  -- a Mathlib worker idles at 5.5 GB: that is its baseline, not a kill
  check r "watch: first idle sets the baseline"
    (watchDecide cfg { base with baseline? := none } == .setBaseline 5500)
  check r "watch: steady RSS at the baseline is kept" (watchDecide cfg base == .none)
  check r "watch: below baseline + growth is kept"
    (watchDecide cfg { base with rssMb := 5500 + 2048 } == .none)
  check r "watch: growth over baseline + growth respawns"
    (watchDecide cfg { base with rssMb := 7600 } == .kill 7600 5500)
  -- never during a request (the kernel check exports in the worker)
  check r "watch: no kill with a request in flight"
    (watchDecide cfg { base with rssMb := 9000, inFlight := true } == .none)
  check r "watch: no kill while elaborating"
    (watchDecide cfg { base with rssMb := 9000, idle := false } == .none)
  check r "watch: no baseline while elaborating"
    (watchDecide cfg { base with baseline? := none, idle := false } == .none)
  check r "watch: no kill within the grace after a spawn"
    (watchDecide cfg { base with rssMb := 9000, spawnedMs := 96000 } == .none)
  check r "watch: one respawn per minute"
    (watchDecide cfg { base with rssMb := 9000, lastKillMs? := some 50000 } == .none &&
     watchDecide cfg { base with rssMb := 9000, lastKillMs? := some 40000 } == .kill 9000 5500)
  -- hard cap: below the baseline it never applies; above it, it does
  check r "watch: hard cap under the growth limit"
    (watchLimit { cfg with hardMb := 6000 } 3000 == 5048 && watchLimit { cfg with hardMb := 4000 }
      3000 == 4000)
  check r "watch: a cap the baseline exceeds only allows growth (IDEIL_WORKER_MAX_RSS_MB=1500)"
    (watchLimit { cfg with hardMb := 1500 } 2080 == 4128 &&
     watchDecide { cfg with hardMb := 1500 } { base with rssMb := 2200, baseline? := some 2080 } ==
       .none)
  -- V's trace. `import Mathlib` idles at 5557 MB (baseline); the edit
  -- `sorry` → `exact?` elaborates to 7630 MB (library-search cache); the first idle poll after
  -- it re-measures instead of killing; growth while idle still kills, the hard cap still holds
  let replay (cfg : WatchCfg) (trace : List (Nat × Nat × Bool × Bool × Bool)) : List WatchAct :=
    Id.run do
    let mut b : Option Nat := none
    let mut ref : Option Nat := none
    let mut acts := #[]
    for (now, rss, idle, inFlight, worked) in trace do
      let a := watchDecide cfg { nowMs := now, rssMb := rss, idle, inFlight, spawnedMs := 0,
                                 baseline? := b, ref? := ref, worked }
      match a with
      | .setBaseline m => b := some m
      | .rebase m => ref := some m
      | _ => pure ()
      acts := acts.push a
    return acts.toList
  let vTrace := [(10000, 5557, true, false, false), (13000, 5557, true, false, false),
    (16000, 6400, false, false, false), (19000, 7630, false, false, false),
    (22000, 7630, true, false, true), (25000, 7630, true, false, false),
    (28000, 7626, true, false, false)]
  let acts := replay cfg vTrace
  check r "watch F-V: exact? growth 5557 -> 7630 MB is not killed"
    (acts == [.setBaseline 5557, .none, .none, .none, .rebase 7630, .none, .none]) s!"{repr acts}"
  check r "watch F-V: a request (code actions) that grew the worker rebases after it"
    (replay cfg [(10000, 5557, true, false, false), (13000, 7700, true, true, false),
      (16000, 7700, true, false, true), (19000, 7700, true, false, false)] ==
      [.setBaseline 5557, .none, .rebase 7700, .none])
  check r "watch F-V: growth while idle (no work) over the new reference still kills"
    ((replay cfg (vTrace ++ [(31000, 9800, true, false, false)])).getLast? ==
      some (.kill 9800 5557))
  check r "watch F-V: idle growth below reference + growth is kept"
    ((replay cfg (vTrace ++ [(31000, 9600, true, false, false)])).getLast? == some .none)
  check r "watch F-V: the hard cap still applies to the poll after work"
    (((replay { cfg with hardMb := 7000 } vTrace).take 5).getLast? == some (.kill 7630 5557))
  check r "watch F-V: work inside the grace or the gap rebases, never kills"
    (watchDecide cfg { base with rssMb := 9000, worked := true, spawnedMs := 96000 } ==
      .rebase 9000 &&
     watchDecide cfg { base with rssMb := 15000, worked := true, lastKillMs? := some 50000 } ==
       .rebase 15000)
  -- a worker that does not stop
  let hot : StuckRun := { polls := 2, cpuMs := 2400 }
  check r "stuck: 2 s of CPU over two polls, 5 s after an update"
    (stuckDecide cfg 10000 (some 4000) hot && !stuckDecide cfg 10000 (some 6000) hot &&
     !stuckDecide cfg 10000 (some 4000) { hot with polls := 1 } &&
     !stuckDecide cfg 10000 (some 4000) { hot with cpuMs := 1900 } &&
     !stuckDecide cfg 10000 none hot)
  -- polls, each with its wall time and its CPU time, long after the last update: the number of the
  -- poll after which the worker is replaced
  let fold (ps : List (StuckPoll × Nat × Nat)) : StuckRun :=
    ps.foldl (fun run (now, wall, cpu) => stuckStep cfg run now wall cpu) {}
  let found (ps : List (StuckPoll × Nat × Nat)) : Option Nat :=
    (List.range (ps.length + 1)).find? fun n =>
      stuckDecide cfg 100000 (some 4000) (fold (ps.take n))
  let quiet : StuckPoll := {}
  let busy : StuckPoll := { idle := false }
  let asked : StuckPoll := { inFlight := true }
  let update : StuckPoll := { updated := true }
  let computes (present past : Nat) : StuckPoll := { computing := { present, past } }
  check r "stuck: a deleted loop is found, after two whole polls that nothing explains"
    (found [(update, 3000, 3000), (quiet, 3000, 3000), (quiet, 3000, 3000)] == some 3 &&
     found [(busy, 3000, 3000), (quiet, 3000, 3000), (quiet, 3000, 1500), (quiet, 3000, 1500)] ==
       some 4 &&
     found [(asked, 3000, 3000), (quiet, 3000, 3000), (quiet, 3000, 3000), (quiet, 3000, 3000)] ==
       some 4) s!"{repr (fold [(update, 3000, 3000), (quiet, 3000, 3000), (quiet, 3000, 3000)])}"
  check r "stuck: the end of an elaboration, of a request or of a solid is no loop"
    ([busy, asked, computes 1 0].all fun work =>
      found [(work, 3000, 3000), (work, 3000, 3000), (quiet, 3000, 2900), (quiet, 3000, 300),
        (quiet, 3000, 20)] == none)
  check r "stuck: a solid of the present text computes for a long time, and nothing is replaced"
    (found (List.replicate 40 (computes 1 0, 3000, 3000)) == none &&
     found (List.replicate 40 (computes 2 0, 3000, 6000) ++ [(computes 1 0, 3000, 5000)] ++
       List.replicate 40 (computes 1 0, 3000, 3000)) == none)
  check r "stuck: a solid of a command that is gone is found, also beside one of the present text"
    (found [(update, 3000, 3000), (computes 0 1, 3000, 3000), (computes 0 1, 3000, 3000)] ==
       some 3 &&
     found [(update, 3000, 3000), (computes 2 1, 3000, 3000), (computes 2 1, 3000, 3000)] ==
       some 3)
  check r "stuck: such a solid that ends by itself is no loop"
    (found [(update, 3000, 3000), (computes 0 1, 3000, 1900), (quiet, 3000, 1900),
        (quiet, 3000, 300), (quiet, 3000, 20)] == none &&
     found [(update, 3000, 3000), (computes 1 1, 3000, 1900), (computes 1 0, 3000, 3000),
        (quiet, 3000, 1900), (quiet, 3000, 300)] == none)
  check r "stuck: a loop is found when the solids beside it have ended"
    (found [(computes 1 0, 3000, 6000), (quiet, 3000, 4000), (quiet, 3000, 3000),
      (quiet, 3000, 3000)] == some 4)
  -- the run adds CPU time: a loop that gets 30 % of a core on a saturated machine
  -- (measured: 72 busy processes on 24 cores) reaches 2 s of CPU after seven 1 s polls
  let starved := List.replicate 7 (quiet, 1000, 300)
  check r "stuck: a loop starved to 30 % of a core is still found"
    (fold starved == { polls := 7, cpuMs := 2100 } && found starved == some 7)
  check r "stuck: an idle worker on a busy machine never adds up"
    (fold (List.replicate 600 (quiet, 3000, 20)) == {} &&
     -- a short burst (a push, a GC) then quiet ends the run
     fold [(quiet, 1000, 900), (quiet, 1000, 10)] == {} &&
     -- busy, a request in flight, an update or a new worker (wall 0) end it too
     [busy, asked, update].all (fun work =>
       fold [(quiet, 1000, 900), (work, 1000, 900)] == { last := work }) &&
     fold [(quiet, 1000, 900), (quiet, 0, 0)] == {})
  check r "ps: CPU times parse to milliseconds"
    (parseCpuTime "0:01.23" == some 1230 && parseCpuTime " 12:00.5\n" == some 720500 &&
     parseCpuTime "1:02:03.45" == some 3723450 && parseCpuTime "1-00:00:00" == some 86400000)

/-- The checks of the code actions. -/
def codeActionTests (r : IO.Ref Result) : IO Unit := do
  let text := "abcdef\nghijkl\n".toFileMap
  let uri : Lsp.DocumentUri := "file:///x/A.lean"
  let lr (l c l' c' : Nat) : Lsp.Range := ⟨⟨l, c⟩, ⟨l', c'⟩⟩
  let te (l c l' c' : Nat) (t : String) : Lsp.TextEdit := { range := lr l c l' c', newText := t }
  let docEdit (u : Lsp.DocumentUri) (es : Array Lsp.TextEdit) : Lsp.DocumentChange :=
    .edit { textDocument := { uri := u, version? := none }, edits := es }
  let ca (es : Array Lsp.DocumentChange) : Lsp.CodeAction :=
    { title := "t", kind? := some "quickfix", edit? := some { documentChanges? := some es } }
  -- sort: ascending input comes out descending
  let n := normalise uri text (ca #[docEdit uri #[te 0 1 0 2 "X", te 1 0 1 1 "Y"]])
  check r "normalise: edits are sorted from the end of the file"
      (n.edits.map (·.range.start) == #[⟨1, 0⟩, ⟨0, 1⟩] &&
    n.unavailable?.isNone)
    (toString (repr n))
  -- `changes?` map counts too
  let viaMap : Lsp.CodeAction :=
    { title := "m",
      edit? := some { changes? := some (Std.TreeMap.empty.insert uri #[te 0 0 0 1 "Z"]) } }
  check r "normalise: edits are read from the changes map"
    ((normalise uri text viaMap).edits == #[{ range := rg 0 0 0 1, newText := "Z" }])
  -- overlap
  let o := normalise uri text (ca #[docEdit uri #[te 0 1 0 4 "X", te 0 2 0 5 "Y"]])
  check r "normalise: overlapping edits make the action unavailable"
      (o.unavailable? == some "overlapping edits" && o.edits.isEmpty)
    (toString (repr o))
  -- other URI
  let u := normalise uri text
    (ca #[docEdit uri #[te 0 1 0 2 "X"], docEdit "file:///x/B.lean" #[te 0 0 0 0 "Y"]])
  check r "normalise: an edit of another file makes the action unavailable"
      (u.unavailable? == some "edits another file") (toString (repr u))
  -- empty
  let e := normalise uri text { title := "e", edit? := some (∅ : Lsp.WorkspaceEdit) }
  check r "normalise: an action without edits is unavailable"
      (e.unavailable? == some "no edits" && e.edits.isEmpty)
    (toString (repr e))
  check r "normalise: the preferred mark is kept"
    (normalise uri text { title := "p", isPreferred? := some true }).isPreferred
  -- unused variable
  let d : Diagnostic :=
    { range := rg 1 2 1 3, severity := .warning, message := "unused", tag? := some .unusedVariable }
  let uv := unusedVariableActionsOf text #[d] (rg 1 2 1 2)
  check r "unusedVariable: title and edit"
    (uv.map (·.title) == #["Prefix unused variable `i` with `_`"] &&
     uv.map (·.edits) == #[#[{ range := rg 1 2 1 2, newText := "_" }]]) (toString (repr uv))
  check r "unusedVariable: outside the range"
    (unusedVariableActionsOf text #[d] (rg 0 0 0 0)).isEmpty
  -- JSON
  let ed : TextEdit := { range := rg 1 2 1 8, newText := "exact h" }
  let a : CodeAction := { title := "Try this: exact h", kind? := some "quickfix" }
  let a := { a with isPreferred := true, edits := #[ed], unavailable? := some "x" }
  check r "CodeAction JSON round trip" (roundTrip a) (toJson a).compress
  check r "Protocol: codeActionsAt request round trip"
    (roundTrip (Ideil.Engine.Protocol.Req.codeActionsAt (rg 1 2 1 2)))
  check r "Protocol: codeActions response round trip"
    (roundTrip (Ideil.Engine.Protocol.Resp.codeActions #[a, { a with unavailable? := none }]))
  -- bridge: the UI mirror, the external engine's answer
  let u := Ideil.UI.EngineBridge.uiCodeActionOf a
  check r "uiCodeActionOf: every field of the action is copied"
      (u.title == a.title && u.kind? == a.kind? &&
    u.isPreferred &&
    u.unavailable? == some "x" && u.edits.map
      (fun e => (e.start.line, e.start.col, e.stop.col, e.newText)) == #[(1, 2, 8, "exact h")])
  let req : Ideil.UI.NavRequest :=
    { id := 4, kind := .codeActions 3, pos := ⟨3, 0⟩, path := "a.lean" }
  let empty : Ideil.UI.EngineUpdate := { codeActions := some (4, #[]) }
  let ua := Ideil.UI.EngineBridge.unavailableUpdate req empty "Code actions: no"
  check r "unavailable: the engine's message and the empty answer"
    (ua.message == some "Code actions: no" && ua.codeActions.map (·.1) == some 4 &&
     (ua.codeActions.map (·.2.isEmpty)).getD false)
  check r "unavailable: no message for the automatic request"
    (Ideil.UI.EngineBridge.unavailableUpdate { req with auto := true } empty "x").message.isNone
  check r "NavKind.codeActions: the request tag is 7" ((Ideil.UI.NavKind.codeActions 3).tag == 7)

open Ideil.Engine in
/-- `Try exact? here` on the embedded engine: listed for the whole line (no
search), run for the empty range on the `sorry`; `runAt?` survives the worker's JSON. -/
def sorryActionTests (r : IO.Ref Result) : IO Unit := do
  let ca : CodeAction :=
    { title := tryExactTitle, kind? := some "quickfix", runAt? := some ⟨0, 44⟩ }
  check r "F-V: CodeAction with runAt? JSON round trip"
    ((fromJson? (toJson ca) : Except String CodeAction).toOption == some ca)
  check r "F-V: CodeAction without runAt? has no runAt? key and round-trips"
    (((toJson ({ title := "x" } : CodeAction)).getObjVal? "runAt?" |>.toOption).isNone &&
      ((fromJson? (toJson ({ title := "x" } : CodeAction)) : Except String CodeAction).toOption ==
      some { title := "x" }))
  let eng ← Embedded.create (← LeanTests.Support.permit .engine) 5000
  let text := "theorem t (a b : Nat) : a + b = b + a := by sorry\n"
  eng.openDoc "/tmp/ideil-fv-sorry.lean" text
  -- (a wait that ended at its limit fails every check after it)
  let idle ← eng.waitIdle 60000
  let line ← eng.codeActionsAt ⟨⟨0, 0⟩, ⟨0, 49⟩⟩
  check r "F-V: the whole line lists Try exact? here (runAt? the sorry, no edit)"
    (idle && line.any fun c => c.title == tryExactTitle && c.runAt? == some ⟨0, 44⟩ &&
      c.edits.isEmpty && c.unavailable?.isNone) s!"{repr line}"
  check r "F-V: the line request runs no search (no Try this)"
    (idle && !line.any (·.title.startsWith "Try this")) ""
  let pt ← eng.codeActionsAt ⟨⟨0, 46⟩, ⟨0, 46⟩⟩
  check r "F-V: the empty range on the sorry runs exact? (Try this replaces sorry)"
    (idle && pt.any fun c => c.title == "Try this: exact Nat.add_comm a b" &&
      c.edits == #[{ range := ⟨⟨0, 44⟩, ⟨0, 49⟩⟩, newText := "exact Nat.add_comm a b" }])
        s!"{repr pt}"
  let off ← eng.codeActionsAt ⟨⟨0, 3⟩, ⟨0, 3⟩⟩
  check r "F-V: off the sorry nothing runs" (idle && !off.any (·.title.startsWith "Try"))
    s!"{repr off}"
  -- an unknown identifier: no import suggestion (it needs the language server's module index,
  -- which this engine does not have; the manual's engine table says so)
  eng.update 1 "def u : Nat := Nat.sucq 1\n"
  let idle2 ← eng.waitIdle 60000
  let ds ← eng.diagnostics
  let ua ← eng.codeActionsAt ⟨⟨0, 15⟩, ⟨0, 23⟩⟩
  check r "an unknown identifier: an error, and no code action for it"
    (idle2 && ds.any (fun d => d.severity == .error) && ua.isEmpty) s!"{repr ds} {repr ua}"
  eng.shutdown

open Ideil.Engine in
/-- Goals printed for the pane's width: every hypothesis line, after its `     <names> : ` lead,
and every target line, after `     ⊢ `, fits the width asked for, so the infoview never wraps a
printed line again. -/
def goalWidthTests (r : IO.Ref Result) : IO Unit := do
  let eng ← Embedded.create (← LeanTests.Support.permit .engine) 5000
  -- a list literal: Lean's formatter breaks it at the commas within the width
  let l := s!"[{", ".intercalate ((List.range 30).map toString)}]"
  let text := s!"theorem t (this : {l}.length = 30) (h2 : {l}.length = 30) : {l}.length = 30 := \
    by\n  exact this\n"
  eng.openDoc "/tmp/ideil-width.lean" text
  -- (a wait that ended at its limit fails the checks after it)
  let idle ← eng.waitIdle 60000
  for w in [40, 60] do
    match ← eng.goalsStructuredAt ⟨1, 2⟩ w with
    | none => check r s!"goals at width {w}" false "no goals"
    | some gs =>
      let fits := gs.goals.all fun g =>
        (g.hyps.all fun h =>
          let lead := (" ".intercalate h.names.toList).length + 8
          (h.type.splitOn "\n").all (lead + ·.length ≤ w)) &&
        (g.type.splitOn "\n").all (7 + ·.length ≤ w)
      let broken := gs.goals.any fun g => g.hyps.any fun h => (h.type.splitOn "\n").length > 1
      check r s!"goals for a {w}-column pane fit it after their leads"
        (idle && fits && broken && !gs.goals.isEmpty) s!"{repr gs.goals}"
  eng.shutdown

open Ideil.Engine in
/-- A proof whose tactic is `rfl` when a marker follows it in the file and `sorry` when none does
(`marker`), as a stale tactic result would hide: the theorem uses `sorry` exactly when the marker is
missing. -/
def sorryFallbackText (marker : Bool) : String :=
  "import Lean\nopen Lean Elab Tactic\ntheorem foo : 1 = 1 := by\n  run_tac do\n" ++
    "    if ((← getFileMap).source.splitOn (\"MAR\" ++ \"KER\")).length > 1 then\n" ++
    "      evalTactic (← `(tactic| rfl))\n    else\n      evalTactic (← `(tactic| sorry))\n" ++
    (if marker then "-- MARKER\n" else "-- none\n")

open Ideil.Engine in
/-- The re-check of a text judges a fresh elaboration of exactly that text (`Engine.verify`), never
the engine's incremental run of it: the file is opened with the marker, and the text without it is
handed as an update, whose incremental run keeps the proof's earlier result (no `sorry`). The
re-check of that text finds the `sorry` (con-leche declines), and from then on the engine's
diagnostics of that text are the fresh elaboration's (the `sorry` warning). The audit of that text
(`auditDecls (some text)`) is of a fresh elaboration too. A refresh (`Engine.refresh`) elaborates
its text afresh at once. -/
def freshCheck (check : LeanTests.Support.Check) : IO Unit := do
  let eng ← Embedded.create (← LeanTests.Support.permit .engine) 60000
  let path := "/tmp/ideil-fresh-check.lean"
  let warnings (ds : Array Diagnostic) := (ds.filter (·.severity == .warning)).size
  eng.openDoc path (sorryFallbackText true)
  -- (a wait that ended at its limit fails every check after it)
  let idle0 ← eng.waitIdle 60000
  eng.update 1 (sorryFallbackText false)
  let idle1 ← eng.waitIdle 60000
  let w1 := warnings (← eng.diagnostics)
  let v ← eng.verify (sorryFallbackText false) .conLeche 60000
  let w2 := warnings (← eng.diagnostics)
  check "fresh check: the incremental run of the edited text keeps the proof's earlier result"
    (idle0 && idle1 && w1 == 0) s!"{w1}"
  check "fresh check: the re-check of that text judges a fresh elaboration of it, which uses \
      sorry: never an acceptance"
    (v.any fun v => v.outcome == .declined) s!"{repr (v.map fun v => (v.outcome, v.reason))}"
  check "fresh check: … and the engine's diagnostics of that text are then the fresh \
      elaboration's" (w2 == 1) s!"{w2}"
  let a ← eng.auditDecls (some (sorryFallbackText false))
  check "fresh check: the audit of that text lists the theorem with its sorry"
    (a.any fun ds => ds.1.any fun d => d.name == `foo && d.hasSorry) s!"{repr a}"
  eng.openDoc path (sorryFallbackText true)
  let idle3 ← eng.waitIdle 60000
  eng.refresh 1 (sorryFallbackText false)
  let idle4 ← eng.waitIdle 60000
  let w4 := warnings (← eng.diagnostics)
  check "fresh check: a refresh elaborates its text afresh" (idle3 && idle4 && w4 == 1) s!"{w4}"
  eng.shutdown

/-- `freshCheck`, in a process of its own. -/
def freshCheckTests (r : IO.Ref Result) : IO Unit :=
  LeanTests.Support.runParts decl_name% (check r · · ·) [("fresh check", freshCheck)]

open Ideil.Engine in
/-- A re-check that a later one supersedes gives an error that says so, never an acceptance: the
first text sleeps in a command, and the second re-check is asked for while the first elaborates. -/
def supersededCheckTests (r : IO.Ref Result) : IO Unit := do
  let eng ← Embedded.create (← LeanTests.Support.permit .engine) 60000
  let slow := "import Lean\nopen Lean\nrun_cmd do\n  IO.sleep 3000\ntheorem t : True := trivial\n"
  let quick := "theorem t : True := trivial\n"
  eng.openDoc "/tmp/ideil-superseded-check.lean" quick
  let idle ← eng.waitIdle 60000
  let first ← IO.asTask (prio := .dedicated) (eng.verify slow .conLeche 60000)
  -- (the first re-check's elaboration sleeps for 3 s: the second is asked for meanwhile)
  IO.sleep 500
  let second ← eng.verify quick .conLeche 60000
  let first ← IO.ofExcept (← IO.wait first)
  check r "fresh check: a re-check that a later one superseded is an error that says so"
    (idle && first.any fun v => v.outcome == .error && v.reason == Embedded.supersededReason)
    s!"{repr (first.map fun v => (v.outcome, v.reason))}"
  check r "fresh check: … and the later re-check decides"
    (second.any (·.outcome == .accepted)) s!"{repr (second.map fun v => (v.outcome, v.reason))}"
  eng.shutdown

/-- A file whose command reads the whole file and fails unless a marker follows it, then a
theorem; `marker` ends it with the marker (Lean accepts it) or without (Lean reports the command's
error). -/
def markerText (marker : Bool) : String :=
  "import Lean\nopen Lean\nrun_cmd do\n" ++
    "  unless ((← getFileMap).source.splitOn (\"MAR\" ++ \"KER\")).length > 1 do\n" ++
    "    throwError \"no marker\"\ntheorem t : True := trivial\n" ++
    (if marker then "-- MARKER\n" else "-- none\n")

open Ideil.Engine in
/-- The errors the embedded engine reports for its current version once it is idle, after
`steps` (each call queued at once, so the later ones wait behind the first's import). -/
def queuedErrors (eng : Engine) (steps : IO Unit) : IO (Bool × Nat) := do
  steps
  let idle ← eng.waitIdle 60000
  let ds ← eng.diagnostics
  return (idle, (ds.filter (·.severity == .error)).size)

/-- `runParts` gives every check of a part to the unit, also one that fails. A part whose process
ends before its last check is a failed check. -/
def partsTests (r : IO.Ref Result) : IO Unit := do
  let said ← IO.mkRef #[]
  LeanTests.Support.runParts decl_name% (fun n ok detail => said.modify (·.push (n, ok, detail))) [
    ("whole", fun check => do
      check "one" true ""
      check "two" false "a line\nand “another”"),
    ("cut", fun check => do
      check "three" true ""
      -- (it leaves no folder behind)
      LeanTests.Support.removeScratch
      IO.Process.exit 3)]
  let ended := "its process gives each check, and ends after the last one"
  let said ← said.get
  check r "parts: the checks of a part reach the unit, and a part that ends early is a failed check"
    (said == #[("one", true, ""), ("two", false, "a line\nand “another”"),
      (s!"partsTests, whole: {ended}", true, "2 checks, exit code 0"), ("three", true, ""),
      (s!"partsTests, cut: {ended}", false, "1 checks, exit code 3")]) s!"{said}"

open Ideil.Engine in
/-- The check `name` of the unit `unit`: `round` finds nothing wrong in six rounds, whose numbers it
gets. They run in processes of `each` rounds (`LeanTests.Support.runParts`), with an embedded engine
for each process. -/
def sixRounds (unit : Name) (r : IO.Ref Result) (each : Nat) (name : String)
    (round : Engine → Nat → IO (Array String)) : IO Unit :=
  LeanTests.Support.runParts unit (check r · · ·) <| (List.range (6 / each)).map fun k =>
    let rounds := s!"rounds {k * each} to {(k + 1) * each - 1}"
    (rounds, fun check => do
      let eng ← Embedded.create (← LeanTests.Support.permit .engine) 60000
      let mut bad : Array String := #[]
      for i in [k * each:(k + 1) * each] do
        bad := bad ++ (← round eng i).map (s!"round {i}: {·}")
      check s!"{name} ({rounds})" bad.isEmpty s!"{bad}"
      eng.shutdown)

open Ideil.Engine in
/-- An update queued behind an import, then an open of another file: the other file's run starts
from a new processor and takes nothing from the queued update's text. `B` (no marker) must report
its command's error in each round, whatever the moment of the update during the import. -/
def queuedSwitchTests (r : IO.Ref Result) : IO Unit :=
  sixRounds decl_name% r 2 "queued runs: an open of another file behind an update queued during \
      an import takes nothing from the update's text" fun eng i => do
    let a := "/tmp/ideil-queued-a.lean"
    let (idle, errs) ← queuedErrors eng do
      eng.openDoc a (markerText true)
      IO.sleep (i * 20).toUInt32
      eng.update 1 (markerText true ++ "-- x\n")
      eng.openDoc "/tmp/ideil-queued-b.lean" (markerText false)
    return if !idle || errs != 1 then #[s!"idle {idle}, {errs} errors"] else #[]

open Ideil.Engine in
/-- Two updates queued behind an import, then a restart: the restart's run starts from a new
processor and takes nothing from the queued updates' texts. The last text (no marker) must report
its command's error in each round. -/
def queuedRestartTests (r : IO.Ref Result) : IO Unit :=
  sixRounds decl_name% r 2 "queued runs: a restart behind two updates queued during an import \
      takes nothing from their texts" fun eng i => do
    let (idle, errs) ← queuedErrors eng do
      eng.openDoc "/tmp/ideil-queued-restart.lean" (markerText true)
      IO.sleep (i * 20).toUInt32
      eng.update 1 (markerText true ++ "-- x\n")
      eng.update 2 (markerText false)
      eng.restart
    return if !idle || errs != 1 then #[s!"idle {idle}, {errs} errors"] else #[]

open Ideil.Engine in
/-- Imports in one process run one at a time: a tab switch (`openDoc`) while the previous
document still imports starts its own import only after that one ended. Lean's initializer flag
is process-global and `importModules` clears it when it ends, so an overlapping import failed
with "`enableInitializersExecution` must be run before calling `importModules`". -/
def importSerialTests (r : IO.Ref Result) : IO Unit :=
  sixRounds decl_name% r 3 "a tab switch during an import: the next file imports cleanly"
    fun eng i => do
      -- the slow import first, then the switch while it runs (a sleep from 0 to 250 ms)
      eng.openDoc "/tmp/ideil-import-a.lean" "import Lean\ndef x : Nat := 1\n"
      IO.sleep (i * 50).toUInt32
      eng.openDoc "/tmp/ideil-import-b.lean" "def b : Nat := 1\n"
      let _ ← eng.waitIdle 60000
      return ((← eng.diagnostics).filter (·.severity == .error)).map (·.message)

open Ideil.Engine in
/-- The same for two engines of one process. A restart by hand and a switch to a file of another
project close an engine, whose import goes on, and create the next one, whose import has to wait.
An engine that is closed while it waits imports nothing. The import that goes on waits in the
initializer of its module, which runs one time in a process. -/
def importTurnTests (r : IO.Ref Result) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let file := tmp / "Client.lean"
  let start (text : String) : IO Engine := do
    let eng ← Embedded.create (← LeanTests.Support.permit .engine) 60000 (searchPath := #[tmp])
    eng.openDoc file text
    return eng
  IO.FS.writeFile (tmp / "Gate.lean") ("initialize\n" ++ LeanTests.FreshImports.gate tmp)
  let out ← IO.Process.output {
    cmd := ((← Lean.findSysroot) / "bin" / "lean").toString
    args := #["-o", "Gate.olean", "Gate.lean"]
    cwd := some tmp }
  let text := "import Gate\n#eval 6 * 7\n"
  let first ← start text
  LeanTests.Support.waitUntil (tmp / "at").pathExists 60000
  let held ← Embedded.importCount.get
  first.shutdown
  for _ in [0:3] do (← start text).shutdown
  let last ← start text
  -- (the time in which an import that does not wait would start)
  IO.sleep 1000
  let waits := (← Embedded.importCount.get) == held && (← last.status).busy
  IO.FS.writeFile (tmp / "open") ""
  let _ ← last.waitIdle 60000
  let ms := (← last.diagnostics).map (·.message.trimAscii.toString)
  check r "an engine is closed during its import: the import of the next engine waits for its end"
    (out.exitCode == 0 && (← (tmp / "at").pathExists) && waits && ms == #["42"])
    s!"{out.stderr} {waits} {ms}"
  check r "an engine is closed while it waits for the import of another one: it imports nothing"
    ((← Embedded.importCount.get) == held + 1) s!"{held} {← Embedded.importCount.get}"
  last.shutdown
  Lean.initSearchPath (← Lean.findSysroot)

open Ideil.Engine Ideil.UI in
/-- The same in the editor. It makes the next engine by itself at the first file of a project that
has no `lake-manifest.json`: Lake writes the manifest when it is asked about the file, and the
settings of the project are others then. The import of the first engine waits in the initializer of
its module. -/
def newProjectTests (r : IO.Ref Result) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let root := (← IO.FS.realPath tmp) / "p"
  let file := root / "Client.lean"
  LeanTests.DocumentIdentity.project root #[("Door", false)]
    #[("Door.lean", "initialize\n" ++ LeanTests.FreshImports.gate root),
      ("Client.lean", "import Door\n#eval 6 * 7\n")]
  LeanTests.FreshImports.build root #["Door"]
  IO.FS.removeFile (root / "lake-manifest.json")
  let s : Ideil.UI.State :=
    { docs := #[← LeanTests.KeptEngines.load file], cols := 120, rows := 30, tree := { root } }
  let br ← EngineBridge.new { kind := .embedded, checker := .off } file
  let hk := EngineBridge.hooks br
  let seen ← IO.mkRef {}
  let pollUntil (cond : IO Bool) : IO Unit := LeanTests.Support.waitUntil (limitMs := 60000) do
    LeanTests.KeptEngines.pollN hk br s 1 seen
    cond
  try
    hk.onOpen s
    pollUntil (root / "at").pathExists
    let held ← Embedded.importCount.get
    -- (the first operation of the editor makes the first engine, and the next one the second)
    pollUntil (return (← br.sh.opEpoch.get) ≥ 2)
    -- (the time in which an import that does not wait would start)
    IO.sleep 1000
    let some eng ← br.sh.engine.get | throw (IO.userError "the file has no engine")
    let waits := (← Embedded.importCount.get) == held && (← eng.status).busy
    IO.FS.writeFile (root / "open") ""
    pollUntil (return !(← eng.status).busy)
    let ms := (← eng.diagnostics).map (·.message.trimAscii.toString)
    check r "the first file of a project without a manifest: the import of its second engine waits \
        for the end of the first one"
      ((← br.sh.opEpoch.get) ≥ 2 && waits && ms == #["interp: 42"]) s!"{waits} {ms}"
  finally
    IO.FS.writeFile (root / "open") ""
    hk.onQuit
    Lean.initSearchPath (← Lean.findSysroot)

open Ideil.Engine in
/-- `Engine.evalScratch` on the embedded engine: the file's definitions are in scope,
`#check` prints the signature, an unknown identifier is an error positioned in the scratch text,
the header state serves an empty file, and the external engine's default answers `#[]`.

Each evaluation is asked at once after the document changes, so it waits for the file to finish
elaborating (`evalScratch` waits up to two goal timeouts before it answers `scratchNotReadyMsg`).
The goal timeout is a minute, not the app's 5 s: the first elaboration of a fresh engine took more
than two 5 s timeouts when other gates loaded the machine, and the check then measured the load. -/
def scratchTests (r : IO.Ref Result) : IO Unit := do
  let eng ← Embedded.create (← LeanTests.Support.permit .engine) 60000
  eng.openDoc "/tmp/ideil-scratchpad.lean" "def two := 2\n"
  let ds ← eng.evalScratch "#eval two + two\n#check Nat.add_comm\n#eval foo"
  check r "evalScratch: #eval two + two is 4 at 0:0" (ds.any fun d => d.severity == .info &&
    d.message.trimAscii == "4" && d.range.start == ⟨0, 0⟩) s!"{repr ds}"
  check r "evalScratch: #check Nat.add_comm on line 1" (ds.any fun d => d.severity == .info &&
    d.message.startsWith "Nat.add_comm" && d.range.start.line == 1) s!"{repr ds}"
  check r "evalScratch: unknown identifier is an error on line 2"
    (ds.any fun d => d.severity == .error && d.range.start == ⟨2, 6⟩ &&
    (d.message.splitOn "foo").length > 1) s!"{repr ds}"
  check r "evalScratch: sorted by position" (ds.size == 3 && ds[0]!.range.start.line == 0 &&
    ds[2]!.range.start.line == 2) ""
  eng.update 1 ""
  let ds2 ← eng.evalScratch "#eval 1 + 1"
  check r "evalScratch on an empty file: the header state"
    (ds2.any fun d => d.message.trimAscii == "2") s!"{repr ds2}"
  check r "evalScratch: no message → #[]" ((← eng.evalScratch "def x := 1").isEmpty) ""
  eng.shutdown
  let ext : Engine := {
    openDoc := (fun _ _ => pure ())
    update := (fun _ _ => pure ())
    status := pure default
    diagnostics := pure #[]
    goalsAt := (fun _ => pure none)
    waitIdle := (fun _ => pure true)
    restart := pure ()
    shutdown := pure () }
  check r "Engine.evalScratch: the default engine returns no messages"
      ((← ext.evalScratch "#eval 1").isEmpty) ""
  check r "scratchError: the message is an error at the start of the file"
      ((scratchError "m").severity == .error &&
    (scratchError "m").range.start == ⟨0, 0⟩ &&
    (scratchTimeoutMsg 3000).startsWith "scratch evaluation did not finish in 3000 ms") ""

open Ideil.Engine in
/-- A message longer than the parent's line cap (16 MiB) does not lose the file's diagnostics:
through the supervised engine, an `#eval` whose output is 17.5 MB, then an edit that adds a type
error. The info message comes cut with the marker that says how much is not shown, the type error
is there after the edit, and a scratch answer of that size arrives cut too. A process of the
document that writes 20 MB to its standard output does not reach the protocol; when it does (a test
fault), the file says that a report was lost. The cut and the cap themselves (`Worker.cutText`,
`Worker.capMessages`) on small sizes. -/
def bigMessageTests (r : IO.Ref Result) : IO Unit := do
  check r "cutText: a text that fits is unchanged; a longer one cut at a character boundary"
    (Worker.cutText "abc" 3 == "abc" &&
      (Worker.cutText "ab€cd" 4).startsWith "ab\n… [5 more bytes" &&
      (Worker.cutText (String.ofList (List.replicate 10 'x')) 4).endsWith "10 in all]") ""
  let big : Diagnostic := { range := default, severity := .info,
                            message := String.ofList (List.replicate (Worker.msgMaxBytes + 9) 'a') }
  let capped := Worker.capMessages (Array.replicate 20 big)
  let total := capped.foldl (fun n d => n + d.message.utf8ByteSize) 0
  check r "capMessages: each message at most its cap, the push at most a few MiB"
    (capped.size == 20 && capped.all (·.message.utf8ByteSize ≤ Worker.msgMaxBytes + 120) &&
      total ≤ Worker.pushMaxBytes + Worker.msgMaxBytes + 20 * 400 &&
      (capped.back?.any (·.message.utf8ByteSize ≤ Worker.msgTailBytes + 120))) s!"{total}"
  -- the order of one push: a parent that reads a finished check already has its diagnostics
  let lines ← LeanTests.Support.withTempDir fun dir => do
    let f := dir / "push"
    let out ← Ideil.Rt.IO.Fd.openWrite f.toString
    let o : Worker.Out := {
      out, lock := ← Std.Mutex.new (), seq := ← IO.mkRef 3, sentStatus := ← IO.mkRef none
      sentDiags := ← IO.mkRef none, lastDiagMs := ← IO.mkRef 0, exit := fun _ => pure () }
    Worker.pushState o { LeanTests.DocumentPool.nullEngine with diagnostics := pure #[big] } false
    out.close
    return (← IO.FS.lines f).map (Protocol.decodeLine (α := Protocol.Msg) ·)
  check r "one push sends the diagnostics before the status of the finished check"
    (match lines with
      | #[.ok (.notify (.diagnostics 3 ds)), .ok (.notify (.status 3 st))] =>
        ds.size == 1 && st.finished == some 0
      | _ => false) s!"{lines.size} lines"
  let exe? ← try some <$> Supervised.findWorker catch _ => pure none
  let some exe := exe? | check r "big message: ideil-engine worker found" false ""; return
  let eng ← Supervised.create exe ({} : Worker.Args).toList 60000
    (gate := LeanTests.Support.permit .engine)
  let text := "#eval \"\".pushn 'a' 17500000\n"
  eng.openDoc "/tmp/ideil-trust-big.lean" text
  let _ ← eng.waitIdle 120000
  let ds ← eng.diagnostics
  check r "a 17.5 MB #eval output arrives as a message cut with its marker"
    (ds.any fun d => d.severity == .info &&
      (d.message.splitOn "more bytes of this message not shown").length == 2 &&
      d.message.utf8ByteSize < 2 * Worker.msgMaxBytes) s!"{ds.size} {repr (ds.map (·.severity))}"
  eng.update 1 (text ++ "example : Nat := \"x\"\n")
  let _ ← eng.waitIdle 120000
  let ds2 ← eng.diagnostics
  check r "an error added after it is shown (the push is not lost)"
    (ds2.any fun d => d.severity == .error && d.range.start.line == 1)
    s!"{repr (ds2.map (·.range))}"
  let sc ← eng.evalScratch "#eval \"\".pushn 'b' 17500000"
  check r "a scratch answer of that size arrives, cut with its marker"
    (sc.any fun d => (d.message.splitOn "more bytes of this message not shown").length == 2)
    s!"{repr (sc.map (·.message.length))}"
  eng.shutdown
  -- a child of the `#eval` that writes 20 MB without a line break to its standard output, after an
  -- error in the document. The worker keeps the protocol away from the child, so the document's
  -- messages stay, and none is lost
  let flood := "example : Nat := \"x\"\ndef flood : IO Unit := do\n  let c ← IO.Process.spawn { \
    cmd := \"/bin/sh\", args := #[\"-c\", \"head -c 20000000 /dev/zero | tr '\\\\000' a\"], \
    stdout := .inherit }\n  discard c.wait\n\n#eval flood\n"
  let eng2 ← Supervised.create exe ({} : Worker.Args).toList 60000
    (gate := LeanTests.Support.permit .engine)
  eng2.openDoc "/tmp/ideil-flood.lean" flood
  let idle ← eng2.waitIdle 120000
  let st2 ← eng2.status
  let ds3 ← eng2.diagnostics
  check r "a child that writes 20 MB: the document's error is shown, and no report is lost"
    (idle && !st2.busy && ds3.size == 1 && ds3.all fun d =>
      d.severity == .error && d.range.start.line == 0 && d != Supervised.lostMessagesDiag)
    s!"idle={idle} busy={st2.busy} {repr (ds3.map (·.message.length))}"
  eng2.shutdown
  -- the same with the protocol on fd 1 (a test fault, in the engine program's test build): the
  -- report that the long line swallowed is lost, the file says so, and the status is not left busy
  let hooked := ((System.FilePath.mk exe).parent.getD ".") / "ideil-engine-hooks"
  unless ← hooked.pathExists do
    check r "big message: ideil-engine-hooks built (lake build ideil-engine-hooks)" false; return
  let eng3 ← Supervised.create hooked.toString ({} : Worker.Args).toList 60000
    (gate := LeanTests.Support.permit .engine) (env := #[("IDEIL_FAULT", some "worker-keep-stdio")])
  eng3.openDoc "/tmp/ideil-flood-kept.lean" flood
  -- no `waitIdle`: its answer may be the message the long line swallows
  let mut st4 ← eng3.status
  let mut ds4 ← eng3.diagnostics
  for _ in [0:900] do
    if ds4 == #[Supervised.lostMessagesDiag] && !st4.busy then break
    IO.sleep 100
    st4 ← eng3.status
    ds4 ← eng3.diagnostics
  check r "a line over the cap: the file shows the lost report and the status is not busy"
    (ds4 == #[Supervised.lostMessagesDiag] && !st4.busy) s!"busy={st4.busy} {ds4.size}"
  eng3.shutdown
  check r "the diagnostic shown when a report was lost all the same says so"
    (Supervised.lostMessagesDiag.severity == .error &&
      Supervised.lostMessagesDiag.message.startsWith "The engine's report for this file was larger \
        than 16 MiB") ""

open Ideil.Engine in
/-- a worker that never says `hello` (here: `ideil-engine-hooks` with
`IDEIL_FAULT=worker-hang-hello`)
is reported as not responding: the label tag, the note once; a normal worker is not. -/
def helloTests (r : IO.Ref Result) : IO Unit := do
  let tag := Supervised.noAnswerTag
  check r "stalled while the engine is created"
    (Ideil.UI.EngineBridge.supervisedStalled .supervised none true)
  check r "stalled by the worker's label"
    (Ideil.UI.EngineBridge.supervisedStalled .supervised (some s!"supervised (pid 1){tag}") false)
  check r "supervision: an engine that is not stalled is not reported stalled"
      (!Ideil.UI.EngineBridge.supervisedStalled .supervised
    (some "supervised (pid 1)") false &&
    !Ideil.UI.EngineBridge.supervisedStalled .embedded none true)
  let exe? ← try some <$> Supervised.findWorker catch _ => pure none
  let some exe := exe? | check r "hello: ideil-engine worker found" false; return
  -- the worker that hangs is the engine program's test build: the product honours no fault
  let hooked := ((System.FilePath.mk exe).parent.getD ".") / "ideil-engine-hooks"
  unless ← hooked.pathExists do
    check r "ideil-engine-hooks built (lake build ideil-engine-hooks)" false; return
  let args := ({} : Worker.Args).toList
  -- The normal worker first, the hung one's fresh status right after its
  -- creation, then poll for the report (no fixed sleep); the normal worker proves its hello by
  -- answering a document before its status is read
  let ok ← Supervised.create exe args 5000 (helloMs? := some 400)
    (gate := LeanTests.Support.permit .engine)
  let hung ← Supervised.create hooked.toString args 5000
    (gate := LeanTests.Support.permit .engine)
    (env := #[("IDEIL_FAULT", some "worker-hang-hello"), ("IDEIL_FAULT_HANG_MS", some "6000")])
      (helloMs? := some 400)
  let h0 ← hung.status
  check r "a fresh worker is not reported at once"
    (!h0.label.endsWith tag && h0.note?.isNone) h0.label
  let mut h1 ← hung.status
  let mut notes : Array (Option String) := if h1.note?.isSome then #[h1.note?] else #[]
  let deadline := (← IO.monoMsNow) + 5000
  while !h1.label.endsWith tag && (← IO.monoMsNow) < deadline do
    IO.sleep 100
    h1 ← hung.status
    if h1.note?.isSome then notes := notes.push h1.note?
  let h2 ← hung.status
  check r "a worker without hello is reported (label)" (h1.label.endsWith tag) h1.label
  check r "…with the note once" (notes == #[some Supervised.stalledNote] &&
    h2.note?.isNone) s!"{notes} {h2.note?}"
  ok.openDoc "/tmp/ideil-cap-ok.lean" "def one := 1\n"
  let _ ← ok.waitIdle 60000
  let o1 ← ok.status
  check r "a worker that said hello is not reported"
    (!o1.label.endsWith tag && o1.note?.isNone) o1.label
  hung.shutdown
  ok.shutdown
  -- a worker behind a wrapper that starts it as its own child (no `exec`): after `hello` the
  -- label and the watchdog name the worker, whose parent is the spawned wrapper
  let wrap := "/tmp/ideil-wrapper.sh"
  IO.FS.writeFile wrap s!"#!/bin/sh\n'{exe}' \"$@\"\n"
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", wrap] }
  let w ← Supervised.create wrap args 5000
    (gate := LeanTests.Support.permit .engine)
  w.openDoc "/tmp/ideil-wrapper.lean" "def one := 1\n"
  let _ ← w.waitIdle 60000
  let pidOf (label : String) : Option String :=
    ((label.splitOn "(pid ").getD 1 "").splitOn ")" |>.head?
  let wl := (← w.status).label
  let comm ← match pidOf wl with
    | some p => do
      let o ← IO.Process.output { cmd := "ps", args := #["-o", "comm=", "-p", p] }
      pure o.stdout.trimAscii.toString
    | none => pure ""
  check r "the hello's pid: the worker behind a wrapper, not the wrapper"
    (comm.endsWith "ideil-engine") s!"{wl} {comm}"
  w.shutdown

open Ideil.Engine in
/-- a scratch evaluation that does not finish within its budget (two goal
timeouts) is answered with the "restarted" wording, the supervised worker that ran it is
replaced at once (new pid, the old process gone, so its memory is released) with a note, and
the next scratch command runs in the new worker without a manual restart. -/
def scratchRunawayTests (r : IO.Ref Result) : IO Unit := do
  let exe? ← try some <$> Supervised.findWorker catch _ => pure none
  let some exe := exe? | check r "scratch runaway: ideil-engine worker found" false; return
  let pidOf (label : String) : Option Nat :=
    match label.splitOn " (pid " with
    | _ :: rest :: _ => ((rest.splitOn ")").headD "").toNat?
    | _ => none
  let gt := 1500
  let eng ← Supervised.create exe ({ goalTimeoutMs := gt } : Worker.Args).toList gt
    (gate := LeanTests.Support.permit .engine)
  eng.openDoc "/tmp/ideil-runaway.lean" "def two := 2\n"
  let _ ← eng.waitIdle 60000
  let st0 ← eng.status
  let some pid0 := pidOf st0.label
    | check r "scratch runaway: the worker's pid in the label" false st0.label; eng.shutdown; return
  let (ds, dt) ← LeanTests.Support.timeOf <| eng.evalScratch
    "#eval Id.run do\n  let mut i := 0\n  while i < 10 ^ 18 do\n    i := i + 1\n  pure i"
  check r "the runaway is answered with the restarted wording"
    (ds.any (·.message == scratchTimeoutRestartedMsg (2 * gt)) && ds.all isScratchTimeout)
    s!"{repr ds}"
  LeanTests.Support.loadBoundTime (fun n ok d => check r n ok d)
    "the runaway is answered with the restarted wording within the call's bound" dt
    (LeanTests.Support.Span.ofMs (4 * gt + 4000)) (strict := true)
  let st1 ← eng.status
  check r "a new worker (pid changed), the note says so"
    (pidOf st1.label != some pid0 && (pidOf st1.label).isSome && st1.note? ==
      some "worker restarted (a scratch evaluation did not stop)")
    s!"{st0.label} → {st1.label} {st1.note?}"
  -- the old process is gone (no `ps` row): its memory is released
  let mut gone := false
  for _ in [0:30] do
    if (← Supervised.sample pid0 none).isNone then gone := true; break
    IO.sleep 100
  check r "the previous worker process has exited" gone s!"pid {pid0} still listed"
  -- the next command runs in the new worker (the document was replayed), no Ctrl-R needed;
  -- once the replayed document is elaborated, not after a fixed delay
  let _ ← eng.waitIdle 60000
  let ds2 ← eng.evalScratch "#eval two + 2"
  check r "scratch runaway: the next scratch command answers in the new worker"
    (ds2.any fun d => d.message.trimAscii == "4") s!"{repr ds2}"
  let st2 ← eng.status
  check r "the worker is kept after a good answer" (pidOf st2.label == pidOf st1.label)
    s!"{st1.label} {st2.label}"
  eng.shutdown
  check r "scratch: the timeout and restart messages"
    ((scratchTimeoutRestartedMsg 3000).endsWith "the worker was restarted" &&
    isScratchTimeout (scratchError (scratchTimeoutMsg 3000)) && !isScratchTimeout
      (scratchError scratchNotReadyMsg)) ""

open Ideil.Engine in
/-- a scratch evaluation whose worker grows by more than the cap (here 64 MB
over its RSS at the start; `IDEIL_SCRATCH_RSS_MB`) is stopped well before the time budget: the
worker is replaced (new pid, the old process gone), the row names the cap and the RSS, the
note says so, and the next command runs in the new worker. A cap of `none` keeps the
time-based rule only. -/
def scratchRssCapTests (r : IO.Ref Result) : IO Unit := do
  let exe? ← try some <$> Supervised.findWorker catch _ => pure none
  let some exe := exe? | check r "scratch memory cap: ideil-engine worker found" false; return
  let pidOf (label : String) : Option Nat :=
    match label.splitOn " (pid " with
    | _ :: rest :: _ => ((rest.splitOn ")").headD "").toNat?
    | _ => none
  let gt := 5000
  check r "the cap's message and its test"
    (isScratchRssRestart (scratchError (scratchRssRestartedMsg 900 64)) &&
    (scratchRssRestartedMsg 900 64).endsWith
      "exceeded 64 MB of growth (RSS 900 MB) and was restarted" &&
    !isScratchRssRestart (scratchError (scratchTimeoutRestartedMsg 3000))) ""
  let eng ← Supervised.create exe ({ goalTimeoutMs := gt } : Worker.Args).toList gt
    (gate := LeanTests.Support.permit .engine)
    (scratchRssCapMb? := some (some 64))
  eng.openDoc "/tmp/ideil-rss.lean" "def two := 2\n"
  let _ ← eng.waitIdle 60000
  let st0 ← eng.status
  let some pid0 := pidOf st0.label
    | check r "scratch memory cap: the worker's pid in the label" false st0.label
      eng.shutdown; return
  -- a list of 10^9 boxed naturals: gigabytes if it ran to the end
  let (ds, dt) ← LeanTests.Support.timeOf <|
    eng.evalScratch "#eval (List.range 1000000000).length"
  check r "the runaway is stopped by the memory cap" (ds.any isScratchRssRestart) s!"{repr ds}"
  LeanTests.Support.loadBoundTime (fun n ok d => check r n ok d)
    "the runaway is stopped by the memory cap, long before the 10 s budget" dt
    (LeanTests.Support.Span.ofMs (2 * gt)) (strict := true)
  check r "the row names the cap"
    (ds.any fun d => (d.message.splitOn "exceeded 64 MB of growth (RSS ").length > 1) s!"{repr ds}"
  let st1 ← eng.status
  check r "a new worker (pid changed), the note names the cap"
    (pidOf st1.label != some pid0 && (pidOf st1.label).isSome && st1.note? ==
      some "worker restarted (a scratch evaluation exceeded 64 MB of growth)")
    s!"{st0.label} → {st1.label} {st1.note?}"
  let mut gone := false
  for _ in [0:50] do
    if (← Supervised.sample pid0 none).isNone then gone := true; break
    IO.sleep 100
  check r "the previous worker process has exited (its memory released)" gone
    s!"pid {pid0} still listed"
  -- the new worker replays the document first; an evaluation started meanwhile would count the
  -- replay's import loading as its own growth and be stopped
  let _ ← eng.waitIdle 60000
  let ds2 ← eng.evalScratch "#eval two + 2"
  check r "scratch memory cap: the next scratch command answers in the new worker"
    (ds2.any fun d => d.message.trimAscii == "4") s!"{repr ds2}"
  let st2 ← eng.status
  check r "a small evaluation keeps the worker" (pidOf st2.label == pidOf st1.label)
    s!"{st1.label} {st2.label}"
  eng.shutdown
  -- the cap off: a modest allocation (tens of MB) passes
  let eng2 ← Supervised.create exe ({ goalTimeoutMs := gt } : Worker.Args).toList gt
    (gate := LeanTests.Support.permit .engine)
    (scratchRssCapMb? := some none)
  eng2.openDoc "/tmp/ideil-rss-two.lean" "def two := 2\n"
  let _ ← eng2.waitIdle 60000
  let ds3 ← eng2.evalScratch "#eval (List.range 2000000).length"
  check r "with the cap off a 2-million list evaluates"
    (ds3.any fun d => d.message.trimAscii == "2000000") s!"{repr ds3}"
  eng2.shutdown
  -- the environment rule
  check r "scratch: the default memory cap is 8192 MB" ((← Supervised.scratchRssCapFromEnv) ==
    some 8192 || (← IO.getEnv "IDEIL_SCRATCH_RSS_MB").isSome) ""

open Ideil.Engine in
/-- The app's embedded engine (`EngineBridge.createEngine .embedded`) refuses a
scratch command that runs code at once (V's runaway grew the app ≈ 5 GB/s and nothing in the
process can stop it), and still answers `#check` / `#reduce`; the engine CLI's embedded engine
(`Project.createEmbedded`, a short-lived process) keeps `#eval`. -/
def embeddedScratchGuardTests (r : IO.Ref Result) : IO Unit := do
  check r "scratch: scratchRunsCode finds text that runs code"
    (scratchRunsCode "#eval 1" && scratchRunsCode "  #eval! (List.range 9).length" &&
    scratchRunsCode "#check 1\n#eval 2" && scratchRunsCode "#guard_msgs in\n#eval 1" &&
      scratchRunsCode "run_cmd pure ()" &&
    scratchRunsCode "run_elab pure ()" && scratchRunsCode "run_meta pure ()" && scratchRunsCode
      "#guard 1 = 1" &&
    scratchRunsCode "(#eval 1)" &&
    scratchRunsCode "#cad block (vec 0 0 0) (vec 1 1 1)" &&
      scratchRunsCode "set_option cad.timeout 60000 in #cad part" &&
    !scratchRunsCode "#check cad" && !scratchRunsCode "#check part -- #cad part" &&
    !scratchRunsCode "#check Nat.add_comm" && !scratchRunsCode "#print axioms Nat.add_comm" &&
      !scratchRunsCode "#reduce 2 + 2" &&
    !scratchRunsCode "#check evaluate -- #eval later" && !scratchRunsCode "#guard_msgs in #check 1"
      && !scratchRunsCode "") ""
  -- the forms that Lean runs although the word is glued to its neighbours, or follows a string
  -- or a block comment that holds `--`; and the tactics that run compiled code of the text
  let glued := ["#cad@part", "#cad«my part»", "set_option maxRecDepth 600 in#cad part",
    "open Nat in#eval 1 + 1", "/- note -/#cad part", "#check \"a--b\" #cad part",
    "#check \"--\" #eval 7", "/- a -- b -/ #cad part", "#check (1)#cad part",
    "set_option cad.timeout 60000 in#cad block (vec 0 0 0) (vec 1 1 1)", "#check «x--y» #eval 7",
    "#check «x--y» #cad part", "#check \"start\n--\" #eval 7", "#check \"start\n--\" #cad part"]
  check r "scratch: scratchRunsCode finds #cad and #eval glued to their neighbours"
    (glued.all scratchRunsCode) s!"{glued.filter (!scratchRunsCode ·)}"
  check r "scratch: scratchRunsCode finds native_decide and decide +native, and passes decide"
    (scratchRunsCode "example : 2 + 2 = 4 := by native_decide" &&
      scratchRunsCode "example : 2 + 2 = 4 := by decide +native" &&
      scratchRunsCode "example : 2 + 2 = 4 := by decide (config := { native := true })" &&
      !scratchRunsCode "example : 2 + 2 = 4 := by decide" &&
      !scratchRunsCode "def isNative := 1") ""
  -- Lean's own forms that run code of the text: the tactic and the term of the family of
  -- `run_cmd`, `decide` with its options as a whole (its `native` field set by position or by a
  -- definition), and `bv_decide`, which runs the compiled code of its check
  let runs := ["example : True := by run_tac do IO.println 1; trivial",
    "#check (by_elab do return Lean.mkNatLit 1 : Nat)",
    "theorem viaPositional : 2 + 2 = 4 := by decide (config := ⟨false, true, true, false⟩)",
    "example : 2 + 2 = 4 := by decide (config:=cfg)",
    "example : 2 + 2 = 4 := by\n  decide\n  ( config := cfg)",
    "example (x : BitVec 8) : x + 0 = x := by bv_decide",
    "example : 2 + 2 = 4 := by decide (native\t:= true)"]
  check r "scratch: scratchRunsCode finds run_tac, by_elab, decide with its options as a whole and \
      bv_decide" (runs.all scratchRunsCode) s!"{runs.filter (!scratchRunsCode ·)}"
  let passes := ["example : 2 + 2 = 4 := by decide +kernel",
    "example : 2 + 2 = 4 := by decide (kernel := true)",
    "example : 2 + 2 = 4 := by simp (config := { decide := true })", "#check run_tactic",
    "#check decide (1 = 1)", "#check widget_modules", "#check 1 -- #eval 2"]
  check r "scratch: scratchRunsCode passes decide with named options that are not native, and simp"
    (!passes.any scratchRunsCode) s!"{passes.filter scratchRunsCode}"
  -- a `--` inside a token that the text declares starts no comment, and the spellings of the
  -- native option and of the options as a whole behind a comment or guillemets; the widget
  -- commands that evaluate their props, and `bv_check`, which works as `bv_decide` does
  let hidden := ["infixl:65 \" <-- \" => Nat.add\n#check 1 <-- 2 #eval 7",
    "notation \"x--\" => (7 : Nat)\n#check x-- #eval 8", "#check 1 <-- 2 #cad part",
    "theorem viaComment : 2 + 2 = 4 := by decide /- c -/ (config := ⟨false, true, true, false⟩)",
    "example : 2 + 2 = 4 := by decide («native» := true)",
    "example : 2 + 2 = 4 := by decide +«native»",
    "example : 2 + 2 = 4 := by decide (config := { «native» := true })",
    "#widget w with (dbg_trace \"props\"; Lean.Json.mkObj [])",
    "show_panel_widgets [w with (dbg_trace \"props\"; Lean.Json.mkObj [])]",
    "example (x : BitVec 8) : x + 0 = x := by bv_check \"proof.lrat\""]
  check r "scratch: scratchRunsCode finds a -- inside a token, native and config behind a \
      comment or guillemets, the widget commands with props, and bv_check"
    (hidden.all scratchRunsCode) s!"{hidden.filter (!scratchRunsCode ·)}"
  -- the widget command without props, which evaluates its widget; the attribute that evaluates a
  -- widget module; a path computed by the text's code; and decide with its options as a whole
  -- after other options
  let evaluated := ["#widget w", "@[widget_module] def m : Lean.Widget.Module := mk",
    "attribute [widget_module] m", "#check include_str (dbg_trace \"path\"; \"a.txt\")",
    "example : 2 + 2 = 4 := by decide -kernel (config := cfg)",
    "example : 2 + 2 = 4 := by decide (kernel := false) (config := cfg)",
    "example : 2 + 2 = 4 := by decide +zetaReduce (config := cfg)",
    "example : 2 + 2 = 4 := by decide +zetaReduce («config» := cfg)"]
  check r "scratch: scratchRunsCode finds #widget without props, widget_module, include_str and \
      decide with its options as a whole after other options"
    (evaluated.all scratchRunsCode) s!"{evaluated.filter (!scratchRunsCode ·)}"
  -- a file of this run only (concurrent test processes removed each other's copy)
  let tag := (← IO.getRandomBytes 8).foldl (fun n b => n * 256 + b.toNat) 0
  let f := s!"/tmp/ideil-fv-embedded-guard-{tag}.lean"
  IO.FS.writeFile f "def two := 2\n"
  let (eng, _) ← Ideil.UI.EngineBridge.createEngine {} .embedded f
  eng.openDoc f "def two := 2\n"
  -- (a wait that ended at its limit fails the checks after it)
  let idle ← eng.waitIdle 60000
  let (ds, dt) ← LeanTests.Support.timeOf
    (eng.evalScratch "#eval (List.range 100000000000).length")
  check r "the app's embedded engine refuses a runaway #eval"
    (idle && ds.size == 1 && ds[0]!.message == embeddedEvalRefusedMsg &&
      ds[0]!.severity == .error)
    s!"{repr ds}"
  LeanTests.Support.loadBoundTime (fun n ok d => check r n ok d)
    "the app's embedded engine refuses a runaway #eval at once (within 500 ms)" dt (.ofMs 500)
    (strict := true)
  check r "scratch: the embedded engine refuses code that runs with its message"
    (embeddedEvalRefusedMsg == "commands and tactics that run code do not run in the embedded \
      engine (use the default supervised engine); #check/#print/#reduce work") ""
  let ds3 ← eng.evalScratch "set_option cad.timeout 60000 in #cad part"
  check r "the app's embedded engine refuses #cad, which runs leancad in its process"
    (idle && ds3.size == 1 && ds3[0]!.message == embeddedEvalRefusedMsg &&
      ds3[0]!.severity == .error)
    s!"{repr ds3}"
  let ds2 ← eng.evalScratch "#check two\n#reduce two + two"
  check r "#check and #reduce still answer in the file's context"
    (idle && ds2.any (fun d => d.message.startsWith "two : Nat") &&
      ds2.any (fun d => d.message.trimAscii == "4")) s!"{repr ds2}"
  eng.shutdown
  let (cli, _) ← Ideil.Project.createEmbedded (← LeanTests.Support.permit .engine) f
  cli.openDoc f "def two := 2\n"
  let idleCli ← cli.waitIdle 60000
  let ds3 ← cli.evalScratch "#eval two + two"
  check r "the engine CLI's embedded engine keeps #eval"
    (idleCli && ds3.any fun d => d.message.trimAscii == "4") s!"{repr ds3}"
  cli.shutdown
  IO.FS.removeFile f

/-- What the engine test program can run. -/
def program : LeanTests.Support.Program where
  name := "ideil-engine-test"
  opts := [
    ⟨"--list-units", "the number, kind and name of each unit; no check runs"⟩,
    ⟨"--auto-blueprint",
      "the auto-blueprint extractor, with its fixture builds (`LeanTests.AutoBlueprint`)"⟩,
    ⟨"--auto-blueprint-in STORE", "the same with the cache folder STORE"⟩,
    ⟨"--cached-imports",
      "an import from Lake's artifact cache that is built again (`LeanTests.CachedImports`)"⟩,
    ⟨"--cad-features FOLDER", "the features of a part (`LeanTests.CadFeatures`)"⟩,
    ⟨"--cad-features-times FOLDER N…",
      "the times of the answers for a file with N features (`LeanTests.CadFeatures`)"⟩,
    ⟨"--cad-edits FOLDER", "changes of the features of a part (`LeanTests.CadEdits`)"⟩,
    ⟨"--cad-links FOLDER", "the source text that made each face (`LeanTests.CadLinks`)"⟩,
    ⟨"--document-identity",
      "one file under each spelling of its path (`LeanTests.DocumentIdentity`)"⟩,
    ⟨"--document-pool", "the document pool (`LeanTests.DocumentPool`)"⟩,
    ⟨"--embedded-refusal",
      "the embedded engine's refusal of precompiled code (`LeanTests.EmbeddedRefusal`)"⟩,
    ⟨"--external",
      "the external engine and the client (`LeanTests.ExternalEngine`, `EngineClient`)"⟩,
    ⟨"--fresh-imports",
      "the question to Lake before each import of the CAD library (`LeanTests.FreshImports`)"⟩,
    ⟨"--goals-slow-tail",
      "goals while the rest of the file is checked (`LeanTests.GoalsSlowTail`)"⟩,
    ⟨"--header-diags", "the header's diagnostics across edits (`LeanTests.HeaderDiags`)"⟩,
    ⟨"--kept-engines", "the kept tabs (`LeanTests.KeptEngines`)"⟩,
    ⟨"--lake-reuse", "the reused Lake lookup (`LeanTests.LakeReuse`)"⟩,
    ⟨"--lake-setup", "what Lake's file setup gives the engines (`LeanTests.LakeServerSetup`)"⟩,
    ⟨"--left-running", "the computations that go on after a check (`LeanTests.LeftRunning`)"⟩,
    ⟨"--linked-folders",
      "files behind a link that leads out of a project (`LeanTests.LinkedFolders`)"⟩,
    ⟨"--package-overrides", "Lake's package overrides (`LeanTests.PackageOverrides`)"⟩,
    ⟨"--project-toolchain",
      "which program runs for a project, the reads before trust (`LeanTests.ProjectToolchain`)"⟩,
    ⟨"--scratch", "the scratchpad"⟩,
    ⟨"--shared-runtime", "the shared-runtime worker (`LeanTests.SharedRuntime`)"⟩,
    ⟨"--spawn-class", "the scheduling classes of children and threads (`LeanTests.SpawnClass`)"⟩,
    ⟨"--text-places", "the place at which the text of a tab was read (`LeanTests.TextPlaces`)"⟩,
    ⟨"--typed-below", "text that is typed while a file is checked (`LeanTests.TypedBelow`)"⟩,
    ⟨"--worker-preamble",
      "a worker's start with cache lines that it cannot use (`LeanTests.WorkerPreamble`)"⟩,
    ⟨"--worker-stop", "a worker that the server reports stopped (`LeanTests.WorkerStop`)"⟩,
    ⟨"--autobp-keys ROOT", "the time of the cache keys of a built project"⟩,
    ⟨"--external-nav FILE…",
      "navigation requests against a real server (`LeanTests.ExternalNav`)"⟩,
    ⟨"--external-pool DIR",
      "the external engine's pool membership through the bridge (`LeanTests.ExternalProbe`)"⟩,
    ⟨"--external-routes DIR DIR",
      "two projects on different routes in one window (`LeanTests.ExternalProbe`)"⟩,
    ⟨"--external-suite FILE…",
      "the external engine against a real server (`LeanTests.ExternalProbe`)"⟩,
    ⟨"--fuzzy-score FILE…",
      "the port of VS Code's fuzzy score (`LeanTests.WorkspaceSymbolsEngine`)"⟩,
    ⟨"--inputs-cost ENGINE FILE ROUNDS LINE COL",
      "the cost of the check of a file's inputs (`LeanTests.InputsCostProbe`)"⟩,
    ⟨"--lake-reuse-probe FILE…", "the time from open to engine (`LeanTests.LakeReuseProbe`)"⟩,
    ⟨"--toolchain-crash FILE L:C",
      "code actions that may crash an old server's worker (`LeanTests.OtherToolchains`)"⟩,
    ⟨"--toolchain-route DIR…",
      "the route of a project under this process's elan home (`LeanTests.OtherToolchains`)"⟩,
    ⟨"--workspace-symbols ROOT…",
      "the workspace symbol index of a built project (`LeanTests.WorkspaceSymbolsEngine`)"⟩,
    ⟨"--workspace-symbols-server FILE…",
      "the server's `workspace/symbol` (`LeanTests.WorkspaceSymbolsEngine`)"⟩
  ]
  env := [
    ⟨"IDEIL_TEST_UNITS=NAME,…", "the units with these names (the lines of `--list-units`)"⟩,
    ⟨"IDEIL_TEST_SHARD=K/N", "one shard of the units, or the timing units (`timing`)"⟩
  ]

/-- The run one of `main`'s flags selects (its exit code), or `none` for no such flag. -/
def selected? (args : List String) : IO (Option UInt32) := do
  if let "--lake-reuse-probe" :: "--late" :: "--serve-precompiled" :: v :: files := args then
    return some (← LeanTests.LakeReuseProbe.runLate (some (v == "true")) files)
  if let "--lake-reuse-probe" :: "--late" :: files := args then
    return some (← LeanTests.LakeReuseProbe.runLate none files)
  if let "--lake-reuse-probe" :: files := args then
    return some (← LeanTests.LakeReuseProbe.run files)
  if let "--inputs-cost" :: rest := args then
    return some (← LeanTests.InputsCostProbe.run rest)
  if let "--external-suite" :: rest := args then
    return some (← LeanTests.ExternalProbe.run rest)
  if let "--external-pool" :: rest := args then
    return some (← LeanTests.ExternalProbe.runPool rest)
  if let "--external-routes" :: rest := args then
    return some (← LeanTests.ExternalProbe.runRoutes rest)
  if let "--workspace-symbols" :: rest := args then
    return some (← LeanTests.WorkspaceSymbolsEngine.probe rest)
  if let "--fuzzy-score" :: rest := args then
    return some (← LeanTests.WorkspaceSymbolsEngine.scoreProbe rest)
  if let "--workspace-symbols-server" :: rest := args then
    LeanTests.Support.trustFixtureRoots
    return some (← LeanTests.WorkspaceSymbolsEngine.serverProbe rest)
  if let "--toolchain-crash" :: rest := args then
    LeanTests.Support.trustFixtureRoots
    return some (← LeanTests.OtherToolchains.crashProbe rest)
  if let "--toolchain-route" :: rest := args then
    LeanTests.Support.trustFixtureRoots
    return some (← LeanTests.OtherToolchains.probe rest)
  if let "--external-nav" :: rest := args then
    LeanTests.Support.trustFixtureRoots
    return some (← LeanTests.ExternalNav.probe rest)
  if let ["--autobp-keys", root] := args then
    return some (← LeanTests.AutoBlueprint.keysCost root)
  if args == ["--auto-blueprint"] then return some (← LeanTests.AutoBlueprint.inOwnCache)
  if let ["--auto-blueprint-in", store] := args then
    -- the extractor's checks alone: they build Lake projects
    let r ← IO.mkRef ({} : Result)
    let ck : LeanTests.Support.Check := fun n ok d => check r n ok d
    LeanTests.Support.disableHomeFiles
    LeanTests.AutoBlueprint.leavesToolchains ck do
      LeanTests.AutoBlueprint.pure' ck
      LeanTests.AutoBlueprint.keys ck
      LeanTests.AutoBlueprint.fixture ck
      LeanTests.AutoBlueprint.plugins ck
      LeanTests.AutoBlueprint.statements ck
      LeanTests.AutoBlueprint.challenge ck
      LeanTests.AutoBlueprint.moduleDocs ck
      LeanTests.AutoBlueprint.realLayoutCheck ck
      LeanTests.AutoBlueprint.imports ck
      LeanTests.AutoBlueprint.buildMeanwhile ck
      LeanTests.AutoBlueprint.outOfDate ck store
    let res ← r.get
    IO.println s!"auto-blueprint: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--lake-setup"] then
    -- what Lake's file setup gives the engines, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.LakeServerSetup.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"lake-setup: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--shared-runtime"] then
    -- the shared-runtime worker, its check and its fallback, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.SharedRuntime.runAll (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"shared-runtime: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--scratch"] then
    -- the scratchpad's checks alone (each in a fresh engine, as in the whole suite)
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    scratchTests r
    scratchRunawayTests r
    bigMessageTests r
    scratchRssCapTests r
    embeddedScratchGuardTests r
    let res ← r.get
    IO.println s!"scratch: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--goals-slow-tail"] then
    -- goals while the rest of the file is checked alone (both engines)
    Lean.initSearchPath (← Lean.findSysroot)
    let r ← IO.mkRef ({} : Result)
    LeanTests.GoalsSlowTail.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"goals-slow-tail: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--header-diags"] then
    -- the header's diagnostics across edits alone (the embedded engine imports)
    Lean.initSearchPath (← Lean.findSysroot)
    let r ← IO.mkRef ({} : Result)
    LeanTests.HeaderDiags.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"header-diags: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--embedded-refusal"] then
    -- the embedded engine and precompiled code alone (builds the plugin fixture with Lake)
    let r ← IO.mkRef ({} : Result)
    LeanTests.EmbeddedRefusal.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"embedded-refusal: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--spawn-class"] then
    -- the scheduling classes of children and threads alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.SpawnClass.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"spawn-class: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--document-pool"] then
    -- the document pool's checks alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.DocumentPool.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"document-pool: {res.passed} passed, {res.failed} failed\
      {← LeanTests.Support.notComparableNote}"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--lake-reuse"] then
    -- the Lake lookup reused across a project's files alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.LakeReuse.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"lake-reuse: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--cached-imports"] then
    -- an import from Lake's artifact cache that is built again, in both engines, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.CachedImports.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"cached-imports: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--document-identity"] then
    -- one document for each spelling of its path, in both engines, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.DocumentIdentity.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"document-identity: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--linked-folders"] then
    -- the files behind a symbolic link that leads out of a project, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.LinkedFolders.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"linked-folders: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--text-places"] then
    -- the texts of tabs that were read at another place than the one their path leads to, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.TextPlaces.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"text-places: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--fresh-imports"] then
    -- the question to Lake before each import of the CAD library, in both engines, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.FreshImports.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"fresh-imports: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--typed-below"] then
    -- text typed while a file is checked, in both engines and in the CAD view's worker, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.TypedBelow.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"typed-below: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--left-running"] then
    -- computations that go on after the check of their file, in both engines, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.LeftRunning.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"left-running: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if let ["--cad-features", dir] := args then
    -- the features that the CAD view's worker lists for the documents that this writes, alone
    try return some (← LeanTests.CadFeatures.main dir)
    finally Ideil.Project.CadWorker.closeAll
  if let "--cad-features-times" :: dir :: ns := args then
    try
      for n in ns.filterMap String.toNat? do LeanTests.CadFeatures.measure dir n
      return some 0
    finally Ideil.Project.CadWorker.closeAll
  if let ["--cad-edits", dir] := args then
    -- the changes of features that the CAD view's worker computes for a part in `dir`, alone
    try return some (← LeanTests.CadEdits.main dir)
    finally Ideil.Project.CadWorker.closeAll
  if let ["--cad-links", dir] := args then
    -- which source text the CAD view's worker names for each face of the documents that this writes
    -- into the folder `dir`, alone
    try return some (← LeanTests.CadLinks.main dir)
    finally Ideil.Project.CadWorker.closeAll
  if args == ["--package-overrides"] then
    -- Lake's package overrides, in both engines and in the CAD view's worker, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.PackageOverrides.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"package-overrides: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--worker-preamble"] then
    -- the worker's start with lines of Lake's artifact cache it cannot use
    let r ← IO.mkRef ({} : Result)
    LeanTests.WorkerPreamble.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"worker-preamble: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--kept-engines"] then
    -- a kept tab's text, key, kind and trust alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.KeptEngines.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"kept-engines: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--project-toolchain"] then
    -- which program runs for a project, and its control files read before trust, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.ProjectToolchain.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"project-toolchain: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--worker-stop"] then
    -- a worker the server reports stopped, alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.WorkerStop.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"worker-stop: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  if args == ["--external"] then
    -- the external engine's quick checks alone
    let r ← IO.mkRef ({} : Result)
    LeanTests.Support.trustFixtureRoots
    LeanTests.ExternalEngine.run (fun n ok d => check r n ok d)
    LeanTests.EngineClient.run (fun n ok d => check r n ok d)
    LeanTests.ExternalNav.run (fun n ok d => check r n ok d)
    LeanTests.WorkspaceSymbolsEngine.run (fun n ok d => check r n ok d)
    LeanTests.OtherToolchains.run (fun n ok d => check r n ok d)
    LeanTests.WorkerStop.run (fun n ok d => check r n ok d)
    LeanTests.ToolchainSources.run (fun n ok d => check r n ok d)
    LeanTests.ProjectToolchain.run (fun n ok d => check r n ok d)
    let res ← r.get
    IO.println s!"external: {res.passed} passed, {res.failed} failed"
    return some (if res.failed == 0 then 0 else 1)
  return none

/-- Runs every engine test group and prints the totals; the exit code is 1 on any failure. Each
line `f … ck` / `f … r` of the whole suite is a test unit (`LeanTests/Support/Units.lean`):
`IDEIL_TEST_UNITS` picks units by name and `IDEIL_TEST_UNIT_TIMES` prints each one's time, so a
run that nears its stage's bound names the unit that took it. `--list-units` prints the indices,
kinds and names used by the serial shards without running any checks. `--all` runs every unit, and
each other option of `program` its own checks alone (`--help` lists them); a start without a
selection is refused (`LeanTests/Support/Args.lean`). -/
def main (args : List String) : IO UInt32 := withScratch <| units% [names] do
  if let some code ← argsAnswered? program args then return code
  if args == ["--list-units"] then
    for name in names, i in [0:names.size] do
      let kind := if LeanTests.Support.isTimingUnit name then "timing" else "plain"
      IO.println s!"{i}\t{kind}\t{name}"
    IO.println s!"units\t{names.size}"
    return 0
  if let some code ← selected? args then return code
  if let some code ← nothingAsked? program args ((← unitPick) != .all) then return code
  Lean.initSearchPath (← Lean.findSysroot)
  LeanTests.enableInits
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let r ← IO.mkRef ({} : Result)
  let ck : String → Bool → String → IO Unit := fun n ok d => check r n ok d
  LeanTests.Support.trustFixtureRoots  -- the engine bridge's trust: the fixture roots trusted
  LeanTests.AutoBlueprint.pure' ck
  LeanTests.AutoBlueprint.keys ck
  classifyTests r
  declsTests r env
  tagTests r
  failingDeclTests r
  protocolTests r
  flattenTests r
  ppSpansTests r env
  goalHoverTests r env
  uiGoalsOfTests r
  codeActionTests r
  watchdogTests r
  sorryActionTests r
  scratchTests r
  dependentSorryTests r
  helloTests r
  scratchRunawayTests r
  bigMessageTests r  -- messages over the line cap
  scratchRssCapTests r
  embeddedScratchGuardTests r
  partsTests r  -- units in parts
  importSerialTests r
  importTurnTests r
  newProjectTests r
  goalWidthTests r
  freshCheckTests r
  supersededCheckTests r
  queuedSwitchTests r
  queuedRestartTests r
  LeanTests.EngineClient.run ck  -- the engine client
  LeanTests.SpawnClass.run ck  -- the classes of builds and workers
  LeanTests.LakeReuse.run ck  -- the Lake lookup reused in a project
  LeanTests.CachedImports.run ck  -- an import from Lake's artifact cache
  LeanTests.LakeServerSetup.run ck  -- Lake's options, plugins
  LeanTests.DocumentIdentity.run ck  -- one document for each spelling of its path
  LeanTests.LinkedFolders.run ck  -- files behind a link that leads out of a project
  LeanTests.TextPlaces.run ck  -- texts read where a link led before
  LeanTests.FreshImports.run ck  -- Lake is asked before each import of the CAD library
  LeanTests.TypedBelow.run ck  -- text typed while a file is checked
  LeanTests.LeftRunning.run ck  -- computations that go on after a check
  LeanTests.PackageOverrides.run ck  -- Lake's package overrides
  LeanTests.ExternalEngine.run ck  -- routing, framing, Beam, trust
  LeanTests.ExternalNav.run ck  -- navigation over the LSP client
  LeanTests.WorkspaceSymbolsEngine.run ck  -- workspace/symbol
  LeanTests.OtherToolchains.run ck  -- other toolchains, elan, hardening
  LeanTests.WorkerStop.run ck  -- a worker reported stopped
  LeanTests.ToolchainSources.run ck  -- toolchain sources: no question
  LeanTests.ProjectToolchain.run ck  -- the project's toolchain only
  LeanTests.DocumentPool.run ck  -- a worker per open tab
  LeanTests.KeptEngines.run ck  -- a kept tab's text, key, kind, trust
  LeanTests.HeaderDiags.run ck  -- the header's diagnostics
  LeanTests.GoalsSlowTail.run ck  -- goals while the tail is checked
  LeanTests.EmbeddedRefusal.run ck  -- embedded and precompiled code
  -- the shared-runtime worker (last: it switches the run's worker choice and restores it)
  LeanTests.SharedRuntime.runAll ck
  let res ← r.get
  let failed := res.failed + (← LeanTests.Support.unitErrors.get)  -- the units that threw
  IO.println s!"engine-unit: {res.passed} passed, {failed} failed\
    {← LeanTests.Support.notComparableNote}"
  return if failed == 0 then 0 else 1
