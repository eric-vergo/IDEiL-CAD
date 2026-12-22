/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean

/-!
# The parse of the walked sources

The source scan before the build (`ProofsCheck.scanFaults`) reads each walked source with the
toolchain's own parser, as `lean` reads it when Lake builds the module, and judges the syntax
trees, not the text. This module holds that reading.

## The parser's environment

Lake gives `lean` the imports that its own header reader finds (`Lean.parseImports'`), and `lean`
parses the commands after the header with the parser tables of the modules it imported. The scan
parses each file with exactly the toolchain's part of those tables (`ParseEnv`, `envFor`): the
parser entries of every toolchain module in the file's import closure, read from the modules'
data and added with the toolchain's own import function (`ScopedEnvExtension.addImportedFn`);
no walked module is imported, no extension of a walked module is loaded, no initializer runs. To
that come the syntax definitions of the pinned files the file imports, in the one form the scan
reads exactly (`AtomSyntax`: a global `syntax` of atoms only). What else `lean` would have
differs only in ways that `read` proves cannot change this file's parse, or refuses:

* syntax of a walked file that is not of that form: every importer must be pinned too;
* scoped syntax of the toolchain, which an `open` or `namespace` command makes active (which
  namespace an `open` reaches depends on the walked namespaces): the entries of each namespace the
  file may make active (`mayActivate`) must be *inert* for it (`inertFor`), so the file parses the
  same whether `lean` activates them or not;
* the options and the open namespaces, which the parser reads only in quotations and in name
  resolution of parsers there: quotations are not allowed kinds;
* the header: Lake's header reader and the frontend's must agree on imports in order. Only the
  pinned `CadEntry.Driver` may use the module system. A `#lang` line is always refused.

## What is allowed

Every node of every command's tree has a kind on the closed list `allowedKinds` (declarations,
terms, tactics, `open`, `namespace`, `section`, `variable`, `set_option`, `#guard`, the `in`
combinators, and the rest that the walked code uses today). On top of that: every attribute name
is on `allowedAttrs`, every `deriving` class on `allowedDeriving`, every tactic configuration
item on `allowedConfig`, every option on `allowedOptions`, no identifier names the compiler's
evaluation in the kernel (`refusedIdents`), and an `initialize` is `initialize r : T ← IO.mkRef e`
with no action in `e`. A node of any other kind, a parse error, or another name is a *use* that
makes the file one that must be pinned whole (`Need`).
-/

open Lean Parser

namespace ProofsCheck.Parse

/-- The node kinds a source that is not pinned may hold: those of the walked code today, each
reviewed as one whose elaboration runs only the toolchain's elaborators on the file's own syntax
(no evaluation of walked code but `#guard` and the `initialize` term, which evaluate pure terms),
and `@[simp]`, `@[instance]`, `universe` and `protected`. Not on the list, among others: `#eval`,
`run_cmd`, `run_elab`, `run_meta`, `elab`, `macro`, `syntax`, `notation`, the `infix` forms,
`simproc`, `register_option` and the other `register_` and `declare_` commands, `#exit`,
`native_decide`, `run_tac`, `by_elab`, quotations, `unsafe`, `attribute`, `deriving instance`. -/
def allowedKinds : Std.HashSet Name := Std.HashSet.ofList [
    `Lean.Json.jsonField, `Lean.Json.jsonIdent, `Lean.Json.jsonTrue, `Lean.Json.«json{_}»,
    `Lean.Json.«termJson%_», `Lean.Parser.Attr.extern, `Lean.Parser.Attr.externEntry,
    `Lean.Parser.Attr.instance, `Lean.Parser.Attr.simp, `Lean.Parser.Attr.simple,
    `Lean.Parser.Attr.specialize, `Lean.Parser.Command.abbrev, `Lean.Parser.Command.classTk,
    `Lean.Parser.Command.commentBody, `Lean.Parser.Command.ctor, `Lean.Parser.Command.declId,
    `Lean.Parser.Command.declModifiers, `Lean.Parser.Command.declSig,
    `Lean.Parser.Command.declValEqns, `Lean.Parser.Command.declValSimple,
    `Lean.Parser.Command.declaration, `Lean.Parser.Command.definition,
    `Lean.Parser.Command.derivingClass, `Lean.Parser.Command.docComment, `Lean.Parser.Command.end,
    `Lean.Parser.Command.example, `Lean.Parser.Command.export, `Lean.Parser.Command.extends,
    `Lean.Parser.Command.guardCmd, `Lean.Parser.Command.in, `Lean.Parser.Command.inductive,
    `Lean.Parser.Command.initialize, `Lean.Parser.Command.initializeKeyword,
    `Lean.Parser.Command.instance, `Lean.Parser.Command.moduleDoc, `Lean.Parser.Command.mutual,
    `Lean.Parser.Command.namedName, `Lean.Parser.Command.namespace,
    `Lean.Parser.Command.noncomputable, `Lean.Parser.Command.opaque, `Lean.Parser.Command.open,
    `Lean.Parser.Command.openOnly, `Lean.Parser.Command.openSimple,
    `Lean.Parser.Command.optDeclSig, `Lean.Parser.Command.optDeriving,
    `Lean.Parser.Command.partial, `Lean.Parser.Command.private, `Lean.Parser.Command.protected,
    `Lean.Parser.Command.section, `Lean.Parser.Command.sectionHeader,
    `Lean.Parser.Command.set_option, `Lean.Parser.Command.structCtor,
    `Lean.Parser.Command.structFields, `Lean.Parser.Command.structParent,
    `Lean.Parser.Command.structSimpleBinder, `Lean.Parser.Command.structure,
    `Lean.Parser.Command.structureTk, `Lean.Parser.Command.theorem, `Lean.Parser.Command.universe,
    `Lean.Parser.Command.variable, `Lean.Parser.Command.whereStructInst,
    `Lean.Parser.Module.header, `Lean.Parser.Module.import, `Lean.Parser.Tactic.Conv.conv,
    `Lean.Parser.Tactic.Conv.convRw__, `Lean.Parser.Tactic.Conv.convSeq,
    `Lean.Parser.Tactic.Conv.convSeq1Indented, `Lean.Parser.Tactic.Conv.lhs,
    `Lean.Parser.Tactic.Conv.rhs, `Lean.Parser.Tactic.allGoals, `Lean.Parser.Tactic.apply,
    `Lean.Parser.Tactic.assumption, `Lean.Parser.Tactic.case, `Lean.Parser.Tactic.caseArg,
    `Lean.Parser.Tactic.cases, `Lean.Parser.Tactic.change, `Lean.Parser.Tactic.clear,
    `Lean.Parser.Tactic.configItem, `Lean.Parser.Tactic.congr, `Lean.Parser.Tactic.constructor,
    `Lean.Parser.Tactic.contradiction,
    `Lean.Parser.Tactic.decide, `Lean.Parser.Tactic.done, `Lean.Parser.Tactic.dsimp,
    `Lean.Parser.Tactic.elimTarget, `Lean.Parser.Tactic.exact, `Lean.Parser.Tactic.first,
    `Lean.Parser.Tactic.generalize, `Lean.Parser.Tactic.generalizeArg, `Lean.Parser.Tactic.grind,
    `Lean.Parser.Tactic.induction, `Lean.Parser.Tactic.inductionAlt,
    `Lean.Parser.Tactic.inductionAltLHS, `Lean.Parser.Tactic.inductionAlts,
    `Lean.Parser.Tactic.injection, `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.intros,
    `Lean.Parser.Tactic.left,
    `Lean.Parser.Tactic.location, `Lean.Parser.Tactic.locationHyp,
    `Lean.Parser.Tactic.locationType, `Lean.Parser.Tactic.locationWildcard,
    `Lean.Parser.Tactic.match, `Lean.Parser.Tactic.obtain, `Lean.Parser.Tactic.omega,
    `Lean.Parser.Tactic.open, `Lean.Parser.Tactic.optConfig, `Lean.Parser.Tactic.paren,
    `Lean.Parser.Tactic.posConfigItem, `Lean.Parser.Tactic.rcases,
    `Lean.Parser.Tactic.rcasesPat.clear, `Lean.Parser.Tactic.rcasesPat.ignore,
    `Lean.Parser.Tactic.rcasesPat.one, `Lean.Parser.Tactic.rcasesPat.paren,
    `Lean.Parser.Tactic.rcasesPat.tuple, `Lean.Parser.Tactic.rcasesPatLo,
    `Lean.Parser.Tactic.rcasesPatMed, `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.renameI,
    `Lean.Parser.Tactic.repeat', `Lean.Parser.Tactic.revert, `Lean.Parser.Tactic.right,
    `Lean.Parser.Tactic.rintro, `Lean.Parser.Tactic.rintroPat.one, `Lean.Parser.Tactic.rwRule,
    `Lean.Parser.Tactic.rwRuleSeq, `Lean.Parser.Tactic.rwSeq, `Lean.Parser.Tactic.rwa,
    `Lean.Parser.Tactic.rwaAt, `Lean.Parser.Tactic.show, `Lean.Parser.Tactic.simp,
    `Lean.Parser.Tactic.simpAll, `Lean.Parser.Tactic.simpArgs, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma, `Lean.Parser.Tactic.simpPre,
    `Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpa,
    `Lean.Parser.Tactic.simpaArgsRest, `Lean.Parser.Tactic.split, `Lean.Parser.Tactic.subst,
    `Lean.Parser.Tactic.symm, `Lean.Parser.Tactic.tacticHave__, `Lean.Parser.Tactic.tacticLet__,
    `Lean.Parser.Tactic.tacticRepeat_, `Lean.Parser.Tactic.tacticRfl,
    `Lean.Parser.Tactic.tacticSeq, `Lean.Parser.Tactic.tacticSeq1Indented,
    `Lean.Parser.Tactic.tacticSuffices_, `Lean.Parser.Tactic.tacticTry_,
    `Lean.Parser.Tactic.unfold, `Lean.Parser.Tactic.«tacticNext_=>_»,
    `Lean.Parser.Tactic.«tactic_<;>_», `Lean.Parser.Term.anonymousCtor, `Lean.Parser.Term.app,
    `Lean.Parser.Term.arrow, `Lean.Parser.Term.attrInstance, `Lean.Parser.Term.attrKind,
    `Lean.Parser.Term.attributes, `Lean.Parser.Term.basicFun, `Lean.Parser.Term.binderDefault,
    `Lean.Parser.Term.borrowed, `Lean.Parser.Term.byTactic, `Lean.Parser.Term.byTactic',
    `Lean.Parser.Term.cdot, `Lean.Parser.Term.depArrow, `Lean.Parser.Term.do,
    `Lean.Parser.Term.doBreak, `Lean.Parser.Term.doCatch, `Lean.Parser.Term.doContinue,
    `Lean.Parser.Term.doExpr, `Lean.Parser.Term.doFinally, `Lean.Parser.Term.doFor,
    `Lean.Parser.Term.doForDecl, `Lean.Parser.Term.doIdDecl, `Lean.Parser.Term.doIf,
    `Lean.Parser.Term.doIfLet, `Lean.Parser.Term.doIfLetBind, `Lean.Parser.Term.doIfLetPure,
    `Lean.Parser.Term.doIfProp, `Lean.Parser.Term.doLet, `Lean.Parser.Term.doLetArrow,
    `Lean.Parser.Term.doLetElse, `Lean.Parser.Term.doLetRec, `Lean.Parser.Term.doMatch,
    `Lean.Parser.Term.doNested, `Lean.Parser.Term.doPatDecl, `Lean.Parser.Term.doReassign,
    `Lean.Parser.Term.doReassignArrow, `Lean.Parser.Term.doRepeat, `Lean.Parser.Term.doReturn,
    `Lean.Parser.Term.doSeqIndent, `Lean.Parser.Term.doSeqItem, `Lean.Parser.Term.doTry,
    `Lean.Parser.Term.doUnless, `Lean.Parser.Term.doWhile, `Lean.Parser.Term.dotIdent,
    `Lean.Parser.Term.doubleQuotedName, `Lean.Parser.Term.ellipsis, `Lean.Parser.Term.explicit,
    `Lean.Parser.Term.explicitBinder, `Lean.Parser.Term.forall, `Lean.Parser.Term.fromTerm,
    `Lean.Parser.Term.fun, `Lean.Parser.Term.have, `Lean.Parser.Term.hole,
    `Lean.Parser.Term.hygienicLParen, `Lean.Parser.Term.implicitBinder,
    `Lean.Parser.Term.inferInstanceAs, `Lean.Parser.Term.instBinder, `Lean.Parser.Term.let,
    `Lean.Parser.Term.letConfig, `Lean.Parser.Term.letDecl, `Lean.Parser.Term.letEqnsDecl,
    `Lean.Parser.Term.letId, `Lean.Parser.Term.letIdDecl, `Lean.Parser.Term.letIdDeclNoBinders,
    `Lean.Parser.Term.letPatDecl, `Lean.Parser.Term.letRecDecl, `Lean.Parser.Term.letRecDecls,
    `Lean.Parser.Term.letrec, `Lean.Parser.Term.match, `Lean.Parser.Term.matchAlt,
    `Lean.Parser.Term.matchAlts, `Lean.Parser.Term.matchAltsWhereDecls,
    `Lean.Parser.Term.matchDiscr, `Lean.Parser.Term.namedArgument, `Lean.Parser.Term.namedPattern,
    `Lean.Parser.Term.nestedAction, `Lean.Parser.Term.optEllipsis, `Lean.Parser.Term.paren,
    `Lean.Parser.Term.pipeProj, `Lean.Parser.Term.proj, `Lean.Parser.Term.prop,
    `Lean.Parser.Term.quotedName, `Lean.Parser.Term.show, `Lean.Parser.Term.structInst,
    `Lean.Parser.Term.structInstField, `Lean.Parser.Term.structInstFieldDef,
    `Lean.Parser.Term.structInstFieldEqns, `Lean.Parser.Term.structInstFields,
    `Lean.Parser.Term.structInstLVal, `Lean.Parser.Term.subst, `Lean.Parser.Term.sufficesDecl,
    `Lean.Parser.Term.syntheticHole, `Lean.Parser.Term.termFor, `Lean.Parser.Term.termReturn,
    `Lean.Parser.Term.termTry, `Lean.Parser.Term.termUnless, `Lean.Parser.Term.tuple,
    `Lean.Parser.Term.type, `Lean.Parser.Term.typeAscription, `Lean.Parser.Term.typeSpec,
    `Lean.Parser.Term.whereDecls, `Lean.Parser.Termination.decreasingBy,
    `Lean.Parser.Termination.suffix, `Lean.Parser.Termination.terminationBy, `Lean.binderIdent,
    `Lean.bracketedExplicitBinders, `Lean.cdot, `Lean.cdotTk, `Lean.deprecated,
    `Lean.explicitBinders, `Lean.includeStr, `Lean.unbracketedExplicitBinders,
    `Lean.«binderPred<_», `Lean.«binderPred∈_», `Lean.«term_Matches_|», `Lean.«term∀__,_»,
    `Lean.«term∃__,_», `List.«term_<+:_», `List.«term_<:+:_», `Std.Legacy.Range.«term[_:_:_]»,
    `Std.Legacy.Range.«term[_:_]», `antiquotNestedExpr, `char, `choice, `fieldIdx, `group,
    `hygieneInfo, `interpolatedStrKind, `interpolatedStrLitKind, `json.pseudo.antiquot, `name,
    `null, `num, `patternIgnore, `scientific, `str, `tacticFunext___, `tacticSimp_wf, `term!_,
    `termDepIfThenElse, `termIfLet, `termIfThenElse, `termS!_, `token.«⊢», `«tacticBy_cases_:_»,
    `«term#[_,]», `«term-_», `«term[_]», `«term_!=_», `«term_%_», `«term_&&&_», `«term_&&_»,
    `«term_*_», `«term_++_», `«term_+_», `«term_-_», `«term_/_», `«term_::_», `«term_<$>_»,
    `«term_<<<_», `«term_<_», `«term_<|>_», `«term_<|_», `«term_=<<_», `«term_==_», `«term_=_»,
    `«term_>>=_»,
    `«term_>>>_», `«term_>_», `«term_^^^_», `«term_^_», `«term__[_]'_», `«term__[_]_!»,
    `«term__[_]_?», `«term__[_]», `«term_|>_», `«term_||_», `«term_|||_», `«term_×_», `«term_↔_»,
    `«term_∈_», `«term_∉_», `«term_∘_», `«term_∧_», `«term_∨_», `«term_≠_», `«term_≤_», `«term_≥_»,
    `«term_⊕_», `«term{_}», `«term{}», `«term~~~_», `«term¬_», `«term‹_›», `«term∃_,_», `«term∅»]

/-- The kinds that give the file compiled code of its own, run only by the programs that link
it (an `unsafe` declaration and an `unsafe` term): such a file is pinned alone. -/
def ownKinds : Array Name := #[``Lean.Parser.Command.unsafe, ``Lean.Parser.Term.unsafe]

/-- The attribute names (`@[n]`, the simple form) a source that is not pinned may use: compiler
hints that change how a definition is compiled, not what it computes, and `match_pattern`. -/
def allowedAttrs : Array Name :=
  #[`inline, `noinline, `macro_inline, `always_inline, `match_pattern, `reducible, `irreducible,
    `semireducible]

/-- The attribute names that give the file compiled code of its own (`implemented_by`): such a
file is pinned alone. -/
def ownAttrs : Array Name := #[`implemented_by]

/-- The attributes that attach a declaration as the elaborator or macro of a syntax kind. -/
def elabAttrs : Array Name :=
  #[`term_elab, `command_elab, `tactic, `macro, `builtin_term_elab, `builtin_command_elab,
    `builtin_tactic, `builtin_macro]

/-- The classes a `deriving` clause may name: their handlers are the toolchain's. -/
def allowedDeriving : Array Name :=
  #[`Inhabited, `Nonempty, `Repr, `BEq, `DecidableEq, `Hashable, `Ord, `ToJson, `FromJson,
    `Lean.ToJson, `Lean.FromJson]

/-- The tactic configuration items (`+n`, `-n`) a source may use: `decide +kernel`. Not
`native`, which evaluates compiled code. -/
def allowedConfig : Array Name := #[`kernel]

/-- The options a `set_option` may set. -/
def allowedOptions : Array Name := #[`maxRecDepth, `maxHeartbeats]

/-- Identifier components refused anywhere: the constants by which a toolchain's kernel can
evaluate compiled code while it checks a declaration (`Lean.reduceBool`, `Lean.reduceNat` and the
axioms built on them). Lean 4.36 declares none of them (its `native_decide` evaluates in the
elaborator, and that tactic is not an allowed kind), so a use fails to elaborate; the scan
refuses them before any elaboration. -/
def refusedIdents : Array String :=
  #["reduceBool", "reduceNat", "ofReduceBool", "ofReduceNat", "trustCompiler"]

/-- Whether the name `v` may stand where a name ending in `mkRef` is written: only the exact
`IO.mkRef`. A walked declaration, field or constructor whose name ends in `mkRef` (in a namespace
`X.IO`, or one an `open` reaches) could take the place of the toolchain's `IO.mkRef` in
`initialize r : T ← IO.mkRef e`, whose action runs while every importer is built; so no walked
name may end in `mkRef`, and `IO.mkRef` then names the toolchain's. -/
def mkRefName? (v : Name) : Option String :=
  match v.eraseMacroScopes with
  | .str _ "mkRef" => if v.eraseMacroScopes == `IO.mkRef then none else
      some s!"the name `{v}` (no walked name but `IO.mkRef` may end in `mkRef`)"
  | _ => none

/-- Why a source must be pinned whole. -/
inductive Need where
  /-- Code that runs while modules are built, or a form the scan does not judge: the file is
  pinned, and so is every walked file it imports, whose code that build-time code can call. -/
  | build
  /-- Compiled code of the file's own (`unsafe`, `implemented_by`), which runs only in the
  programs that link it: the file alone is pinned. -/
  | own
  deriving BEq, Repr, Inhabited

/-- One use of a form that makes a file one that must be pinned. -/
structure Use where
  /-- The line (1-based). -/
  line : Nat
  /-- What was found. -/
  what : String
  /-- Whether the file alone or the file with its imports must be pinned. -/
  need : Need
  /-- Whether the use leaves the parser tables of importers as `Read.syntaxes` says: an
  atom-only `syntax` declaration, an elaborator attribute naming one of the file's, or the
  `public` visibility modifier in the pinned driver. -/
  parseSafe : Bool := false
  deriving Inhabited

/-- A global `syntax` declaration whose pattern is atoms only, as `syntax (name := k) "a%" :
term` declares: the one form of syntax the scan reads exactly (the parser that `lean` builds for
it is `leadingNode kind prec` of the atoms in order). -/
structure AtomSyntax where
  /-- The syntax kind (the declared name, with the namespace at its declaration). -/
  kind : Name
  /-- The category. -/
  cat : Name
  /-- The atoms, in order. -/
  atoms : Array String
  /-- The precedence (`maxPrec` unless given). -/
  prec : Nat
  /-- The priority (1000 unless given). -/
  prio : Nat
  deriving BEq, Hashable, Inhabited

/-- What the scan reads from one source. -/
structure Read where
  /-- The uses that make the file one that must be pinned. -/
  uses : Array Use := #[]
  /-- Faults that a pin does not lift: a header the scan does not read. -/
  faults : Array String := #[]
  /-- The `initialize` commands. -/
  inits : Nat := 0
  /-- The `builtin_initialize` commands. -/
  builtinInits : Nat := 0
  /-- `initialize` commands not of the form `initialize r : T ← IO.mkRef e`: line and why. -/
  initFaults : Array (Nat × String) := #[]
  /-- Each `extern` attribute: its line and its C symbols (`none` for an entry with inline C
  code or an attribute with no symbol). -/
  externs : Array (Nat × Array (Option String)) := #[]
  /-- The names of `open` (simple and scoped forms) and every prefix of a `namespace` name. -/
  opens : Array Name := #[]
  /-- The atom-only syntax the file declares. -/
  syntaxes : Array AtomSyntax := #[]
  /-- The elaborator attributes' kinds (`@[term_elab k]`): the identifiers as written. -/
  elabKinds : Array Name := #[]
  /-- The kinds of `syntax (name := k)` declarations, as written. -/
  syntaxNames : Array Name := #[]
  /-- The current namespace while the commands are read. -/
  ns : Name := .anonymous
  /-- The namespaces opened by `namespace` and `section`, innermost first. -/
  scopes : List Name := []
  deriving Inhabited

/-- Mutations of the scan for its self-test: each switches one rule off, and a plant must then
pass that the real scan refuses. -/
structure Mutation where
  /-- Do not read the command after `… in`. -/
  noIn : Bool := false
  /-- Allow every command kind. -/
  anyCommand : Bool := false
  /-- Allow every attribute. -/
  anyAttr : Bool := false
  /-- Do not read inside terms and tactics. -/
  noTerms : Bool := false
  /-- Do not refuse identifiers. -/
  noIdents : Bool := false
  /-- Do not check the toolchain's scoped syntax. -/
  noScoped : Bool := false
  /-- Do not add the pinned files' syntax to their importers' parser. -/
  noImportedSyntax : Bool := false
  /-- Do not refuse a declared or aliased name that ends in `mkRef`. -/
  noDeclaredNames : Bool := false
  deriving Inhabited

/-- The line of `stx` in `fm`, or `dflt` when it has no position. -/
def lineOf (fm : FileMap) (stx : Syntax) (dflt : Nat) : Nat :=
  match stx.getPos? with
  | some p => (fm.toPosition p).line
  | none => dflt

/-- Whether `k` names a kind of the term or tactic categories (for the mutation `noTerms`). -/
def isTermKind (k : Name) : Bool :=
  (`Lean.Parser.Term).isPrefixOf k || (`Lean.Parser.Tactic).isPrefixOf k

/-- The identifier arguments of a node, in order. -/
partial def identsIn (stx : Syntax) : Array Name :=
  match stx with
  | .ident _ _ v _ => #[v]
  | .node _ _ args => args.foldl (· ++ identsIn ·) #[]
  | _ => #[]

/-- Whether `stx` holds a node of one of `ks`. -/
partial def holdsKind (ks : Array Name) (stx : Syntax) : Bool :=
  match stx with
  | .node _ k args => ks.contains k || args.any (holdsKind ks)
  | _ => false

/-- Why the `initialize` command `stx` (its keyword `initialize`) is not
`initialize r : T ← IO.mkRef e` with no action in `e` (no `do`, no `←`), or `none`. Such an
initializer runs when a module that imports its module is built: it allocates a reference and
evaluates the pure term `e`. -/
def initShape? (stx : Syntax) : Option String :=
  let binder := stx[2]
  let body := stx[3]
  if binder.getNumArgs == 0 then
    some "an initializer that is not `initialize r : T ← IO.mkRef e`"
  else
    let items := (body[0]).getArgs
    match items with
    | #[item] =>
      let elem := item[0]
      if elem.getKind != ``Lean.Parser.Term.doExpr then
        some "an initializer whose action is not `IO.mkRef e`"
      else
        let t := elem[0]
        let fnOk := t.getKind == ``Lean.Parser.Term.app && t[0].isIdent &&
          t[0].getId == `IO.mkRef && t[1].getNumArgs == 1
        if !fnOk then some "an initializer whose action is not `IO.mkRef e`"
        else if holdsKind #[``Lean.Parser.Term.do, ``Lean.Parser.Term.nestedAction] t[1] then
          some "an initializer whose term `e` holds `do` or `←`, so it runs an action"
        else none
    | _ => some "an initializer whose action is not `IO.mkRef e`"

/-- The C symbols of the `extern` attribute `stx`: per entry its string, or `none` for an entry
with inline C code; `#[none]` for an attribute with no entry (the symbol is then the compiler's
name of the declaration). -/
def externSyms (stx : Syntax) : Array (Option String) :=
  let entries := stx[1].getArgs
  if entries.isEmpty then #[none] else
  entries.map fun e =>
    if e[1].getNumArgs > 0 then none else e[2].isStrLit?

/-- The atom-only syntax declared by the `syntax` command `stx` in namespace `ns`, or `none` when
it is not global or its pattern holds anything but atoms. -/
def atomSyntax? (ns : Name) (stx : Syntax) : Option AtomSyntax := do
  -- `syntax`: docComment? attributes? attrKind "syntax" prec? namedName? namedPrio? items ":" cat
  guard (stx[1].getNumArgs == 0 && stx[2][0].getNumArgs == 0)
  let named := stx[5]
  guard (named.getNumArgs > 0)
  let name := named[0][3].getId
  let items := stx[7].getArgs
  guard (!items.isEmpty)
  let atoms ← items.mapM fun i => do
    guard (i.getKind == ``Lean.Parser.Syntax.atom)
    i[0].isStrLit?
  let prec ← if stx[4].getNumArgs == 0 then some maxPrec else stx[4][0][1].isNatLit?
  let prio ← if stx[6].getNumArgs == 0 then some 1000 else stx[6][0][3].isNatLit?
  return { kind := ns ++ name, cat := stx[9].getId, atoms, prec, prio }

/-- Judges one node kind: `none` when allowed, else why the file must be pinned. -/
def judgeKind (mu : Mutation) (k : Name) : Option Need :=
  if allowedKinds.contains k then none
  else if mu.anyCommand && (`Lean.Parser.Command).isPrefixOf k then none
  else if mu.anyAttr && (`Lean.Parser.Attr).isPrefixOf k then none
  else if ownKinds.contains k then some .own
  else some .build

/-- Records a use (`parseSafe`: see `Use.parseSafe`). -/
def addUse (line : Nat) (what : String) (need : Need) (parseSafe := false) : StateM Read Unit :=
  modify fun r => { r with uses := r.uses.push { line, what, need, parseSafe } }

/-- Reads one syntax tree of a command (see the module docstring): every node kind, attribute,
`deriving` class, configuration item, option and identifier, the `initialize` and `extern`
forms, the names a file may open, and its syntax declarations. `line` is the line of the
nearest node with a position. `declared`: `stx` is inside a declared or aliased name, whose
`mkRef` ending the rule of declared names judges (so the identifier rule judges only names that
are used). -/
partial def walk (mu : Mutation) (fm : FileMap) (line : Nat) (stx : Syntax)
    (declared : Bool := false) (driver := false) : StateM Read Unit := do
  match stx with
  | .ident _ _ v _ =>
    if !mu.noIdents then
      if let some c := v.components.find? fun c => refusedIdents.contains c.toString then
        addUse line s!"the identifier `{v}` (`{c}` evaluates compiled code in the kernel)" .build
      if !declared then
        if let some why := mkRefName? v then addUse line why .build
  | .node _ k args =>
    let line := lineOf fm stx line
    if k == ``Lean.Parser.Command.syntax then
      let r ← get
      let atom := atomSyntax? r.ns stx
      addUse line s!"a node of kind `{k}`" .build (parseSafe := atom.isSome)
      if let some s := atom then
        modify fun r => { r with syntaxes := r.syntaxes.push s,
                                 syntaxNames := r.syntaxNames.push stx[5][0][3].getId }
      -- the pattern's atoms are read by `atomSyntax?`, not judged as nodes
      return
    if let some need := judgeKind mu k then
      -- a use of the file's own atom-only syntax runs the elaborator the file attaches to it
      let own := (← get).syntaxes.any (·.kind == k)
      let visibility := driver && k == ``Lean.Parser.Command.public
      addUse line s!"a node of kind `{k}`" need (parseSafe := own || visibility)
    if k == ``Lean.Parser.Attr.simple && !mu.anyAttr then
      let n := args[0]!.getId.eraseMacroScopes
      if ownAttrs.contains n then addUse line s!"the attribute `{n}`" .own
      else if elabAttrs.contains n then
        addUse line s!"the attribute `{n}`" .build (parseSafe := true)
        modify fun r => { r with elabKinds := r.elabKinds ++ identsIn args[1]! }
      else if !allowedAttrs.contains n then addUse line s!"the attribute `{n}`" .build
    -- a declared name, or an alias, that ends in `mkRef` (`def IO.mkRef` in a namespace)
    let declNode := k == ``Lean.Parser.Command.declId || k == ``Lean.Parser.Command.export ||
      k == ``Lean.Parser.Command.openRenamingItem
    if !mu.noDeclaredNames && declNode then
      for n in identsIn stx do
        if let .str _ "mkRef" := n.eraseMacroScopes then
          addUse line s!"the declared or aliased name `{n}` (no walked name may end in `mkRef`)"
            .build
    if k == ``Lean.Parser.Command.derivingClass then
      for n in identsIn stx do
        unless allowedDeriving.contains n do addUse line s!"`deriving {n}`" .build
    if k == ``Lean.Parser.Tactic.posConfigItem || k == ``Lean.Parser.Tactic.negConfigItem then
      for n in identsIn stx do
        unless allowedConfig.contains n do addUse line s!"the configuration item `{n}`" .build
    if k == ``Lean.Parser.Command.set_option then
      let n := args[1]!.getId
      unless allowedOptions.contains n do addUse line s!"the option `{n}`" .build
    if k == ``Lean.Parser.Command.initialize then
      if args[1]![0]!.getAtomVal.trimAscii.toString == "builtin_initialize" then
        modify fun r => { r with builtinInits := r.builtinInits + 1 }
      else
        modify fun r => { r with inits := r.inits + 1 }
        if let some why := initShape? stx then
          modify fun r => { r with initFaults := r.initFaults.push (line, why) }
    if k == ``Lean.Parser.Attr.extern then
      modify fun r => { r with externs := r.externs.push (line, externSyms stx) }
    if k == ``Lean.Parser.Command.openSimple then
      modify fun r => { r with opens := r.opens ++ identsIn args[0]! }
    if k == ``Lean.Parser.Command.openScoped then
      modify fun r => { r with opens := r.opens ++ identsIn args[1]! }
    if k == ``Lean.Parser.Command.namespace then
      let n := args[1]!.getId
      let pre := (n.components.toArray.mapIdx fun i _ =>
        (n.components.take (i + 1)).foldl (· ++ ·) .anonymous)
      modify fun r => { r with opens := r.opens ++ pre }
    if mu.noTerms && isTermKind k then return
    let args := if mu.noIn && k == ``Lean.Parser.Command.in then args.extract 0 2 else args
    for a in args do walk mu fm line a (declared || declNode) driver
  | _ => pure ()

/-- Tracks the namespace across a top-level command (`namespace`, `section`, `end`), as the
elaborator does, for the kind names of the file's syntax declarations. -/
def track (stx : Syntax) : StateM Read Unit := do
  let k := stx.getKind
  if k == ``Lean.Parser.Command.namespace then
    let n := stx[1].getId
    modify fun r => { r with ns := r.ns ++ n, scopes := (r.ns ++ n) :: r.scopes }
  else if k == ``Lean.Parser.Command.section then
    modify fun r => { r with scopes := r.ns :: r.scopes }
  else if k == ``Lean.Parser.Command.end then
    modify fun r => match r.scopes with
      | _ :: rest => { r with scopes := rest, ns := rest.headD .anonymous }
      | [] => r

/-! ## The parser's environment -/

/-- The toolchain's parser data: an environment that imports toolchain modules only, without
extensions (`importModules` with `loadExts := false`: no initializer and no extension of any
module runs), and per module its parser entries and its imports. -/
structure ParseEnv where
  /-- The environment. -/
  env : Environment
  /-- Each module's index. -/
  index : Std.HashMap Name Nat
  /-- Each module's parser entries. -/
  entries : Array (Array (ScopedEnvExtension.Entry ParserExtension.OLeanEntry))
  /-- Each module's imports, in header order. -/
  imports : Std.HashMap Name (Array Name)
  /-- The fixed driver imports at exported visibility, separate from ordinary imports.
  Repeated body checks share the same mapped toolchain files. -/
  driverEnv : IO.Ref (Option Environment)
  /-- Environments by the exact sequence of contributing modules and walked atom declarations. -/
  cache : IO.Ref (Std.HashMap (Array (Name × Array AtomSyntax))
    (Environment × Array (Name × Array ParserExtension.Entry)))

/-- The parser data of the toolchain modules `mods` and everything they import. -/
def ParseEnv.load (mods : Array Name) : IO ParseEnv := do
  let lib ← IO.FS.realPath ((← findSysroot) / "lib" / "lean")
  for m in mods do
    let p ← IO.FS.realPath (← findOLean m)
    unless p.toString.startsWith (lib.toString ++ "/") do
      throw <| IO.userError s!"{m} is outside the pinned toolchain"
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := false)
  let names := env.header.moduleNames
  let index : Std.HashMap Name Nat := names.size.fold (init := {}) fun i _ m => m.insert names[i] i
  let entries := (Array.range names.size).map fun i => parserExtension.ext.getModuleEntries env i
  let mut imports := {}
  for m in names, data in env.header.moduleData do
    imports := imports.insert m (data.imports.map (·.module))
  return { env, index, entries, imports, driverEnv := ← IO.mkRef none, cache := ← IO.mkRef {} }

private def installParsers (base : Environment)
    (entries : Array (Array (ScopedEnvExtension.Entry ParserExtension.OLeanEntry)))
    (resume := false) (trace? : Option (IO.Ref (Array ParserExtension.Entry)) := none) :
    IO (Environment × Array (Name × Array ParserExtension.Entry)) := do
  let d := parserExtension.descr
  let d := if resume then { d with mkInitial := pure (parserExtension.getState base) } else d
  let d := match trace? with
    | none => d
    | some ref => { d with ofOLeanEntry := fun s e => do
        let b ← d.ofOLeanEntry s e
        ref.modify (·.push b)
        return b }
  let stack ← (ScopedEnvExtension.addImportedFn d entries).run
    { env := base, opts := {} }
  let mut scopes := stack.scopedEntries
  if resume then
    scopes := (parserExtension.ext.getState base).scopedEntries
    for (ns, es) in stack.scopedEntries.map.toList do
      for e in es.toArray do scopes := scopes.insert ns e
  let stack := { stack with scopedEntries := scopes }
  let env := parserExtension.ext.modifyState (log := .unlogged) base fun _ => stack
  let scopedEs := stack.scopedEntries.map.toList.toArray.map fun (n, bs) => (n, bs.toArray)
  return (env, scopedEs)

/-- The precise pinned CLI imports. The two implicit imports of `Init` differ in meta status.
Only the CLI main module provides its private declarations. -/
def driverImports : Array Import :=
  #[{ module := `Init }, { module := `Init, isMeta := true },
    { module := `Lake.CLI.Main, isExported := false, importAll := true }] ++
  #[`Lake.DSL, `Lake.Build.Module, `Lake.Build.Run, `Lake.Build.Target.Fetch, `Lake.CLI.Build,
    `Lake.CLI.Actions, `Lake.CLI.Samply, `Lake.CLI.Serve, `Lake.CLI.Help, `Lake.Load.Package,
    `Lake.Load.Workspace, `Lake.Util.MainM, `Lake.Util.Cli, `Lake.Util.IO].map fun m =>
      { module := m, isExported := false }

/-- The driver uses the module system. Import the exact sequence at the frontend's non-server
level so Lean selects the visible parser entries, including those of `import all`. Check the
entire resulting import closure against both the toolchain's library and the walked graph's
toolchain environment. No module initializer runs. -/
def ParseEnv.driverTables (pe : ParseEnv)
    (trace? : Option (IO.Ref (Array ParserExtension.Entry)) := none) :
    IO (Environment × Array (Name × Array ParserExtension.Entry)) := do
  let env ← match ← pe.driverEnv.get with
    | some env => pure env
    | none => do
      let env ← importModules driverImports {} (loadExts := false) (level := .exported)
      pe.driverEnv.set (some env)
      pure env
  let lib ← IO.FS.realPath ((← findSysroot) / "lib" / "lean")
  for m in env.header.moduleNames do
    let p ← IO.FS.realPath (← findOLean m)
    unless pe.index.contains m && p.toString.startsWith (lib.toString ++ "/") do
      throw <| IO.userError s!"CadEntry.Driver: {m} is outside the pinned toolchain"
  let entries := (Array.range env.header.moduleNames.size).map fun i =>
    parserExtension.ext.getModuleEntries env i
  installParsers env entries (trace? := trace?)

/-- Adds the atom-only syntax `s` to the parser tables of `env`, as `lean` adds the parser it
compiles from the declaration: its tokens, its kind, and the leading parser
`leadingNode s.kind s.prec` of the atoms in category `s.cat`. -/
def addAtomSyntax (env : Environment) (s : AtomSyntax)
    (trace? : Option (IO.Ref (Array ParserExtension.Entry)) := none) : IO Environment := do
  let cats := (parserExtension.getState env).categories
  -- as `Lean.Elab.Command.elabSyntax`: in a category whose identifiers may also be read as
  -- keywords (`tactic`), the first atom is a non-reserved symbol
  let nonReserved := match cats.find? s.cat with
    | some c => match c.behavior with
      | .default => false
      | _ => true
    | none => false
  let descr := s.atoms.foldl (init := (none : Option ParserDescr)) fun acc a =>
    some (match acc with
      | none => if nonReserved then ParserDescr.nonReservedSymbol a false else ParserDescr.symbol a
      | some d => ParserDescr.binary `andthen d (ParserDescr.symbol a))
  let some body := descr | return env
  let d := ParserDescr.node s.kind s.prec body
  let p ← (compileParserDescr cats d).run { env, opts := {} }
  let tokens := p.info.collectTokens []
  let entries : Array ParserExtension.Entry := (tokens.toArray.map (.token ·)) ++
    #[.kind s.kind, .parser s.cat s.kind true p s.prio]
  if let some ref := trace? then ref.modify (· ++ entries)
  return entries.foldl (init := env) fun acc e =>
    parserExtension.modifyState acc (ParserExtension.addEntryImpl · e)

/-- Install the parser entries in a source's import order. A walked module contributes only
its atom syntax. Resume Lean's import function with the resulting global state after each such
module. The parser extension has an identity finalizer. Keep each segment's scoped entries in
order for `inertFor`. The self-test can record the decoded entries. -/
def ParseEnv.envFor (pe : ParseEnv) (order : Array (Name × Array AtomSyntax))
    (trace? : Option (IO.Ref (Array ParserExtension.Entry)) := none) :
    IO (Environment × Array (Name × Array ParserExtension.Entry)) := do
  if let some e := (← pe.cache.get)[order]? then return e
  let mut env := pe.env
  let mut pending := #[]
  let mut resume := false
  for (m, atoms) in order do
    if atoms.isEmpty then
      let some i := pe.index[m]? | throw <| IO.userError s!"missing toolchain import {m}"
      pending := pending.push pe.entries[i]!
    else
      let (next, _) ← installParsers env pending resume trace?
      env := next
      pending := #[]
      resume := true
      for s in atoms do env ← addAtomSyntax env s trace?
  let result ← installParsers env pending resume trace?
  pe.cache.modify (·.insert order result)
  return result

/-! ## Reading a source -/

/-- The first tokens by which Lean's parser indexes a parser that starts with a token class,
not with a word (`Lean.Parser.mkAtomicInfo`): an identifier, a number of each kind, a string, a
character, a name literal and a field index. A parser indexed by one of them is tried at every
token of its class, whatever the text, so `inertFor` never takes such a first token as absent. -/
def tokenClasses : Array String :=
  #["ident", "num", "hexnum", "scientific", "str", "char", "name", "fieldIdx"]

/-- Whether the scoped entries `es` are inert for the source `text` in a parser whose token
table is `tokens`: every token they add is in `tokens` already or occurs nowhere in `text`, and
every parser among them is indexed by first tokens that are words (not `tokenClasses`) none of
which occurs in `text`. Lean's parser
tries an indexed parser only at one of its first tokens, and a token changes how text is split
only where it occurs, so whether `lean` activates the entries or not, the file parses the same. -/
def inertFor (text : String) (tokens : TokenTable) (es : Array ParserExtension.Entry) : Bool :=
  let absent (t : String) : Bool := (text.splitOn t).length ≤ 1
  es.all fun e =>
    match e with
    | .token t => (tokens.find? t).isSome || absent t
    | .kind _ => true
    | .category .. => false
    | .parser _ _ _ p _ =>
      match p.info.firstTokens with
      | .tokens ts => !ts.isEmpty && ts.all fun t => !tokenClasses.contains t && absent t
      | _ => false

/-- Whether a file that opens the names `opens` (by `open` or as `namespace` prefixes) may make
the namespace `ns` active: some opened name is a suffix of `ns` (by components). Lean resolves an
opened name against the current namespace's prefixes and the namespaces opened before, so the
namespace it activates ends with the name; this over-approximates. -/
def mayActivate (opens : Array Name) (ns : Name) : Bool :=
  let nc := ns.components
  opens.any fun o =>
    let oc := (o.replacePrefix `_root_ .anonymous).components
    !oc.isEmpty && oc.length ≤ nc.length && nc.drop (nc.length - oc.length) == oc

/-- Reads the source `text` (file `path`): the header with both of Lean's header readers, then
every command with the toolchain's parser in `env` (the toolchain's tables for this file, with
the pinned syntax it imports), walking each tree, with the toolchain's scoped entries
for this file (`scopedEs`). Check the ordered names against the supplied graph (`imports?`).
The pinned driver has separate tables and an exact module header. Returns what was read. -/
def read (mu : Mutation) (env : Environment)
    (scopedEs : Array (Name × Array ParserExtension.Entry)) (path text : String)
    (driver := false) (imports? : Option (Array Name) := none) : IO Read := do
  let mut r : Read := {}
  if text.startsWith "#lang" then
    return { r with faults := #["a `#lang` line, which the scan does not read"] }
  let ictx := mkInputContext text path
  let (hdr, st, msgs) ← parseHeader ictx
  if !driver && hdr.raw[0].getNumArgs > 0 then
    return { r with faults := #["a module of the module system, which the scan does not read"] }
  let fast ← (Lean.parseImports' text path).toBaseIO
  let (full, _, headerMsgs) ← Lean.Elab.parseImports text path
  match fast with
  | .error e => r := { r with faults := r.faults.push s!"Lake cannot read the header: {e}" }
  | .ok h =>
    if driver then
      unless h.isModule && Lean.Elab.HeaderSyntax.isModule hdr && msgs.toList.isEmpty &&
          headerMsgs.toList.isEmpty && h.imports == driverImports && full == driverImports &&
          Lean.Elab.headerToImports hdr == driverImports do
        return { r with faults := #["unexpected Lake driver header"] }
      let u : Use := { line := 1, need := .own, what := "the pinned Lake driver module" }
      r := { r with uses := r.uses.push u }
    unless h.imports == full && full == Lean.Elab.headerToImports hdr do
      r := { r with faults := r.faults.push "Lake's header reader and the frontend's disagree" }
    if let some expected := imports? then
      unless h.imports.map (·.module) == expected do
        return { r with faults := r.faults.push "imports differ from the ordered graph" }
  for m in msgs.toList do
    let why ← m.data.toString
    let u : Use := { line := m.pos.line, need := .build, what := s!"a header that does not \
      parse: {why}" }
    r := { r with uses := r.uses.push u }
  let mut env := env
  let mut st := st
  let mut msgs : MessageLog := {}
  let mut seen := 0
  repeat
    let (stx, st', msgs') := parseCommand ictx { env, options := {} } st msgs
    st := st'
    msgs := msgs'
    for m in msgs.toList.drop seen do
      let why ← m.data.toString
      let u : Use := { line := m.pos.line, need := .build, what := s!"text that the \
        toolchain's parser does not read: {why}" }
      r := { r with uses := r.uses.push u }
    seen := msgs.toList.length
    if stx.getKind == ``Lean.Parser.Command.eoi then break
    let before := r.syntaxes.size
    let ((), r') := (walk mu ictx.fileMap 1 stx (driver := driver) *> track stx).run r
    r := r'
    for s in r.syntaxes.extract before r.syntaxes.size do
      env ← addAtomSyntax env s
  unless mu.noScoped do
    for (ns, es) in scopedEs do
      if mayActivate r.opens ns && !inertFor text (parserExtension.getState env).tokens es then
        let u : Use := { line := 1, need := .build, what := s!"text that may parse otherwise \
          with the scoped syntax of `{ns}`, which an `open` or `namespace` of the file can make \
          active" }
        r := { r with uses := r.uses.push u }
  return r

/-- Whether a file read as `r` may change how its importers parse in another way than by its
atom-only syntax (`Read.syntaxes`): a use that may write the parser tables (every use of the
build-time kind but those marked `Use.parseSafe`), or an elaborator attribute that names a kind
that is not one of the file's own syntax declarations. -/
def Read.openSyntax (r : Read) : Bool :=
  r.uses.any (fun u => u.need == .build && !u.parseSafe) ||
    r.elabKinds.any (!r.syntaxNames.contains ·)

end ProofsCheck.Parse
