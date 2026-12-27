/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Regex
import LeanTests.Support.Check
import LeanTests.Support.Timing

/-!
# Regular-expression engine tests

The regular-expression engine (`Ideil/Core/Regex.lean`): a table of patterns against lines (match
columns), the replacement expansion, the errors, and the time bounds of the patterns that make a
backtracking engine blow up. Run from `LeanTests/Gui.lean`'s `main`.
-/

namespace RegexEngine

open Ideil.Core
open LeanTests.Support (Check)

/-- `(pattern, case-sensitive, line, expected (start, stop) columns)`. -/
def table : Array (String × Bool × String × Array (Nat × Nat)) := #[
  -- literals
  ("abc", true, "xabcabc", #[(1, 4), (4, 7)]),
  ("abc", true, "ABC abc", #[(4, 7)]),
  ("abc", false, "ABC abc", #[(0, 3), (4, 7)]),
  ("aa", true, "aaaa", #[(0, 2), (2, 4)]),
  ("x", true, "", #[]),
  ("", true, "ab", #[(0, 0), (1, 1), (2, 2)]),
  -- dot
  ("a.c", true, "abc a-c ac", #[(0, 3), (4, 7)]),
  (".", true, "αβ", #[(0, 1), (1, 2)]),
  -- classes
  ("[abc]+", true, "xxbcaxa", #[(2, 5), (6, 7)]),
  ("[a-z]+", true, "Hello World", #[(1, 5), (7, 11)]),
  ("[a-z]+", false, "Hello World", #[(0, 5), (6, 11)]),
  ("[^a-z ]", true, "ab C d1", #[(3, 4), (6, 7)]),
  ("[A-Z]", false, "q", #[(0, 1)]),
  ("[^a]", false, "A", #[]),
  ("[a-]", true, "-a", #[(0, 1), (1, 2)]),
  ("[-a]", true, "b-", #[(1, 2)]),
  ("[]]", true, "]", #[]),
  ("[]a]", true, "]a", #[]),
  ("[^]", true, "ab", #[(0, 1), (1, 2)]),
  ("[\\d.]+", true, "v1.25x", #[(1, 5)]),
  ("[\\w-]+", true, "a-b c", #[(0, 3), (4, 5)]),
  ("[\\]]", true, "a]", #[(1, 2)]),
  ("[α-ω]+", true, "xαβγy", #[(1, 4)]),
  -- escapes and shorthand classes
  ("\\d+", true, "a12b345", #[(1, 3), (4, 7)]),
  ("\\D+", true, "a12b", #[(0, 1), (3, 4)]),
  ("\\w+", true, "foo_bar baz9", #[(0, 7), (8, 12)]),
  ("\\W", true, "a b-c", #[(1, 2), (3, 4)]),
  ("\\s+", true, "a \t b", #[(1, 4)]),
  ("\\S+", true, " ab  c", #[(1, 3), (5, 6)]),
  ("\\.", true, "a.b", #[(1, 2)]),
  ("\\(x\\)", true, "f(x)", #[(1, 4)]),
  ("\\t", true, "a\tb", #[(1, 2)]),
  ("\\x41", true, "BA", #[(1, 2)]),
  ("\\u03b1", true, "aα", #[(1, 2)]),
  ("\\u{1F600}", true, "x😀", #[(1, 2)]),
  ("a\\/b", true, "a/b", #[(0, 3)]),
  ("\\$", true, "x$", #[(1, 2)]),
  -- anchors and boundaries
  ("^a", true, "aa", #[(0, 1)]),
  ("a$", true, "aa", #[(1, 2)]),
  ("^$", true, "", #[(0, 0)]),
  ("^", true, "ab", #[(0, 0)]),
  ("\\bfoo\\b", true, "foo foobar xfoo foo", #[(0, 3), (16, 19)]),
  ("\\Boo", true, "foo oo", #[(1, 3)]),
  -- groups and alternation
  ("(ab)+", true, "abababx", #[(0, 6)]),
  ("(?:ab)+c", true, "ababc", #[(0, 5)]),
  ("cat|dog", true, "dog cat", #[(0, 3), (4, 7)]),
  ("a|ab", true, "ab", #[(0, 1)]),
  ("ab|a", true, "ab", #[(0, 2)]),
  ("(a|b)*c", true, "abac", #[(0, 4)]),
  ("x(|y)z", true, "xz xyz", #[(0, 2), (3, 6)]),
  -- repetition
  ("a*", true, "baa", #[(0, 0), (1, 3), (3, 3)]),
  ("a+", true, "baab", #[(1, 3)]),
  ("ab?c", true, "ac abc abbc", #[(0, 2), (3, 6)]),
  ("a{2}", true, "aaaaa", #[(0, 2), (2, 4)]),
  ("a{2,}", true, "a aa aaaa", #[(2, 4), (5, 9)]),
  ("a{1,2}", true, "aaa", #[(0, 2), (2, 3)]),
  ("a{0}b", true, "ab", #[(1, 2)]),
  ("a{,2}", true, "a{,2}", #[(0, 5)]),
  ("x{", true, "x{", #[(0, 2)]),
  ("a}", true, "a}", #[(0, 2)]),
  -- lazy
  ("a+?", true, "aaa", #[(0, 1), (1, 2), (2, 3)]),
  ("<.*?>", true, "<a><b>", #[(0, 3), (3, 6)]),
  ("<.*>", true, "<a><b>", #[(0, 6)]),
  ("a{2,3}?", true, "aaaa", #[(0, 2), (2, 4)]),
  ("a??b", true, "ab", #[(0, 2)]),
  -- Lean-flavoured
  ("theorem \\w+", true, "theorem foo_bar : P", #[(0, 15)]),
  ("Nat\\.\\w+", true, "Nat.succ_le Nat.add", #[(0, 11), (12, 19)]),
  ("∀ \\w+,", true, "∀ x, ∀ y,", #[(0, 4), (5, 9)]),
  ("[⊢→↦]", true, "a → b ⊢ c", #[(2, 3), (6, 7)]),
  -- case folding beyond ASCII
  ("é", false, "É é", #[(0, 1), (2, 3)]),
  ("Σ", false, "σ", #[(0, 1)]),
  ("é", true, "É é", #[(2, 3)])]

/-- `(pattern, error expected)` -/
def errors : Array (String × String) := #[
  ("(", "missing )"), ("a)", "unmatched )"), ("[a", "missing ]"), ("*a", "nothing to repeat"),
  ("a**", "nothing to repeat"), ("a\\", "trailing \\"), ("[z-a]", "bad range z-a"),
  ("\\1", "backreferences are not supported"), ("(a)\\1", "backreferences are not supported"),
  ("(?=a)", "lookahead is not supported"),
  ("(?<n>a)", "lookbehind and named groups are not supported"),
  ("a{3,1}", "bad repeat 3,1"), ("a{1001}", "repeat count over 1000"),
  ("\\p{L}", "unknown escape \\p"),
  ("\\xZZ", "bad \\x escape"), ("^*", "nothing to repeat"), ("{2}", "nothing to repeat"),
  ("(?x)", "bad (? group"), ("((a{1000}){1000}){1000}", "pattern too large")]

private def showE (e : Except String Regex) : String :=
  match e with | .ok _ => "ok" | .error m => m

/-- The CPU time `f` takes (forced through its result's size), so a loaded machine does
not fail a bound; the wall time when the CPU time is unknown. -/
def timeMs (f : Unit → Nat) : IO (LeanTests.Support.Span × Nat) := do
  let (n, ms, _) ← LeanTests.Support.timedPure f
  return (ms, n)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- the table
  let mut bad : Array String := #[]
  for (pat, cs, line, want) in table do
    match Regex.compile pat cs with
    | .error e => bad := bad.push s!"{pat}: error {e}"
    | .ok r =>
      let got := (r.findAll line).1
      if got != want then bad := bad.push s!"{pat} on {line}: {got} (want {want})"
  check s!"regex: {table.size} table cases match as JavaScript does" (bad.isEmpty) s!"{bad}"
  -- the errors
  let mut badE : Array String := #[]
  for (pat, want) in errors do
    let got := showE (Regex.compile pat true)
    if got != want then badE := badE.push s!"{pat}: {got} (want {want})"
  check s!"regex: {errors.size} invalid patterns give their message" (badE.isEmpty) s!"{badE}"
  -- groups as deep as the pattern is long: the parser's depth covers every pattern
  let deep (n k : Nat) := "".pushn '(' n ++ "".pushn ')' k
  check "regex: nested groups are parsed however deep, and one that is open is missing its )"
    ([1, 2, 7, 100].all fun n => showE (Regex.compile (deep n n) true) == "ok" &&
      showE (Regex.compile (deep n 0) true) == "missing )" &&
      showE (Regex.compile (deep n (n - 1)) true) == "missing )" &&
      showE (Regex.compile (deep n (n + 1)) true) == "unmatched )") ""
  -- captures and expansion
  let some r := (Regex.compile "(\\w+)=(\\d+)?" true).toOption | check "regex compile" false ""
  let ms := r.allMatches "a=1 b="
  check "regex: groups, an unmatched group is none"
    (ms.map (·.groups) == #[#[some "a=1", some "a", some "1"], #[some "b=", some "b", none]])
        s!"{repr ms}"
  let exp (pat line repl : String) : String :=
    match Regex.compile pat true with
    | .ok r => ((r.allMatches line)[0]?.map fun m => r.expand m repl).getD "<no match>"
    | .error e => e
  check "expand: $1 $2 swap" (exp "(\\w+) (\\w+)" "hello world" "$2 $1" == "world hello") ""
  check "expand: $& and $0 the whole match" (exp "b+" "abbc" "[$&|$0]" == "[bb|bb]") ""
  check "expand: $$ is a dollar, a lone $ stays" (exp "x" "x" "$$ $ $z" == "$ $ $z") ""
  check "expand: $3 with two groups is literal" (exp "(a)(b)" "ab" "$3$1" == "$3a") ""
  check "expand: $10 with one group is $1 then 0" (exp "(a)" "a" "$10" == "a0") ""
  check "expand: $12 with twelve groups is group 12"
    (exp "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)" "abcdefghijkl" "$12" == "l") ""
  check "expand: an unmatched group is empty" (exp "a(x)?" "a" "[$1]" == "[]") ""
  check "matchAt?: the match at a column with its length"
    ((r.matchAt? "a=1 bb=22" 4 5).map (·.groups) == some #[some "bb=22", some "bb", some "22"] &&
     (r.matchAt? "a=1 bb=22" 4 2).isNone) ""
  -- whole word (Lean identifiers)
  let ww (pat line : String) : Array (Nat × Nat) :=
    match Regex.compile pat true (wholeWord := true) with | .ok r =>
                                                            (r.findAll line).1 | .error _ => #[]
  check "whole word: `_` and `'` continue an identifier, `.` does not"
    (ww "foo" "foo_bar foo' x.foo foo" == #[(15, 18), (19, 22)])
        s!"{ww "foo" "foo_bar foo' x.foo foo"}"
  check "whole word: a match starting with a non-identifier character"
      (ww "\\.foo" "x.foo" == #[(1, 5)]) ""
  check "whole word: subscripts and Greek are identifier characters"
    (ww "x" "x₁ αx x" == #[(6, 7)]) s!"{ww "x" "x₁ αx x"}"
  check "whole word: \\w+ takes whole identifiers only" (ww "\\w+" "ab cd" == #[(0, 2), (3, 5)])
      ""
  -- smart case for patterns
  check "smart case: escapes do not count as capitals"
    (!Regex.hasUpperLiteral "\\W\\S\\D\\u00C0" && Regex.hasUpperLiteral "Nat\\." &&
        Regex.hasUpperLiteral "[A-Z]") ""
  -- identifier test shared
  check "isIdentChar: Lean identifier characters"
      (isIdentChar 'x' && isIdentChar '_' && isIdentChar '\'' &&
    isIdentChar '₁' && isIdentChar 'α' && !isIdentChar 'λ' && !isIdentChar '.' && !isIdentChar ' ')
    ""

/-- The time bounds, catastrophic for backtracking engines (CPU time): a timing unit, the timing
stage of `scripts/qa.sh` runs it. -/
def timing (check : Check) : IO Unit := do
  -- time bounds: catastrophic for backtracking engines
  let as10k := String.ofList (List.replicate 10000 'a')
  let pats := #["(a*)*b", "(a|aa)*b", "(a+)+b", "(a|a)*b", "(.*)*b", "((a*)*)*$b", "(a?){30}a{30}b"]
  let mut wrong : Array String := #[]
  for p in pats do
    match Regex.compile p true with
    | .error e => wrong := wrong.push s!"{p}: {e}"
    | .ok r =>
      let (ms, n) ← timeMs fun _ => (r.findAll as10k).1.size
      LeanTests.Support.boundCheck check
          s!"regex: the pathological pattern {p} on 10k chars < 50 ms" ms (.ofMs 50)
        (strict := true)
      if n != 0 then wrong := wrong.push s!"{p}: {n} matches"
  check s!"regex: {pats.size} pathological patterns on 10k chars compile and find no match"
    wrong.isEmpty s!"{wrong}"
  let some r2 := (Regex.compile "(a*)*a" true).toOption | check "compile" false ""
  let (ms2, n2) ← timeMs fun _ => (r2.findAll as10k).1.size
  LeanTests.Support.boundCheck check
      "regex: (a*)*a on 10k chars: one greedy match < 50 ms" ms2 (.ofMs 50) (strict := true)
  check "regex: (a*)*a on 10k chars gives one greedy match" (n2 == 1) s!"{n2}"
  -- the quadratic case is time-boxed
  let some r3 := (Regex.compile "a*x|a" true).toOption | check "compile" false ""
  let (ms3, _) ← timeMs fun _ => (r3.findAll as10k).1.size
  let (_, cut) := r3.scan as10k.toList.toArray
  check "regex: a*x|a on 10k chars is cut by the step budget" cut ""
  LeanTests.Support.boundCheck check
      "regex: a*x|a on 10k chars is cut by the step budget (< 2 s)" ms3 (.ofMs 2000)
    (strict := true)
  -- a 50k-line file
  let lines := (Array.range 50000).map fun i => s!"theorem t{i} : {i} + 0 = {i} := by simp"
  let some r4 := (Regex.compile "t\\d*5 :" true).toOption | check "compile" false ""
  let (ms4, n4) ← timeMs fun _ => lines.foldl (fun n l => n + (r4.findAll l).1.size) 0
  LeanTests.Support.boundCheck check
      "regex: 50k lines searched in under 3000 ms" ms4 (.ofMs 3000) (strict := true)
  check "regex: 50k lines searched give 5000 hits" (n4 == 5000) s!"{n4}"

end RegexEngine
