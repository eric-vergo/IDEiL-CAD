/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Report

/-!
# The printed bounds hold the volume

`lean --run BoundsText.lean Bounds.lean MESSAGES…` reads the messages of `Bounds.lean` as a user sees them.
For each line of the file with a known volume there must be one message with a number and a ±, and
the volume must lie within them as they are printed. First, the text of made-up bounds is read back
and must hold both of them, and the words of a message are compared.
-/

open LeanKernel CadView.Cad

/-- The number that a decimal stands for. -/
def readDecimal? (s : String) : Option Rat := do
  let neg := s.startsWith "-"
  let s := if neg then (s.drop 1).toString else s
  let (whole, digits) ← match s.splitOn "." with
    | [w] => some (w, "")
    | [w, d] => some (w, d)
    | _ => none
  guard (!whole.isEmpty && (whole ++ digits).all Char.isDigit)
  let q : Rat := (← (whole ++ digits).toNat?) / ((10 ^ digits.length : Nat) : Rat)
  return if neg then -q else q

/-- The two ends of the first "A ± B" in a text. -/
def readBounds? (text : String) : Option (Rat × Rat) := do
  let left :: right :: _ := text.splitOn " ± " | none
  let mid ← readDecimal? (← (left.splitOn " ").getLast?)
  let off ← readDecimal? (right.takeWhile fun c => c.isDigit || c == '.').toString
  return (mid - off, mid + off)

def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

/-- Bounds of many sizes, read back from every text that `#cad` makes of them. -/
def madeUp : IO Unit := do
  let mut n := 0
  for i in [0:4000] do
    let lo : Rat := mkRat ((i * 7919 + 13) * (i * i + 3) - 200000) (10 ^ (i % 13) * 7)
    let hi := lo + mkRat (i * 104729 % 1000003) (10 ^ (i * 5 % 17))
    let a : Tight.Answer := { lo, hi, reached := true, cells := 1 }
    for text in [volumeText .approximate (.of 1) (.found a true),
        (volumeText .exact (.of 1) (.found a true)), boundsAloneText a false "why"] do
      let some (x, y) := readBounds? text | throw (IO.userError s!"not read: {text}")
      require (x ≤ lo && hi ≤ y) s!"{text} does not hold {lo} to {hi}"
      n := n + 1
  IO.println s!"{n} texts hold their bounds"

/-- What a message says of a value beside its bounds. -/
def wording : IO Unit := do
  let v := Enclosed.of (4 * Val.pi)
  let a : Tight.Answer := { lo := 1256637 / 100000, hi := 1256638 / 100000, reached := true, cells := 1 }
  require (volumeText .exact v (.found a true) ==
    s!"volume 4·π = 12.566371, exact, not proved\n       ({boundsLabel}: {a.told})") "exact"
  require (volumeText .approximate v (.found a true) == s!"volume {a.told}, {boundsLabel}") "bounds"
  -- bounds that nothing confirms stand under the value, with a weaker word
  for l in [CadView.Scene.Label.exact, .approximate] do
    let text := volumeText l v (Bounds.found a true).weak
    require (!text.contains boundsLabel && text.contains weakBoundsLabel &&
      text.startsWith s!"volume {valueText l v}\n") "weak"
  require (v.against a == .inside && v.against { a with lo := a.hi, hi := 13 } == .outside &&
    v.against { a with lo := 12, hi := v.iv.lo } != .inside) "against"
  require ((disagreementText v a "").contains "disagree") "disagreement"

def main (args : List String) : IO Unit := do
  madeUp
  wording
  let source :: messages := args | throw (IO.userError "Bounds.lean and its messages")
  let known := ((← IO.FS.readFile source).splitOn "\n").toArray.map fun line =>
    ((line.splitOn " -- volume ")[1]?).bind readDecimal?
  for file in messages do
    let lines := (← IO.FS.readFile file).splitOn "\n"
    let mut n := 0
    for h : i in [0:known.size] do
      let some volume := known[i] | continue
      let of := lines.filter fun l => l.startsWith s!"{i + 1}:" && l.contains " info: volume "
      let [line] := of | throw (IO.userError s!"{file}: line {i + 1} has {of.length} volumes")
      let some (lo, hi) := readBounds? line | throw (IO.userError s!"{file}: no bounds in {line}")
      -- the known volume is given to twelve places
      let e : Rat := 1 / 1000000000000
      require (lo ≤ volume + e && volume - e ≤ hi) s!"{file}: {line} does not hold {volume}"
      n := n + 1
    IO.println s!"{file}: {n} volumes lie within the bounds as they are printed"
