/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Report
import Lean.Data.Json

/-!
# The printed bounds hold the volume

`lean --run BoundsText.lean Bounds.lean MESSAGES…` reads the messages of `Bounds.lean` as a user sees
them, written by `lean --json`. For each line of the file with a known volume there must be one message with a number and a ±, and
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

/-- The two ends of the first "between A and B" or "A ± B" in a text. -/
def readBounds? (text : String) : Option (Rat × Rat) := do
  if let _ :: two :: _ := text.splitOn "between " then
    if let lo :: rest :: _ := two.splitOn " and " then
      if let some lo := readDecimal? lo then
        return (lo, ← readDecimal? (rest.takeWhile fun c => c.isDigit || c == '.' || c == '-').toString)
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
    let a : VolumeBounds := { lo, hi, reached := true, cells := 1, about := .recipe, unsure := false }
    for text in [volumeText .approximate (.of 1) (.found a true),
        (volumeText .exact (.of 1) (.found a true)), boundsAloneText a false "why"] do
      let some (x, y) := readBounds? text | throw (IO.userError s!"not read: {text}")
      require (x ≤ lo && hi ≤ y) s!"{text} does not hold {lo} to {hi}"
      n := n + 1
  IO.println s!"{n} texts hold their bounds"

deriving instance Inhabited for LeanKernel.Report

/-- What a message says of a value beside its bounds. -/
def wording : IO Unit := do
  let v := Enclosed.of (4 * Val.pi)
  let a : VolumeBounds := {
    lo := 1256637 / 100000, hi := 1256638 / 100000, reached := true, cells := 1, about := .recipe
    unsure := false }
  require (volumeText .exact v (.found a true) ==
    s!"volume 4·π, exact, not proved (≈ 12.566371)\n       ({boundsLabel .recipe}: {a.told})")
    "exact"
  require (volumeText .approximate v (.found a true) == s!"volume {a.told}, {boundsLabel .recipe}") "bounds"
  -- bounds that nothing confirms stand under the value, with a weaker word
  for l in [CadView.Scene.Label.exact, .approximate] do
    let text := volumeText l v (Bounds.found a true).weak
    require (!text.contains (boundsLabel .recipe) && text.contains weakBoundsLabel &&
      text.startsWith s!"volume {valueText l v}\n") "weak"
  require (v.against a == .inside && v.against { a with lo := a.hi, hi := 13 } == .outside &&
    v.against { a with lo := 12, hi := v.iv.lo } != .inside) "against"
  -- bounds that a limit cut short never take the place of the comparison, and only close ones stand
  -- without a warning when it did not decide
  let cut := fun (lo hi : Rat) => Bounds.found { a with lo, hi, reached := false } true
  require ((cut 100 101).close && !(cut 100 102).close && !(cut (-1000) 3000).close && !(cut 100 101).reached &&
    (Bounds.found a true).reached && Bounds.running.reached && !(Bounds.none "why").close && !Bounds.off.close) "close"
  -- an approximate volume that does not lie within the bounds is never written, an exact one is an
  -- error, and without bounds the reason stands beside the approximate volume
  let away : Bounds := .found { a with lo := 13, hi := 14 } true
  require (v.beside false away == .hidden && v.beside false (.found a true) == .shown &&
    v.beside false (.found { a with lo := v.iv.hi, hi := 13 } true) == .hidden) "approximate"
  require (v.beside true away == .error && v.beside true (.found a true) == .shown) "exact"
  require (v.beside false (.none "why") == .shown &&
    volumeText .approximate v (.none "why") == s!"volume {valueText .approximate v}\n       (no bounds: why)")
    "no bounds"
  require ((disagreementText v a "").contains "disagree") "disagreement"
  -- the words go with what the bounds are about: those of a loft stay when those of a recipe change
  for about in [About.recipe, .loft, .stated .proved, .stated .rounded, .stated (.placed true),
      .stated (.computed "a tilt")] do
    let b := { a with about }
    require (boundsAloneText b true "why" ==
      s!"volume {a.told}, {boundsLabel about}\nwhy\n{boundsMeaning about}") "about"
  -- the four words for lofts, and that of the theorem never where no theorem was asked for
  require (boundsLabel .loft == "computed bounds, not proved" && boundsLabel (.stated (.computed "why")) == boundsLabel .loft &&
    boundsLabel (.stated .rounded) == "guaranteed for the corners as rounded" &&
    boundsLabel (.stated (.placed false)) == "guaranteed for the places joined as computed" &&
    boundsLabel (.stated .proved) == "guaranteed") "the words for lofts"
  require (!(boundsMeaning .loft).toLower.contains "guaranteed" && (boundsMeaning (.stated (.computed "why"))).contains "it has why." &&
    (boundsMeaning (.stated .rounded)).contains "rounded" && (boundsMeaning (.stated (.placed false))).contains "computed") "what the words for lofts say"
  -- wide bounds are written as the theorem has them where one is about the loft
  let wide := fun about => boundsNumbers { a with about, lo := 10, hi := 20 }
  require (wide (.stated .proved) == wide .recipe && wide (.stated .rounded) == wide .recipe &&
    wide (.stated (.computed "why")) == wide .loft && wide .loft != wide .recipe) "wide bounds of lofts"
  -- without a comparison a negative value is an error still, and a report without bounds says so
  let cube := Solid.block (vec 0 0 0) (vec 1 1 1)
  let m : Measured := { volume := v, area := none, report := default }
  require ((compareWithBounds cube m noComparison) matches .ok .notCompared &&
    (compareWithBounds cube { m with volume := .of (-1) } noComparison) matches
      .error (.negative .volume _ none) &&
    (compareWithBounds cube m 4) matches .error (.outside ..)) "no comparison"
  require ((boundsWarning? .notCompared 12).any (·.contains "was not compared with bounds")) "warning"
  -- the word is for the volume of a recipe with confirmed bounds, and for nothing else in a message
  require (boundsAloneText a true "why" == s!"volume {a.told}, {boundsLabel .recipe}\nwhy\n{boundsMeaning .recipe}") "alone"
  for l in [CadView.Scene.Label.exact, .approximate] do
    let m : Measured := { volume := v, area := some v, report := default }
    for line in (reportText l m false (.found a true)).splitOn "\n" do
      require (!line.startsWith "area " && !line.startsWith "boundary " || !line.contains (boundsLabel .recipe)) line
    for b in [Bounds.off, .running, .none "why", .found a false] do
      require (!((reportText l m false b).toLower.contains (boundsLabel .recipe))) "the word without confirmed bounds"
  -- a mark that is not known never counts as exact, and bounds are unsure until the term is looked at
  let words := fun marks rounds => match (Bounds.found { a with unsure := true } true).knowing marks rounds with
    | .found b c => boundsWords b c
    | _ => ""
  require (words #[] false == boundsLabel .recipe && words #[some .exact] false == boundsLabel .recipe) "exact"
  let unsure := s!"{boundsLabel .recipe}, for a recipe that can hold rounded numbers"
  require (words #[] true == unsure && words #[some .exact, none] false == unsure) "not known"
  require (words #[some .rounded, none] true == s!"{boundsLabel .recipe}, for a recipe marked rounded") "rounded"
  require (boundsWords { a with unsure := ({ toAnswer := a.toAnswer, about := .recipe } : VolumeBounds).unsure } true == unsure)
    "bounds that nothing looked at"
  -- a recipe with a mark has it beside its bounds, with the strong word and with the weak one
  for m in [LeanKernel.Exactness.rounded, .approximate] do
    let b := { a with mark := m }
    for confirmed in [true, false] do
      for text in [volumeText .approximate v (.found b confirmed), volumeText .exact v (.found b confirmed),
          boundsAloneText b confirmed "why"] do
        require (text.contains s!"{boundsWords a confirmed}, for a recipe marked {m}") text
      require ((boundsAloneText b confirmed "why").contains (markMeaning b)) "the meaning of a mark"
  -- leancad writes the numbers of a recipe, also where its bounds are far apart, and those of a loft that
  -- are far apart are two numbers
  let far := { a with lo := 79123, hi := 138456 }
  require (boundsNumbers far == far.told) "another way to write the numbers of a recipe"
  let wide := boundsNumbers { far with about := .loft }
  require (wide.startsWith "between " && !wide.contains "±") wide

/-- The messages that `lean --json` wrote: the line of each, whether it is information, its text. -/
def messages (text : String) : Except String (List (Nat × Bool × String)) :=
  (text.splitOn "\n").filter (·.startsWith "{") |>.mapM fun line => do
    let j ← Lean.Json.parse line
    return (← (← j.getObjVal? "pos").getObjValAs? Nat "line",
      (← j.getObjValAs? String "severity") == "information", ← j.getObjValAs? String "data")

def main (args : List String) : IO Unit := do
  madeUp
  wording
  let source :: files := args | throw (IO.userError "Bounds.lean and its messages")
  let lines := ((← IO.FS.readFile source).splitOn "\n").toArray
  for file in files do
    let all ← IO.ofExcept (messages (← IO.FS.readFile file))
    let mut n := 0
    for h : i in [0:lines.size] do
      let line := lines[i]
      unless line.startsWith "#cad " do continue
      let here := all.filter (·.1 == i + 1)
      let volumes := here.filter fun (_, info, t) => info && t.startsWith "volume "
      let words := line.splitOn " -- "
      let mark? := words.findSome? fun w => (w.dropPrefix? "marked ").map (·.toString)
      let volume? := (words.findSome? fun w => (w.dropPrefix? "volume ").map (·.toString)).bind readDecimal?
      let late := words.contains "not measured yet"
      let weak := words.contains "not confirmed"
      let some _ := mark? <|> volume?.map toString <|> (if late || weak then some "" else none)
        -- a solid without bounds: it is refused, contradicted, or they are turned off
        | require (!here.isEmpty && here.all fun (_, _, t) => !t.contains " ± ") s!"{here}"
          require (words.contains "contradicted" ==
            here.any fun (_, info, t) => !info && t.contains "lies outside the bounds") s!"{here}"
      let [(_, _, text)] := volumes | throw (IO.userError s!"line {i + 1}: {here}")
      let some (lo, hi) := readBounds? text | throw (IO.userError s!"no bounds in {text}")
      require (text.contains (if weak then weakBoundsLabel else boundsLabel .recipe) &&
        !(weak && text.contains (boundsLabel .recipe))) s!"another label: {text}"
      let beside := s!"{if weak then weakBoundsLabel else boundsLabel .recipe}, for a recipe marked "
      let rounds := s!"{boundsLabel .recipe}, for a recipe that can hold rounded numbers"
      require (text.contains rounds == words.contains "can round") s!"whether it can round: {text}"
      require (match mark? with
        | some m => text.contains (beside ++ m) && text.contains s!"\nThe recipe is marked {m}: "
        | none => !text.contains " recipe marked " && !text.contains "The recipe is marked")
        s!"the mark {mark?} of the recipe in {text}"
      require (!late || text.contains "are not measured yet.") s!"the boundary is there: {text}"
      let some volume := volume? | continue
      -- the known volume is given to twelve places
      let e : Rat := 1 / 1000000000000
      require (lo ≤ volume + e && volume - e ≤ hi) s!"{text} does not hold {volume}"
      n := n + 1
    IO.println s!"{source}: {n} volumes lie within the bounds as they are printed"
