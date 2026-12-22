/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.JsonDepth
import Lean.Data.Json.Parser

/-!
# JSON read from a project

`parse` is the JSON parser of Lean, behind the nesting cap of IDEiL (`Ideil.Core.JsonDepth`).
IDEiL uses it for each JSON text read from a project or its build products. IDEiL refuses a text
nested deeper than `JsonDepth.maxDepth` before the parser runs, with `JsonDepth.refusal` as the
error.

`parsePruned` has the same cap. Of each object, it keeps only the members whose key a reader asks
for. It steps over the other values and does not build them. Thus a large text read for a few of
its fields uses little memory. An example is the manifest of a blueprint site, 183 MB on a large
project.
-/

namespace Ideil.Project.JsonCap

open Lean

/-- `Json.parse text` when `text` nests at most `Core.JsonDepth.maxDepth` deep. Else the result is
the error `Core.JsonDepth.refusal`, without a parse. -/
def parse (text : String) : Except String Json :=
  if Ideil.Core.JsonDepth.textWithin text then Json.parse text
  else .error Ideil.Core.JsonDepth.refusal

/-- `parse` of the UTF-8 bytes `b`. The depth is judged on the bytes, then they are decoded. The
result is an error when they nest too deep or are not UTF-8. -/
def parseBytes (b : ByteArray) : Except String Json :=
  if !Ideil.Core.JsonDepth.depthWithin b then .error Ideil.Core.JsonDepth.refusal else
  match String.fromUTF8? b with
  | some t => Json.parse t
  | none => .error "it is not UTF-8 text"

/-! ### Reading only some members -/

namespace Pruned

/-- True if `b` is JSON white space. -/
def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

/-- The first position at or after `i` in `t` that is not white space. -/
def skipWs (t : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while h : j < t.size do
    if isWs t[j] then j := j + 1 else break
  return j

/-- The position after the string whose opening quote is at `i` (with escapes). The result is
`t.size` when the string is not closed. -/
def skipString (t : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i + 1
  while h : j < t.size do
    let b := t[j]
    if b == 92 then j := j + 2
    else if b == 34 then return j + 1
    else j := j + 1
  return t.size

/-- The position after the value that starts at `i`. The value is an object or an array with all
that it contains, a string, or a number or literal. Nothing of it is built. Nesting is counted,
without recursion. -/
def skipValue (t : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  let mut depth := 0
  while h : j < t.size do
    let b := t[j]
    if b == 34 then
      j := skipString t j
      if depth == 0 then return j
    else if b == 123 || b == 91 then
      depth := depth + 1
      j := j + 1
    else if b == 125 || b == 93 then
      if depth == 0 then return j
      depth := depth - 1
      j := j + 1
      if depth == 0 then return j
    else if depth == 0 && (b == 44 || isWs b) then return j
    else j := j + 1
  return j

/-- The hex value of the four digits at `i` of `t`, if they are hex digits. -/
def hex4 (t : ByteArray) (i : Nat) : Option Nat := Id.run do
  let mut v := 0
  for k in [0:4] do
    let b := (t[i + k]?.getD 0).toNat
    let d? := if 48 ≤ b && b ≤ 57 then some (b - 48)
      else if 97 ≤ b && b ≤ 102 then some (b - 87)
      else if 65 ≤ b && b ≤ 70 then some (b - 55) else none
    match d? with
    | some d => v := v * 16 + d
    | none => return none
  return some v

/-- The string whose opening quote is at `i`, decoded (escapes, `\u` pairs), and the position after
it. -/
def readString (t : ByteArray) (i : Nat) : Except String (String × Nat) := do
  let mut out := ByteArray.empty
  let mut j := i + 1
  while h : j < t.size do
    let b := t[j]
    if b == 34 then
      match String.fromUTF8? out with
      | some s => return (s, j + 1)
      | none => throw "a string is not UTF-8"
    if b != 92 then
      out := out.push b
      j := j + 1
      continue
    let e := t[j + 1]?.getD 0
    let simple : Option UInt8 := match e with
      | 34 => some 34 | 92 => some 92 | 47 => some 47 | 98 => some 8 | 102 => some 12
      | 110 => some 10 | 114 => some 13 | 116 => some 9 | _ => none
    if let some c := simple then
      out := out.push c
      j := j + 2
      continue
    unless e == 117 do throw "a bad escape in a string"
    let some hi := hex4 t (j + 2) | throw "a bad \\u escape in a string"
    let (cp, len) :=
      if 0xD800 ≤ hi && hi < 0xDC00 && t[j + 6]?.getD 0 == 92 && t[j + 7]?.getD 0 == 117 then
        match hex4 t (j + 8) with
        | some lo =>
          if 0xDC00 ≤ lo && lo < 0xE000 then (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00), 12)
          else (0xFFFD, 6)
        | none => (0xFFFD, 6)
      else if 0xD800 ≤ hi && hi < 0xE000 then (0xFFFD, 6) else (hi, 6)
    out := out ++ (String.singleton (Char.ofNat cp)).toUTF8
    j := j + len
  throw "a string is not closed"

/-- The value that starts at `i` (white space before it is skipped) and the position after it. Of
each object, it keeps only the members whose key `keep` accepts. `depth` is the nesting until now.
-/
partial def readValue (t : ByteArray) (keep : String → Bool) (i depth : Nat) :
    Except String (Json × Nat) := do
  let i := skipWs t i
  let some b := t[i]? | throw "the text ends early"
  if depth > Ideil.Core.JsonDepth.maxDepth then throw Ideil.Core.JsonDepth.refusal
  if b == 34 then
    let (s, j) ← readString t i
    return (.str s, j)
  if b == 123 then
    let mut kvs : Std.TreeMap.Raw String Json compare := {}
    let mut j := skipWs t (i + 1)
    if t[j]?.getD 0 == 125 then return (.obj kvs, j + 1)
    repeat
      unless t[j]?.getD 0 == 34 do throw "an object key is not a string"
      let (k, j1) ← readString t j
      let j2 := skipWs t j1
      unless t[j2]?.getD 0 == 58 do throw "an object member has no ':'"
      if keep k then
        let (v, j3) ← readValue t keep (j2 + 1) (depth + 1)
        kvs := kvs.insert k v
        j := skipWs t j3
      else j := skipWs t (skipValue t (skipWs t (j2 + 1)))
      match t[j]?.getD 0 with
      | 44 => j := skipWs t (j + 1)
      | 125 => break
      | _ => throw "an object member is not followed by ',' or '}'"
    return (.obj kvs, j + 1)
  if b == 91 then
    let mut xs : Array Json := #[]
    let mut j := skipWs t (i + 1)
    if t[j]?.getD 0 == 93 then return (.arr xs, j + 1)
    repeat
      let (v, j1) ← readValue t keep j (depth + 1)
      xs := xs.push v
      j := skipWs t j1
      match t[j]?.getD 0 with
      | 44 => j := j + 1
      | 93 => break
      | _ => throw "an array element is not followed by ',' or ']'"
    return (.arr xs, j + 1)
  -- a number or a literal: read by Lean's parser
  let j := skipValue t i
  match String.fromUTF8? (t.extract i j) with
  | some s => return (← Json.parse s, j)
  | none => throw "a value is not UTF-8"

end Pruned

/-- The value of the first member `key` of the object that the bytes `b` hold, or `none` when the
object has no such member. The reader steps over the members before it and stops after it. Thus
the bytes can also be the first part of a longer text: what comes later is not read. The nesting
cap applies to the value. The result is an error when the text ends before the member. -/
def member? (b : ByteArray) (key : String) : Except String (Option Json) := do
  let mut j := Pruned.skipWs b 0
  unless b[j]?.getD 0 == 123 do throw "it is not an object"
  j := Pruned.skipWs b (j + 1)
  if b[j]?.getD 0 == 125 then return none
  repeat
    unless b[j]?.getD 0 == 34 do throw "an object key is not a string"
    let (k, j1) ← Pruned.readString b j
    let j2 := Pruned.skipWs b j1
    unless b[j2]?.getD 0 == 58 do throw "an object member has no ':'"
    if k == key then return some (← Pruned.readValue b (fun _ => true) (j2 + 1) 1).1
    j := Pruned.skipWs b (Pruned.skipValue b (Pruned.skipWs b (j2 + 1)))
    match b[j]?.getD 0 with
    | 44 => j := Pruned.skipWs b (j + 1)
    | 125 => break
    | _ => throw "an object member is not followed by ',' or '}'"
  return none

/-- The JSON text of the bytes `b`. Of each object at any depth, it keeps only the members whose key
`keep` accepts. It steps over the values of the other members and does not build them. Their text
is not checked further than its strings and brackets. A text nested deeper than
`Core.JsonDepth.maxDepth` gives the error `Core.JsonDepth.refusal`, as `parseBytes` does. -/
def parsePruned (b : ByteArray) (keep : String → Bool) : Except String Json := do
  if !Ideil.Core.JsonDepth.depthWithin b then throw Ideil.Core.JsonDepth.refusal
  let (j, _) ← Pruned.readValue b keep 0 0
  return j

end Ideil.Project.JsonCap
