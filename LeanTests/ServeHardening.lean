/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Serve
import LeanTests.WebTabs
import LeanTests.WebTabLinks
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.Rt.Proc

/-!
# Site server hardening

Who may read through the loopback site server (`Ideil.Project.Serve`), run from
`LeanTests/Gui.lean`'s `main`:

1. the pure checks: `hostOk`, `originOk`, `admitted`, `stripToken`, `inside`, the headers of
   `parseRequest`, the token's shape;
2. `respond` over a model file system (`FS` in a state monad that logs every read): a link out of
   the root is refused and never read, a link inside is served, the Host / Origin / token
   refusals read nothing;
3. a real server on a scratch site driven with `curl`: a link to a file outside the root and a
   link to a directory outside it are refused (403), a link inside is served; a foreign `Host`,
   a foreign `Origin`, `Sec-Fetch-Site: cross-site`, a missing and a wrong token are refused; the
   four encodings of `..` still 403; `localhost:<port>` and the server's own origin are answered;
4. the connection cap: with 32 idle connections open the next request gets 503, and once they
   close requests are answered again; a silent connection is dropped after the deadline;
5. the end of a request head, `nosniff`, a trickling client;
6. ranges and `HEAD` answered from the metadata: a span of a 200 MiB and of a 5 GiB sparse file,
   the size of the 5 GiB file, hostile and unusual `Range` headers (206, 416 or the whole file),
   and the memory of the process while 8 clients ask one byte and one reads the file whole;
7. the stop: an idle connection, a request half sent, a slow reader of a large file and 32
   connections are all closed at once, a request after the stop gets no answer, and no descriptor
   is left;
8. the file an answer uses is opened once and its descriptor's path checked: a folder swapped for a
   link out of the site after the check is refused; 32 clients asking at once for a page with a
   16 MiB head take one page head of memory at a time.

The checks of part 3 and 4 use only `listen`, `Server.url` and `Server.port`, so they ran
unchanged against the server before the hardening, where each of them failed (SECURITY S-2, S-3).
-/

namespace ServeHardening

open Ideil.Project.Serve
open LeanTests.Support (Check withTempDir)

/-! ## 1. Pure checks -/

private def pureChecks (check : Check) : IO Unit := do
  check "hostOk: 127.0.0.1 and localhost on the port only"
    (hostOk 4100 "127.0.0.1:4100" && hostOk 4100 "LOCALHOST:4100" && !hostOk 4100 "evil.example" &&
      !hostOk 4100 "127.0.0.1:4101" && !hostOk 4100 "127.0.0.1" &&
      !hostOk 4100 "evil.example:4100") ""
  check "originOk: the server's own origins; null and others foreign"
    (originOk 4100 "http://127.0.0.1:4100" && originOk 4100 "http://localhost:4100" &&
      !originOk 4100 "null" && !originOk 4100 "http://evil.example" &&
      !originOk 4100 "https://127.0.0.1:4100") ""
  let site : Site := { root := "/s", port := 4100, token := "abc" }
  let r : Request := { method := "GET", target := "/abc/", host? := some "127.0.0.1:4100" }
  check "admitted: Host required, foreign Origin and cross-site refused"
    (admitted site r && !admitted site { r with host? := none } &&
      !admitted site { r with host? := some "evil.example:4100" } &&
      !admitted site { r with origin? := some "http://evil.example" } &&
      admitted site { r with origin? := some "http://127.0.0.1:4100" } &&
      !admitted site { r with fetchSite? := some "cross-site" } &&
      admitted site { r with fetchSite? := some "same-origin" } &&
      admitted site { r with fetchSite? := some "none" }) ""
  check "serve: stripToken removes the access token from a path"
    (stripToken "abc" "/abc/x/y.html" == some "/x/y.html" && stripToken "abc" "/abc" == some "" &&
      stripToken "abc" "/abcd/x" == none && stripToken "abc" "/x" == none &&
      stripToken "abc" "/" == none && stripToken "" "/x" == none) ""
  check "inside: the root, below it; not a sibling with the same prefix"
    (inside "/s" "/s" && inside "/s" "/s/a/b" && !inside "/s" "/s2/a" && !inside "/s" "/etc" &&
      !inside "/s" "/") ""
  check "parseRequest reads Host, Origin, Sec-Fetch-Site"
    (parseRequest
      "GET /x HTTP/1.1\r\nHost: h:1\r\norigin: http://o\r\nSec-Fetch-Site: cross-site" ==
      some { method := "GET", target := "/x", host? := some "h:1", origin? := some "http://o",
             fetchSite? := some "cross-site" }) ""
  let t1 ← newToken
  let t2 ← newToken
  check "newToken: 32 lower-case hex digits, a fresh one each time"
    (t1.length == 32 && t1.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) && t1 != t2) t1

/-! ## 2. `respond` over a model file system -/

/-- A model disk: the real path of every existing path, the directories, the files' text. -/
structure Disk where
  /-- `(path, its real path)` for every path that exists. -/
  real : List (String × String)
  /-- The directories (real paths). -/
  dirs : List String
  /-- The files (real paths) and their text. -/
  files : List (String × String)

/-- The model's file system: each file that an answer uses is logged in the state once, when its
size is read. -/
def Disk.fs (d : Disk) : FS (StateM (Array String)) where
  realPath p := pure ((d.real.lookup p.toString).map System.FilePath.mk)
  stat p := pure <| if d.dirs.contains p.toString then some .dir
    else if (d.files.lookup p.toString).isSome then some .file else none
  size p := do
    modify (·.push p.toString)
    pure ((d.files.lookup p.toString).getD "").utf8ByteSize
  readRange p off len := pure (((d.files.lookup p.toString).getD "").toUTF8.extract off (off + len))
  pageHead p len f := pure (f (((d.files.lookup p.toString).getD "").toUTF8.extract 0 len))

/-- A site `/s` holding `index.html`, `in.html → index.html`, `out.txt → /secret/key.txt` and the
directory link `od → /secret`. -/
def disk : Disk where
  real := [("/s", "/s"), ("/s/index.html", "/s/index.html"), ("/s/in.html", "/s/index.html"),
    ("/s/out.txt", "/secret/key.txt"), ("/s/od", "/secret"), ("/s/od/index.html",
      "/secret/index.html"), ("/s/sub", "/s/sub"), ("/s/sub/index.html", "/s/sub/index.html")]
  dirs := ["/s", "/s/sub", "/secret"]
  files := [("/s/index.html", "INDEX"), ("/secret/key.txt", "SECRET"),
    ("/secret/index.html", "SECRET INDEX"), ("/s/sub/index.html", "SUB")]

/-- The status code of a response. -/
def code (b : ByteArray) : String :=
  ((Ideil.Rt.IO.decodeLossy b).splitOn " ").drop 1 |>.headD ""

private def modelChecks (check : Check) : IO Unit := do
  let site : Site := { root := "/s", port := 7, token := "tok" }
  let ask (target : String) (host := "127.0.0.1:7") (origin? : Option String := none) :
      String × Array String :=
    let req : Request := { method := "GET", target, host? := some host, origin? }
    let (b, reads) := (respondBytes disk.fs site req).run #[] |>.run
    (code b, reads)
  check "model: the index, a link inside the root served"
    (ask "/tok/" == ("200", #["/s/index.html"]) &&
      ask "/tok/in.html" == ("200", #["/s/index.html"]))
    s!"{ask "/tok/"} {ask "/tok/in.html"}"
  check "model: a link to a file outside the root → 403, nothing read"
    (ask "/tok/out.txt" == ("403", #[])) s!"{ask "/tok/out.txt"}"
  check "model: a link to a directory outside the root → 403, nothing read"
    (ask "/tok/od/" == ("403", #[]) && ask "/tok/od" == ("403", #[]))
    s!"{ask "/tok/od/"} {ask "/tok/od"}"
  check "model: a directory inside → 301 below the token, then its index"
    (ask "/tok/sub" == ("301", #[]) && ask "/tok/sub/" == ("200", #["/s/sub/index.html"]) &&
      ask "/tok" == ("301", #[])) ""
  let location (t : String) : String :=
    let req : Request := { method := "GET", target := t, host? := some "127.0.0.1:7" }
    let (b, _) := (respondBytes disk.fs site req).run #[] |>.run
    (((String.fromUTF8! b).splitOn "Location: ").getD 1 "").splitOn "\r\n" |>.headD ""
  check "model: the redirect of a directory keeps a plain query, and drops one that no header \
      carries"
    (location "/tok/sub?name=a.b&x=1?2" == "/tok/sub/?name=a.b&x=1?2" &&
      location "/tok/sub" == "/tok/sub/" && location "/tok/sub?a\r\nX: y" == "/tok/sub/" &&
      location "/tok/sub?é" == "/tok/sub/" && location "/tok/sub?a#b" == "/tok/sub/")
    s!"{location "/tok/sub?name=a.b&x=1?2"}"
  check "model: wrong Host, foreign Origin, no or wrong token → 403, nothing read"
    (ask "/tok/" (host := "evil.example") == ("403", #[]) &&
      ask "/tok/" (origin? := some "http://evil.example") == ("403", #[]) &&
      ask "/index.html" == ("403", #[]) && ask "/tak/index.html" == ("403", #[])) ""

/-! ## 3. A real server -/

/-- `curl` with a status code only (`-o /dev/null -w %{http_code}`), extra headers first. -/
def status (url : String) (extra : Array String := #[]) : IO String := do
  let c ← Ideil.Rt.IO.spawnUngated
    { cmd := "/usr/bin/curl", args := #["-s", "--path-as-is", "--max-time", "5", "-o",
        "/dev/null", "-w", "%{http_code}"] ++ extra ++ #[url], stderr := .null }
  let out ← match c.stdout? with | some f => f.readToEnd | none => pure .empty
  discard <| c.wait
  return Ideil.Rt.IO.decodeLossy out

/-- A scratch site under `t`: `site/index.html`, `site/in.html → index.html`,
`site/out.txt → outside/key.txt`, `site/od → outside` (a directory with an `index.html`). -/
def mkSite (t : System.FilePath) : IO System.FilePath := do
  let site := t / "site"
  let out := t / "outside"
  IO.FS.createDirAll site
  IO.FS.createDirAll out
  IO.FS.writeFile (site / "index.html") "SITE INDEX"
  IO.FS.writeFile (out / "key.txt") "OUTSIDE SECRET"
  IO.FS.writeFile (out / "index.html") "OUTSIDE INDEX"
  WebTabLinks.symlink "index.html" (site / "in.html")
  WebTabLinks.symlink (out / "key.txt") (site / "out.txt")
  WebTabLinks.symlink out (site / "od")
  return site

/-- Remove the links of `mkSite` (so the temporary directory's removal never follows them). -/
def rmLinks (site : System.FilePath) : IO Unit := do
  for l in ["in.html", "out.txt", "od"] do
    try IO.FS.removeFile (site / l) catch _ => pure ()

private def serverChecks (check : Check) : IO Unit := withTempDir fun t => do
  let site ← mkSite t
  let srv ← listen site
  try
    let base := srv.url
    let host := s!"127.0.0.1:{srv.port}"
    check "serve: the index and a link inside the root → 200"
      ((← status base) == "200" && (← status (base ++ "in.html")) == "200") base
    let c1 ← status (base ++ "out.txt")
    check "serve: a link to a file outside the root → 403" (c1 == "403") c1
    let c2 ← status (base ++ "od/")
    let c2b ← status (base ++ "od/index.html")
    let c2c ← status (base ++ "od")
    check "serve: a link to a directory outside the root → 403"
      (c2 == "403" && c2b == "403" && c2c == "403") s!"{c2} {c2b} {c2c}"
    let c3 ← status base #["-H", "Host: evil.example"]
    let c3b ← status base #["-H", s!"Host: evil.example:{srv.port}"]
    check "serve: a foreign Host → 403" (c3 == "403" && c3b == "403") s!"{c3} {c3b}"
    let c4 ← status base #["-H", s!"Host: localhost:{srv.port}"]
    check "serve: Host localhost:<port> → 200" (c4 == "200") c4
    let c5 ← status base #["-H", "Origin: http://evil.example"]
    let c5b ← status base #["-H", "Sec-Fetch-Site: cross-site"]
    let c5c ← status base #["-H", s!"Origin: http://{host}"]
    check "serve: a foreign Origin or a cross-site fetch → 403, the server's own origin → 200"
      (c5 == "403" && c5b == "403" && c5c == "200") s!"{c5} {c5b} {c5c}"
    let c6 ← status s!"http://{host}/index.html"
    let c6b ← status s!"http://{host}/"
    let c6c ← status s!"http://{host}/0123456789abcdef0123456789abcdef/index.html"
    check "serve: a missing or wrong path token → 403"
      (c6 == "403" && c6b == "403" && c6c == "403") s!"{c6} {c6b} {c6c}"
    let enc ← ["%2e%2e/%2e%2e/etc/passwd", "..%2f..%2fetc/passwd", "a/..%2f..%2fetc/passwd",
      "%2F..%2F..%2Fetc/passwd"].mapM fun p => status (base ++ p)
    check "serve: the four encodings of .. still 403" (enc.all (· == "403")) s!"{enc}"
  finally
    srv.stop
    rmLinks site

/-! ## 4. The connection cap and the deadline -/

/-- `n` idle connections to `port` (`nc` with its input held open: it sends nothing). -/
def idleConns (port n : Nat) : IO (Array Ideil.Rt.IO.Child) :=
  (Array.range n).mapM fun _ => Ideil.Rt.IO.spawnUngated
    { cmd := "/usr/bin/nc", args := #["127.0.0.1", toString port], stdin := .piped,
      stdout := .null, stderr := .null }

/-- Ask `url` until the answer is `want` or `ms` milliseconds passed; the last answer. -/
def statusUntil (url want : String) (ms : Nat) : IO String := do
  let last ← IO.mkRef ""
  LeanTests.Support.waitUntil (stepMs := 100) (limitMs := ms) do
    last.set (← status url)
    return (← last.get) == want
  last.get

/-- Wait until `srv` serves `n` connections, at most `ms` milliseconds: the check `name` through
`check` holds when it did (`waitCheck`). -/
def waitActive (check : Check) (name : String) (srv : Server) (n ms : Nat) : IO Unit :=
  LeanTests.Support.waitCheck check name (do return (← srv.active.get) == n) ms (stepMs := 20)

/-- Kill and reap the `nc` children. -/
def stopAll (cs : Array Ideil.Rt.IO.Child) : IO Unit := do
  for c in cs do try c.kill catch _ => pure ()
  for c in cs do try discard c.wait catch _ => pure ()

private def capChecks (check : Check) : IO Unit := withTempDir fun t => do
  let site ← mkSite t
  let srv ← listen site
  let srv2 ← listen site (deadline := 300)
  try
    let ncs ← idleConns srv.port 32
    try
      -- the 32 connections are accepted within a moment; the request after them is the 33rd
      let c1 ← statusUntil srv.url "503" 5000
      check "serve: with 32 idle connections open the 33rd is refused (503)"
        (c1 == "503") c1
    finally
      stopAll ncs
    let c2 ← statusUntil srv.url "200" 5000
    check "serve: once they close, requests are answered again" (c2 == "200") c2
    -- a connection that sends nothing holds its slot only until the deadline
    let one ← idleConns srv2.port 1
    waitActive check "serve: a silent connection is served" srv2 1 3000
    waitActive check "serve: a silent connection is dropped after the request deadline" srv2 0 3000
    stopAll one
  finally
    srv.stop
    srv2.stop
    rmLinks site

/-! ## 5. The request head's end, `nosniff`, a trickling client -/

/-- The answer of the server at `port` to the bytes `req` sent at once by `nc` (its first line),
and how long it took. The server can answer and close before it has read all of `req`: `nc` ends
then, and the rest is not sent. -/
def rawAnswer (port : Nat) (req : ByteArray) : IO (String × LeanTests.Support.Span) :=
  LeanTests.Support.timeOf do
  let c ← Ideil.Rt.IO.spawnUngated
    { cmd := "/usr/bin/nc", args := #["127.0.0.1", toString port], stdin := .piped,
      stderr := .null }
  if let some i := c.stdin? then
    try i.writeAll req catch _ => pure ()
    i.close
  let out ← match c.stdout? with | some f => f.readToEnd | none => pure .empty
  discard <| c.wait
  return ((Ideil.Rt.IO.decodeLossy out).splitOn "\r\n").headD ""

private def headChecks (check : Check) : IO Unit := withTempDir fun t => do
  let site ← mkSite t
  let srv ← listen site
  let srv2 ← listen site (deadline := 300)
  try
    let tok := srv.token
    let bad := s!"GET /{tok}/ HTTP/1.1\r\nHost: 127.0.0.1\r\nX: ".toUTF8.push 0xff ++
      "\r\n\r\n".toUTF8
    let (l1, ms1) ← rawAnswer srv.port bad
    check "serve: a request head that is not UTF-8 gets 400" (l1.startsWith "HTTP/1.1 400") l1
    LeanTests.Support.loadBoundTime check
      "serve: a request head that is not UTF-8 gets 400 at once, not after the deadline \
        (within 3 s)" ms1 (.ofMs 3000) (strict := true)
    let long := s!"GET /{tok}/ HTTP/1.1\r\nX: {String.ofList (List.replicate 70000 'a')}".toUTF8
    let (l2, _) ← rawAnswer srv.port long
    check "serve: a head longer than 64 KiB without its end gets 431"
      (l2.startsWith "HTTP/1.1 431") l2
    -- a head a little over 64 KiB whose end arrives in the same reads: 431 too
    let host := s!"GET /{tok}/ HTTP/1.1\r\nHost: 127.0.0.1:{srv.port}\r\nX: "
    let pad (n : Nat) : ByteArray :=
      (host ++ String.ofList (List.replicate (n - host.length - 4) 'a') ++ "\r\n\r\n").toUTF8
    let (l4, _) ← rawAnswer srv.port (pad (maxHeadBytes + 100))
    check "serve: a head a little over 64 KiB with its end is 431, not answered"
      (l4.startsWith "HTTP/1.1 431") l4
    let st : Site := { root := ← IO.FS.realPath site, port := srv.port, token := tok }
    let atLimit ← (← answerHead st (pad maxHeadBytes)).toBytes FS.disk
    let over ← (← answerHead st (pad (maxHeadBytes + 1))).toBytes FS.disk
    let first (b : ByteArray) : String := ((Ideil.Rt.IO.decodeLossy b).splitOn "\r\n").headD ""
    check "serve: a head of exactly 64 KiB, its blank line included, is read; one byte more is 431"
      (!(first atLimit).startsWith "HTTP/1.1 431" && (first over).startsWith "HTTP/1.1 431")
      s!"{first atLimit} / {first over}"
    let (l3, _) ← rawAnswer srv.port
      s!"GET /{tok}/ HTTP/1.1\r\nHost: 127.0.0.1:{srv.port}\r\n\r\n".toUTF8
    check "serve: a good head is still answered" (l3.startsWith "HTTP/1.1 200") l3
    -- nosniff on every kind of answer
    let hdr ← Ideil.Rt.IO.spawnUngated
      { cmd := "/usr/bin/curl", args := #["-s", "-D", "-", "-o", "/dev/null", "--max-time", "5",
          srv.url], stderr := .null }
    let hs ← match hdr.stdout? with | some f => f.readToEnd | none => pure .empty
    discard <| hdr.wait
    check "serve: a page's answer carries X-Content-Type-Options: nosniff"
      (((Ideil.Rt.IO.decodeLossy hs).splitOn "X-Content-Type-Options: nosniff").length == 2) ""
    check "serve: so do the short answers (403, 404, 400) and a redirect"
      ([textResponse 404 "Not Found" "GET", textResponse 400 "Bad Request" "GET",
        redirect "/x/"].all fun b =>
          ((Ideil.Rt.IO.decodeLossy b).splitOn "X-Content-Type-Options: nosniff").length == 2) ""
    -- a client that sends a byte every 100 ms: dropped at the whole head's deadline (300 ms),
    -- which a timeout per read would never reach
    let c ← Ideil.Rt.IO.spawnUngated
      { cmd := "/usr/bin/nc", args := #["127.0.0.1", toString srv2.port], stdin := .piped,
        stdout := .null, stderr := .null }
    -- the client sends a byte every 100 ms for six seconds, so a deadline of each read never ends
    -- it: the server drops it while it still sends (the state, not a measured time, decides)
    let stopTrickle ← IO.mkRef false
    let sentAll ← IO.mkRef false
    let trickle ← IO.asTask (prio := .dedicated) do
      let head := "GET /trickle HTTP/1.1\r\nX-Slow: " ++ String.ofList (List.replicate 40 'a')
      for b in head.toUTF8 do
        if ← stopTrickle.get then return
        if let some i := c.stdin? then try i.writeAll (ByteArray.empty.push b) catch _ => return
        IO.sleep 100
      sentAll.set true
    waitActive check "serve: a trickling client is served" srv2 1 3000
    waitActive check "serve: a trickling client is dropped" srv2 0 30000
    let whileSending := !(← sentAll.get)
    stopTrickle.set true
    discard <| IO.wait trickle
    stopAll #[c]
    check "serve: a client trickling a byte every 100 ms is dropped at the 300 ms deadline of \
      the whole head, while it still sends" whileSending s!"{whileSending}"
  finally
    srv.stop
    srv2.stop
    rmLinks site

/-! ## 6. Ranges and `HEAD` from the metadata -/

/-- The answer of the server to `curl -s -i` (`-I` for `HEAD`) of `url` with the headers `extra`:
the status line, the head and the body. -/
def fetch (url : String) (extra : Array String := #[]) (headOnly := false) :
    IO (String × String × ByteArray) := do
  let c ← Ideil.Rt.IO.spawnUngated
    { cmd := "/usr/bin/curl", args := #["-s", "--max-time", "10", if headOnly then "-I" else "-i"]
        ++ extra ++ #[url], stderr := .null }
  let out ← match c.stdout? with | some f => f.readToEnd | none => pure .empty
  discard <| c.wait
  let sep := (findBytes out "\r\n\r\n" 0).getD out.size
  let headTxt := Ideil.Rt.IO.decodeLossy (out.extract 0 sep)
  return ((headTxt.splitOn "\r\n").headD "", headTxt, out.extract (sep + 4) out.size)

/-- The value of the header `name` in the head `h`, or `""`. -/
def headerOf (h : String) (name : String) : String :=
  ((h.splitOn "\r\n").findSome? fun l =>
    if l.toLower.startsWith (name.toLower ++ ": ") then some (l.drop (name.length + 2)).toString
    else none).getD ""

/-- Creates the file `p` with each `(off, b)` of `parts` written at the byte `off`, in order (the
bytes between stay holes). -/
def writeAt (p : System.FilePath) (parts : List (Nat × ByteArray)) : IO Unit := do
  let f ← Ideil.Rt.IO.Fd.openWrite p
  try
    for (off, b) in parts do
      discard <| f.seek off
      f.writeAll b
  finally f.close

/-- The highest resident size of this process (KiB) that a sampler saw while `k` ran, and the size
before it. The sampler reads the task information every 2 ms (`Ideil.Rt.Proc.sample`). -/
def peakRss (k : IO Unit) : IO (Nat × Nat) := do
  let pid := (← IO.Process.getPID).toNat
  let now : IO Nat := do return ((← Ideil.Rt.Proc.sample pid).map (·.1)).getD 0
  let before ← now
  let peak ← IO.mkRef before
  let done ← IO.mkRef false
  let sampler ← IO.asTask (prio := .dedicated) do
    -- bounded: at most 60 s of samples
    LeanTests.Support.waitUntil (stepMs := 2) (limitMs := 60000) do
      let r ← now
      peak.modify (max r)
      done.get
  try k finally done.set true
  discard <| IO.wait sampler
  return (before, ← peak.get)

private def rangeChecks (check : Check) : IO Unit := withTempDir fun t => do
  let site := t / "site"
  IO.FS.createDirAll site
  IO.FS.writeFile (site / "ten.txt") "0123456789"
  -- 200 MiB with "MID" at 100 MiB and "END" at its end; 5 GiB with "END" at its end: holes else
  let mib := 1024 * 1024
  writeAt (site / "big.bin") [(100 * mib, "MID".toUTF8), (200 * mib - 3, "END".toUTF8)]
  writeAt (site / "huge.bin") [(5 * 1024 * mib - 3, "END".toUTF8)]
  let srv ← listen site
  try
    let u (n : String) := srv.url ++ n
    let (s1, h1, b1) ← fetch (u "big.bin") #["-H", s!"Range: bytes={100 * mib}-{100 * mib + 2}"]
    check "serve range: a span in the middle of a 200 MiB file is 206 with exactly its bytes"
      (s1.startsWith "HTTP/1.1 206" && b1 == "MID".toUTF8 &&
        headerOf h1 "Content-Range" == s!"bytes {100 * mib}-{100 * mib + 2}/{200 * mib}" &&
        headerOf h1 "Content-Length" == "3") s!"{s1} {headerOf h1 "Content-Range"}"
    let (s2, h2, b2) ← fetch (u "huge.bin") (headOnly := true)
    check "serve HEAD: a 5 GiB file's size from its metadata, no body"
      (s2.startsWith "HTTP/1.1 200" && headerOf h2 "Content-Length" == toString (5 * 1024 * mib) &&
        b2.isEmpty) s!"{s2} {headerOf h2 "Content-Length"} {b2.size}"
    let (s3, h3, b3) ← fetch (u "huge.bin") #["-H", "Range: bytes=-3"]
    check "serve range: the last 3 bytes of a 5 GiB file (larger than any whole read)"
      (s3.startsWith "HTTP/1.1 206" && b3 == "END".toUTF8 &&
        headerOf h3 "Content-Range" ==
          s!"bytes {5 * 1024 * mib - 3}-{5 * 1024 * mib - 1}/{5 * 1024 * mib}") s!"{s3} {h3}"
    -- hostile and unusual Range headers on a 10-byte file (RFC 9110, section 14)
    let ask (r : String) : IO (String × String × String) := do
      let (st, h, b) ← fetch (u "ten.txt") #["-H", s!"Range: {r}"]
      return ((st.splitOn " ").getD 1 "", headerOf h "Content-Range",
        Ideil.Rt.IO.decodeLossy b)
    let cases : List (String × (String × String × String)) := [
      ("bytes=2-4", ("206", "bytes 2-4/10", "234")),
      ("bytes=7-", ("206", "bytes 7-9/10", "789")),
      ("bytes=-2", ("206", "bytes 8-9/10", "89")),
      ("bytes=0-99999999999999999999999", ("206", "bytes 0-9/10", "0123456789")),
      ("bytes=10-20", ("416", "bytes */10", "")),
      ("bytes=-0", ("416", "bytes */10", "")),
      ("bytes=5-3", ("200", "", "0123456789")),
      ("bytes=0-1,4-5", ("200", "", "0123456789")),
      ("bytes=abc", ("200", "", "0123456789")),
      ("bytes=1-2-3", ("200", "", "0123456789")),
      ("items=0-1", ("200", "", "0123456789")),
      ("bytes=-", ("200", "", "0123456789"))]
    let mut bad : Array String := #[]
    for (r, want) in cases do
      let got ← ask r
      if got != want then bad := bad.push s!"{r}: {got}"
    check "serve range: one span is 206, one the file cannot hold is 416 with bytes */size, \
        anything else is the whole file (200)" bad.isEmpty s!"{bad}"
    let (s4, h4, b4) ← fetch (u "ten.txt") #["-H", "Range: bytes=2-4"] (headOnly := true)
    check "serve HEAD: a range is ignored (200, the full length, no body)"
      (s4.startsWith "HTTP/1.1 200" && headerOf h4 "Content-Length" == "10" && b4.isEmpty) s4
    -- the memory of this process while 8 clients ask a byte of the 200 MiB file and one reads it
    -- whole: each answer takes one piece of 64 KiB, never the file
    let (before, peak) ← peakRss do
      let cs ← (Array.range 9).mapM fun i => Ideil.Rt.IO.spawnUngated
        { cmd := "/usr/bin/curl", args := #["-s", "--max-time", "30", "-o", "/dev/null"] ++
            (if i == 0 then #[] else #["-H", "Range: bytes=0-0"]) ++ #[u "big.bin"],
          stdout := .null, stderr := .null }
      for c in cs do discard c.wait
    check "serve memory: 8 one-byte ranges and a whole read of a 200 MiB file at once raise the \
        resident size by less than 64 MiB" (peak < before + 64 * 1024) s!"{before} → {peak} KiB"
  finally
    srv.stop

/-! ## 7. Stop -/

/-- Wait until `cond` holds, at most `ms` milliseconds (`LeanTests.Support.waitUntil`); whether
it holds then. -/
def waitFor (cond : IO Bool) (ms : Nat) : IO Bool := do
  LeanTests.Support.waitUntil cond ms (stepMs := 20)
  cond

/-- Wait until the stopped server `srv` has no task and no socket left, at most `ms` milliseconds;
whether it got there. -/
def waitStopped (srv : Server) (ms : Nat) : IO Bool := waitFor srv.stopped ms

/-- Wait until `srv` serves `n` connections, at most `ms` milliseconds; whether it does. -/
def activeIs (srv : Server) (n ms : Nat) : IO Bool := waitFor (do return (← srv.active.get) == n) ms

/-- The number of descriptors open in this process. -/
def openFds : IO Nat := return (← System.FilePath.readDir "/dev/fd").size

/-- Wait until the child `c` ends, at most `ms` milliseconds; whether it ended. -/
def endsWithin (c : Ideil.Rt.IO.Child) (ms : Nat) : IO Bool :=
  waitFor (do return (← c.tryWait).isSome) ms

/-- Kill and reap the children `cs` (`stopAll`), and close the parent's ends of their pipes, the
standard input too unless `stdinClosed`, so that the count of descriptors sees only the server's. -/
def release (cs : Array Ideil.Rt.IO.Child) (stdinClosed := false) : IO Unit := do
  stopAll cs
  for c in cs do
    unless stdinClosed do if let some f := c.stdin? then f.close
    if let some f := c.stdout? then f.close
    if let some f := c.stderr? then f.close

private def stopChecks (check : Check) : IO Unit := withTempDir fun t => do
  let site := t / "site"
  IO.FS.createDirAll site
  IO.FS.writeFile (site / "index.html") "SITE INDEX"
  writeAt (site / "big.bin") [(200 * 1024 * 1024 - 1, "x".toUTF8)]
  let fds0 ← openFds
  -- an idle connection: closed at the stop, not at the 10 s deadline
  let srv ← listen site
  let idle ← idleConns srv.port 1
  let held ← activeIs srv 1 3000
  srv.stop
  let gone ← waitStopped srv 2000
  let mut peerSaw := false
  for c in idle do peerSaw ← endsWithin c 2000
  release idle
  check "serve stop: an idle connection is closed at once, and the server leaves no task"
    (held && gone && peerSaw) s!"{held} {gone} {peerSaw}"
  -- a request whose head is half sent before the stop gets no answer when it ends after it
  let srv ← listen site
  let c ← Ideil.Rt.IO.spawnUngated
    { cmd := "/usr/bin/nc", args := #["127.0.0.1", toString srv.port], stdin := .piped,
      stderr := .null }
  if let some i := c.stdin? then
    i.writeAll s!"GET /{srv.token}/ HTTP/1.1\r\nHost: 127.0.0.1:{srv.port}\r\n".toUTF8
  let held ← activeIs srv 1 3000
  srv.stop
  if let some i := c.stdin? then
    (try i.writeAll "\r\n".toUTF8 catch _ => pure ())
    i.close
  let ended ← endsWithin c 3000
  let out ← match c.stdout? with | some f => f.readToEnd | none => pure .empty
  release #[c] (stdinClosed := true)
  let gone ← waitStopped srv 2000
  check "serve stop: a request half sent before the stop gets no answer"
    (held && ended && out.isEmpty && gone) s!"{held} {ended} {Ideil.Rt.IO.decodeLossy out} {gone}"
  -- a client that reads a 200 MiB file slowly holds no task after the stop (the client itself
  -- still drains what its system received before it sees the end)
  let srv ← listen site
  let slow ← Ideil.Rt.IO.spawnUngated
    { cmd := "/usr/bin/curl", args := #["-s", "--max-time", "30", "--limit-rate", "16k", "-o",
        "/dev/null", srv.url ++ "big.bin"], stdout := .null, stderr := .null }
  let held ← activeIs srv 1 3000
  -- the reader has its first pieces: the server is in the middle of the body
  discard <| waitFor (pure false) 300
  srv.stop
  let gone ← waitStopped srv 2000
  release #[slow]
  check "serve stop: a slow reader of a large file does not keep the server or block the stop"
    (held && gone) s!"{held} {gone}"
  -- 32 connections, then the stop: all closed, and a request right after it is not answered
  let srv ← listen site
  let many ← idleConns srv.port 32
  let held ← activeIs srv 32 5000
  srv.stop
  let after ← status srv.url
  let gone ← waitStopped srv 3000
  let mut ends := 0
  for c in many do if ← endsWithin c 2000 then ends := ends + 1
  release many
  check "serve stop: 32 open connections are all closed, and a request right after the stop gets \
      no answer" (held && gone && ends == 32 && after != "200") s!"{held} {gone} {ends} {after}"
  -- a task that another unit of this process left can hold a descriptor for a moment
  let fds1 ← IO.mkRef 0
  let back ← waitFor (do fds1.set (← openFds); return (← fds1.get) ≤ fds0) 3000
  check "serve stop: no descriptor is left open (counted before the servers and after their stop)"
    back s!"{fds0} → {← fds1.get}"

/-! ## 8. The file an answer opens -/

/-- `k` with the stand-in `f` for a program that changes the site while the server answers. -/
private def withServeStandIn {α} (f : String → System.FilePath → IO Unit) (k : IO α) : IO α := do
  Ideil.Rt.TestHooks.serveStandIn.set (some f)
  try k finally Ideil.Rt.TestHooks.serveStandIn.set none

private def openChecks (check : Check) : IO Unit := withTempDir fun t => do
  let site := t / "site"
  let out := t / "outside"
  IO.FS.createDirAll (site / "sub")
  IO.FS.createDirAll out
  IO.FS.writeFile (site / "sub" / "f.txt") "INSIDE"
  IO.FS.writeFile (out / "f.txt") "OUTSIDE SECRET"
  let srv ← listen site
  try
    -- after the server checked the real path, the folder on it becomes a link out of the site
    let (st, _, body) ← withServeStandIn (fun step _ => do
        if step == "open" && !(← (site / "sub.orig").pathExists) then
          IO.FS.rename (site / "sub") (site / "sub.orig")
          WebTabLinks.symlink out (site / "sub")) (fetch (srv.url ++ "sub/f.txt"))
    let b := Ideil.Rt.IO.decodeLossy body
    check "serve open: a folder swapped for a link out of the site after the check is refused, \
        nothing outside is read" (st.startsWith "HTTP/1.1 404" && !(b.splitOn "SECRET").length > 1)
      s!"{st} {b}"
    -- the same answer without the swap: the file is served from the descriptor it opened
    try IO.FS.removeFile (site / "sub") catch _ => pure ()
    IO.FS.rename (site / "sub.orig") (site / "sub")
    let (st2, _, body2) ← fetch (srv.url ++ "sub/f.txt")
    check "serve open: the file inside is served from the one descriptor it opened"
      (st2.startsWith "HTTP/1.1 200" && body2 == "INSIDE".toUTF8) st2
  finally
    srv.stop
    try IO.FS.removeFile (site / "sub") catch _ => pure ()

/-- 32 clients ask at once for a page whose head does not end in its first 16 MiB: the process
reads one page head at a time (`pageHeadLock`), so its memory grows by less than 96 MiB. -/
private def pageHeadChecks (check : Check) : IO Unit := withTempDir fun t => do
  let site := t / "site"
  IO.FS.createDirAll site
  -- a 20 MiB page: an open head, then spaces (no end of the head in its first 16 MiB)
  writeAt (site / "big.html")
    [(0, "<html><head><script>".toUTF8), (20 * 1024 * 1024 - 1, " ".toUTF8)]
  let srv ← listen site
  try
    let (before, peak) ← peakRss do
      let cs ← (Array.range 32).mapM fun _ => Ideil.Rt.IO.spawnUngated
        { cmd := "/usr/bin/curl", args := #["-s", "--max-time", "60", "-o", "/dev/null",
            srv.url ++ "big.html"], stdout := .null, stderr := .null }
      for c in cs do discard c.wait
    -- one head of 16 MiB at a time and the copy its hashing makes: well under 96 MiB, where a read
    -- of each head at once would take 32 × 16 MiB
    check "serve memory: 32 requests at once for a page with a 16 MiB head raise the resident size \
        by less than 96 MiB" (peak < before + 96 * 1024) s!"{before} → {peak} KiB"
  finally
    srv.stop

/-- The hardening checks. -/
def run (check : Check) : IO Unit := do
  pureChecks check
  modelChecks check
  serverChecks check
  capChecks check
  headChecks check
  rangeChecks check
  stopChecks check
  openChecks check
  pageHeadChecks check

end ServeHardening
