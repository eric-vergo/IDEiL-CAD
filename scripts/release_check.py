#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Release check: what a published tree must not contain, and what it must.

Run on a tree exported by `scripts/release-tree.sh` (any folder of files; no git needed), it
reads every file and fails on:

  home-path   a path under a user's home folder whose account name is not one of the placeholder
              names the tests use (PLACEHOLDER_HOMES);
  scratch     a session scratch folder of the tools the tree was written with;
  session     a link to, or the id of, a working session;
  branch      the name of the working branch the tree was developed on;
  work-id     an identifier of a unit of work (a change set, a test pass, a review), also one
              with the word for a unit of work before or after it, or in brackets after a
              description of the work;
  round       a numbered working round or wave;
  diary       a working log or report named as such, or a record of the work by its own name;
  role        a word for a role of the development workflow (in a text or in a path);
  private     a word from the list of matters that are not public;
  workflow    a word of the development workflow used as such: a numbered decision, the report
              a worker returns, a brief for trying a build, a working round without its number,
              a unit of work and its gate, a wave by its place in the order, the steps that hand
              work over and land it, an offer of a change to the project it came from
              (PATTERNS["workflow"]);
  history     a comment or text that tells the history of the code instead of what it does
              (PATTERNS["history"]: a past habit, a former state, a change of a name or a
              value, a present contrasted with what came before);
  tag         a short work tag: one to three letters and one or two digits, maybe a letter or
              two and digits after: in capitals a word of its own; in lower case joined to a
              name by an underscore or a hyphen, before a file extension, a part of a path, or
              alone in backquotes (TAG_UPPER, TAG_LOWER); in a file name any part between
              `/`, `_`, `-` and `.` of that shape; except the common technical words of
              TAG_WORDS. In prose (`prose_of`: a text file, a code file's comments, a Lean
              file's comments, docstrings and strings without their `{…}` code) also a tag
              with a capital sub-tag (TAG_SUB_UPPER), a tag joined to a role word such as a
              review (TAG_ROLE) and a short letter-digit-letter tag (TAG_SHORT), none of them a
              hexadecimal word. In a Lean file only its comments, docstrings and strings are read
              (lean_prose): names in code are a proof's to pick;
  email       an e-mail address outside the reserved example domains (example.org, .invalid);
  dangling    a path under docs/, scripts/, LeanTests/, tests/, Ideil/, IdeilGui/, c/, manual/,
              proofs/ or mac/ (REF_ROOTS) that a text file names and the tree does not hold
              (what a build writes, BUILT, is not looked for);
  size        a file over 1 MiB;
  required    a missing README.md, LICENSE or SECURITY.md at the top.

The first fourteen are searched in every text file's lines and in every path. A hit is accepted when
a row of the allow-list covers it: `scripts/release-allow.txt` of the checked tree, one row a
line, `<rule> <path glob> <regular expression>`; the expression is searched in the hit's line
(for `dangling`, in the path named; for `tag`, in the tag found). A row that accepts nothing
is reported and fails the check, so the list cannot grow stale; the list's own lines are
expressions and are not searched.

What the check lets through on purpose, because honest text has the same words: a letter and
digits that are also a coordinate, a variable or an ordinary word (X0, PIN, a short name such as
Sk1) unless the word for a unit of work stands next to it, or a description of the work before
it in brackets (for X0 and PIN not after the sketcher, where they are coordinates, nor after a
capital "Notice"; X11 and S3 never); a wave without a number or a place in an order (a sine
wave, the wave equation, the first wave front, the whole, current, earlier, later or next wave,
a call such as `wave 2 14`); the words for building, landing and offering in their ordinary
sense (a press that lands on a row, a builder of rows, a closing round bracket, the gate
arguments of a circuit). It does not see work words that are ordinary English
either: a wave named by "this", "each" or "last", a number in words, a file name that other
projects ship too (MANIFEST.txt). What it refuses on purpose although honest text has it too: a
capital letter with one or two digits as a word of its own is a work tag to the check, also where
it names a surface or a sphere; a wave together with the word for its end, which physics can use
but which no honest text the check was tried on uses; such a line takes an allow row with its
reason.

The search patterns are stored in ROT13 (PATTERNS): this file and its tree then pass the check
without an exemption for the checker itself.

Python, not Lean: a check over plain files that must run on an exported tree without a build;
it writes nothing but the self-test's scratch folder.

    release_check.py TREE [--allow FILE]   check; exit 0 when nothing is found, 1 otherwise
    release_check.py TREE --paths PATH...  the findings of those files and folders of TREE only
                                           (for work on one part of a checkout)
    release_check.py TREE --files-from F   the tree is the files F lists (relative paths, each
                                           ended by a NUL byte), whatever else the folder holds: a checkout's
                                           tracked files, as scripts/release-check.sh --tracked
                                           passes them
    release_check.py --selftest            plant one fault per rule in a scratch tree; exit 0 iff
                                           each is caught under its rule, an allowed line passes,
                                           a stale allow row is reported and a clean tree passes
"""
import codecs
import fnmatch
import os
import re
import sys
import tempfile

LIMIT = 1024 * 1024
# With `--files-from`, the files the tree consists of (relative paths); None: every file found.
LISTED = None
# The allow-list of the checked tree; its rows are expressions, so its lines are not searched.
ALLOW = "scripts/release-allow.txt"
REQUIRED = ("README.md", "LICENSE", "SECURITY.md")
REF_ROOTS = ("docs", "scripts", "LeanTests", "tests", "Ideil", "IdeilGui", "c", "manual", "proofs", "mac")
# The account names of the made-up home folders in tests, fixtures and documentation.
PLACEHOLDER_HOMES = {"me", "u", "h", "x", "a", "abc", "someone", "user", "name", "you", "alice",
                     "bob", "runner", "Shared"}


def rot(text):
    """ROT13 of `text` (its own inverse)."""
    return codecs.decode(text, "rot13")


# rule -> regular expressions, ROT13 (decode one with `python3 -c "import codecs; ..."`).
PATTERNS = {
    "scratch": [r"/cevingr/gzc/pynhqr", r"/gzc/pynhqr-"],
    "session": [r"pynhqr\.nv/(pbqr|pung|funer)", r"\ofrffvba_[0-9N-Mn-m]{8,}", r"Pynhqr-Frffvba"],
    "branch": [r"pynhqr/vqrvy-", r"vqrvy-erfrnepu-fpbcr"],
    "work-id": [r"\o(E\q|SK|JC\q*|DN\q+|EI|ERY)-[0-9N-M][0-9N-Mn-m]*",
                r"(?<![+\j])(GE|RA|SR|GU|OC|CI|YO|GK|QZ|PY|YT|SH|QBP)\q+[n-m]?\o(?![-+.]?\q)",
                r"\oIVF-\q+", r"\o[jJ]\q{1,2}[n-m](?:\q{1,2}(?:eri)?|eri)\o",
                r"\o[Cc]npxntrf? (?:(?!F3\o|K[1]1\o)[N-M][n-m]?\q{1,2}[n-m]?|CVA)(?![\j-])",
                r"(?<![\j-])(?:Fx\q{1,2}[n-m]?|K(?!11\o)\q{1,2}|CVA) cnpxntr\o",
                r"\o(?:(?v:cnpxntrf?|oevrsf?|zrzb|jbexgerr|erivrjf?|erfrnepu|pbeerpgvbaf?|fxrgpure|tngrf?|ynaqvatf?)|abgvprf?)"
                r"\o[^()\a]{0,80}\((?:[^()\a]{0,40}[ ,])?Fx\q{1,2}[n-m]?(?:[ ,][^()\a]{0,40})?\)",
                r"\o(?:(?v:cnpxntrf?|oevrsf?|zrzb|jbexgerr|erivrjf?|erfrnepu|pbeerpgvbaf?|tngrf?|ynaqvatf?)|abgvprf?)"
                r"\o[^()\a]{0,80}\((?:K(?!11\o)\q{1,2}|CVA)\)"],
    "round": [r"\o[Ee]bhaq[ -]\q", r"\oebhaq-[n-m]+ cnpxntr", r"\oEBHAQ\q",
              r"\o(?:[Jj]nir[- ]|JNIR[- ]?)\q{1,2}[n-m]?\o(?!\.\q| \q)"],
    "diary": [r"\oavtug[ -](ybt|ercbeg)", r"AVTUG-(YBT|ERCBEG)", r"\oUNAQBSS\o", r"\oNTRAG-EHYRF\o", r"\oCYNA-\q",
              r"\oEHA YBT\o",
              r"\oYNAQVATF(?:\.zq)?\o",
              r"\oQRYGN\.zq\o",
              r"\oERIVRJ-(?:NO|PQRS)\o",
              r"\o(?:PBZZBA|OHVYQRE|PYBFR)\.zq\o",
              r"\oVQRNF\.zq\o"],
    "role": [r"\obirefrre", r"\objare('f)?\o", r"\oBJARE-YVFG", r"\ofragvary\o(?! (inyhr|yvar|ebj|olgr))",
             r"\o(fho)?ntragf?\o"],
    "private": [r"rzonetb", r"\ouryq onpx sebz gur ercbfvgbel\o", r"\oercbeg(rq)?\o.{0,40}\ocevingryl\o",
                r"\ocevingryl ercbegrq\o",
                r"\ouryq (irefb|punatr|chyy erdhrfg|CE|bar|pbqr|znggre|svk)\o",
                r"\o(irefb|sbex|chyy erdhrfg|punatr) (vf|fgnlf|erznvaf) uryq\o"],
    "workflow": [r"\oqrpvfvbaf? \q", r"\ounaq-?onpx", r"\oqbtsbbq",
                 r"\o(?:guvf|cerivbhf|rneyvre|yngre|jubyr|pheerag) ebhaq\o", r"\oraq bs (?:gur|guvf) ebhaq\o",
                 r"\oebhaq'f\o", r"\ofrngf?\o",
                 r"\ojbex cnpxntrf?\o", r"\oongpu[- ]tngr\o", r"\oONGPU TNGR\o",
                 r"\o(?:guvf|rnpu|rirel|lbhe|jubfr|nabgure|n|gur|bar|vgf) (?:ongpu|cnpxntr)(?:'f)? "
                 r"(?:tngr|oevrs|oenapu|jbexgerr|fgnghf|frng|bja ehaf|bjaf|ynaqrq|ynaqf|ynaqvat|vq)\o",
                 r"\oongpurf (?:ynaq|ynaqrq)\o", r"\oer-onfryvavat cnpxntr\o", r"\ocnpxntr vqf?\o",
                 r"\o(?:svefg|frpbaq|guveq|sbhegu|"
                 r"svsgu|fvkgu|friragu|rvtugu|avagu|gragu|pybfvat|cerivbhf) jnir\o"
                 r"(?!f?[- ](?:rdhngvbaf?|shapgvbaf?|sbezf?|sebagf?|cnpxrgf?|yratguf?|"
                 r"ahzoref?|irpgbef?|fcrrqf?|genvaf?|urvtugf?|nzcyvghqrf?|crevbqf?|cnggreaf?|thvqrf?|yrgf?)\o)",
                 r"\oraq bs (?:gur|n|rnpu|rirel|guvf) jnir\o",
                 r"\ojnir(?:'f)? (?:vqf?|oevrsf?|cnpxntrf?|tngrf?|raqf?|pybfrf?)\o",
                 r"\opybfvat ebhaq\o(?! oenpxrgf?\o| cneragurf)",
                 r"\oohvyqre(?:'f)? (?:ynaqf?|ynaqrq|tngrf|tngrq)\o",
                 r"\oynaqvat (?:chfu|oenapu|ybt|ebhaq|cebprqher)\o",
                 r"\o(?:na?|gur|rnpu|rirel|vgf|gurve|guvf|gung) hcfgernz bssref?\o",
                 r"\obssref? (?:gb|sbe) hcfgernz\o",
                 r"\oqbpf gb jevgr\o",
                 r"\otngr nethzragf\o(?! bs na?\o)",
                 r"\oohvyqre'f ebhaq\o"],
    "history": [r"(?<!\oor )(?<!\ovf )(?<!\oner )(?<!\ojnf )(?<!\ojrer )(?<!\oorra )(?<!\oorvat )\ohfrq gb\o",
                r"\ocerivbhfyl\o", r"\osbezreyl\o",
                r"\o(?:jnf|jrer|unf orra|unir orra) (?:punatrq|eranzrq|erjevggra) (?:gb|sebz|fb gung|va snibhe bs)\o",
                r"\oabj\o[^.;:]{0,80}\ovafgrnq bs\o", r"\ovafgrnq bs\o[^.;:]{0,80}\oabj\o",
                r"\oab ybatre (?:uvqrf|pybfrf|penfurf|qenjf|fubjf|arrqf|hfrf|jevgrf|nfxf|bcraf|ybfrf|oernxf|"
                r"snvyf|syvpxref|oybpxf|yrnxf|unatf|serrmrf|qrcraqf|erdhverf|jbexf|unccraf|nccrnef)\o"],
}
# The rules made of words match in any case (a capital at the start of a sentence); the others
# are shapes.
ANY_CASE = {"workflow", "history"}
RULES = {rule: [re.compile(rot(p), re.I if rule in ANY_CASE else 0) for p in pats]
         for rule, pats in PATTERNS.items()}
HOME = re.compile(r"(?:/Users|(?<![\w.~/>}$)-])/home)/([A-Za-z0-9._-]+)")
# A work tag: one to three letters and one or two digits, maybe a letter or two and more digits
# after; in capitals a word of its own, in lower case joined to a name by `_` or `-`, before a
# file extension, a part of a path, or alone in backquotes (two or three letters, or a letter,
# digits and a letter: a lone letter and digit there is a variable).
TAG_UPPER = re.compile(r"(?<![A-Za-z0-9$#@&+\\.%-])[A-Z]{1,3}\d{1,2}(?:[a-z]\d?)?(?![A-Za-z0-9+]|\.\d)"
                       r"(?! (?:Ultra|Max|Pro)\b)")  # not a machine's chip (an Apple M2 Ultra)
TAG_LOWER = re.compile(
    r"(?<![A-Za-z0-9$#@&+\\.])(?:"
    r"[a-z]{1,3}\d{1,2}(?:[a-z]{1,2}\d{0,2})?(?=[_-][A-Za-z])"          # before `_name`, `-name`
    r"|(?<=[A-Za-z0-9][_-])[a-z]{1,3}\d{1,2}(?:[a-z]{1,2}\d{0,2})?(?![A-Za-z0-9+]|\.\d)"  # after
    r"|[a-z]{1,3}\d{1,2}(?:[a-z]{1,2}\d{0,2})?(?=\.(?:%s)\b)"           # before `.txt`
    r"|(?<=/)(?:[a-z]{2,3}\d{1,2}|[a-z]\d{1,2}[a-z]{1,2}\d{0,2})(?=/)"   # a path part
    r"|(?<=`)(?:[a-z]{2,3}\d{1,2}|[a-z]\d{1,2}[a-z]{1,2}\d{0,2})(?=`)"   # in backquotes
    r")" % "|".join(("sh", "py", "txt", "list", "lean", "md", "json", "png", "log", "tsv", "html",
                     "mjs", "js", "c", "m", "toml", "svg", "pdf", "out", "expected")))
# A lower-case word of two letter-and-digit groups (maybe letters after): a tag with its sub-tag, in prose too.
TAG_DOUBLE = re.compile(r"(?<![A-Za-z0-9$#@&+\\.%/_-])[a-z]{1,3}\d{1,2}[a-z]{1,2}\d{1,2}[a-z]{0,8}(?![A-Za-z0-9+]|\.\d)")
TAG_PART = re.compile(r"[A-Za-z]{1,3}\d{1,2}(?:[a-z]{1,2}\d{0,2})?")
# A tag with an upper-case sub-tag, a word of its own (letters, digits, capitals, maybe digits: the second level
# of a work tag in capitals).
TAG_SUB_UPPER = re.compile(r"(?<![A-Za-z0-9$#@&+\\.%-])[A-Z]{1,3}\d{1,2}[A-Z]{1,2}\d{0,2}(?![A-Za-z0-9+]|\.\d)")
# A lower-case tag joined to a role word of the work (a review, a QA pass), in prose or in a path part.
TAG_ROLE = re.compile(r"(?<![A-Za-z0-9$#@&+\\.%/_-])[a-z]{1,3}\d{1,2}(?:[a-z]{1,2}\d{0,2})?(?:rev|review|qa)"
                      r"(?![A-Za-z0-9+]|\.\d)")
# A short lower-case tag in prose: a letter, a digit, a letter (not a hexadecimal word).
TAG_SHORT = re.compile(r"(?<![A-Za-z0-9$#@&+\\.%/_'-])[a-z]\d[a-z](?![A-Za-z0-9+']|\.\d)")
# Common technical words of that shape: function keys, encodings, digests, architectures,
# control-code and character-set names, heading levels, colour spaces, integer types, release
# candidates, library and format names, percentiles, coordinates.
# A function key: in capitals anywhere (F12), in lower case in a name (`shift_f10`) except right
# after `ideil-`, where it names a scratch folder or file by a tag (a function key there is a letter and digits).
FKEYS = {f"F{i}" for i in range(1, 25)}
FKEY_LOWER = re.compile(r"f(?:[1-9]|1\d|2[0-4])")
TAG_WORDS = ({f"h{i}" for i in range(1, 7)}
             | {"utf8", "utf16", "utf32", "sha1", "md5", "x86", "x64", "arm64", "i18n", "l10n", "c0",
                "c1", "g0", "g1", "x11", "p3", "py3", "mp4", "b64", "int8", "int16", "int32", "int64",
                "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "s3", "es6",
                "rc1", "rc2", "rc3", "md4c", "gif89a", "gif87a", "rot13", "app1", "sof0", "ss3", "ps1",
                "d3", "gpl3", "cc0", "re2", "fnv1a64", "w3c", "p2p", "e2e", "b2b", "i2c", "u2f", "h2o", "x0", "x1", "y0", "y1", "z0", "z9", "p50", "p90", "p95", "p99"})
EMAIL = re.compile(r"(?<![\w.%+-])[A-Za-z0-9._%+-]+@([A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,})\b")
# The domains reserved for examples (RFC 2606) and the placeholder addresses of tests.
EMAIL_OK = re.compile(r"(?:^|\.)(?:example\.(?:org|com|net)|invalid|test|example)$")
REF = re.compile(r"(?<![A-Za-z0-9_./~$}-])(?:%s)/[A-Za-z0-9_.+/@-]*[A-Za-z0-9_+/@-]" % "|".join(REF_ROOTS))
# What a build or a run writes (ignored by git, never in a tree): a Lake build folder, a site or
# manual output folder, a compiled module.
BUILT = re.compile(r"(?:^|/)(?:\.lake|_out)(?:/|$)|\.olean$")
# What follows a named path when it is a pattern or a prefix, not one file.
OPEN_ENDED = ("*", "<", "{", "$", "…", "[", "?", "%", "\\")


def files(tree, paths=()):
    """Every file of `tree` as a path relative to it, sorted; a `.git` folder is not entered. With
    `paths`, only those files and the files under those folders. When the command line named a list
    of files (LISTED), the tree is exactly those."""
    if LISTED is not None and not paths:
        return sorted(LISTED)
    out = []
    for top in [os.path.join(tree, p) for p in paths] or [tree]:
        if os.path.isfile(top):
            out.append(os.path.relpath(top, tree))
        for base, dirs, names in os.walk(top):
            dirs[:] = [d for d in dirs if not (base == tree and d == ".git")]
            out += [os.path.relpath(os.path.join(base, n), tree) for n in names]
    return sorted(set(out))


def text_of(path):
    """The file's text, or None for a binary file (a NUL byte in the first 8 KiB) or a link."""
    if os.path.islink(path):
        return None
    with open(path, "rb") as f:
        data = f.read()
    return None if b"\0" in data[:8192] else data.decode("utf-8", "replace")


# A fence line of a code block in Verso text (three or more backquotes, maybe a language and options), and an
# inline code span (maybe after a role such as {name}): code, not prose.
VERSO_FENCE = re.compile(r"^\s*```")
VERSO_CODE = re.compile(r"`[^`\n]*`")


def lean_prose(text):
    """The lines of a Lean file with its code blanked out: what is left is the text of its
    comments, docstrings and string literals (block comments nest; escapes in strings are
    followed), and the Verso text after a `#doc` line (a manual's prose) without its fenced
    code blocks and inline code spans. Identifiers in code are names a proof picks, not tags."""
    out, cur, depth, string, i = [], [], 0, False, 0
    verso, fenced = False, False
    n = len(text)
    if text.startswith("#doc"):  # a document from its first line: its Verso text from the next one
        j = text.find("\n")
        if j < 0:
            return [""]
        out.append(""); i = j + 1; verso = True
    while i < n:
        c = text[i]
        if verso:
            j = text.find("\n", i)
            j = n if j < 0 else j
            line = text[i:j]
            if VERSO_FENCE.match(line):
                fenced = not fenced
                out.append("")
            else:
                out.append("" if fenced else VERSO_CODE.sub(lambda m: " " * len(m.group(0)), line))
            i = j + 1
            if j == n:
                return out
            continue
        if c == "\n":
            out.append("".join(cur)); cur = []
            i += 1
            if not string and not depth and text.startswith("#doc", i):
                # the Verso text of a document: its prose is read from the next line on
                j = text.find("\n", i)
                j = n if j < 0 else j
                out.append(""); i = j + 1; verso = True
                if j == n:
                    return out
            continue
        if string:
            if c == "\\" and i + 1 < n and text[i + 1] != "\n":
                cur.append("  "); i += 2; continue
            if c == '"':
                string = False
            cur.append(c if c != '"' else " ")
        elif depth:
            if text.startswith("/-", i):
                depth += 1; cur.append("  "); i += 2; continue
            if text.startswith("-/", i):
                depth -= 1; cur.append("  "); i += 2; continue
            cur.append(c)
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            cur.append(text[i:j]); i = j
            continue
        elif text.startswith("/-", i):
            depth = 1; cur.append("  "); i += 2; continue
        elif c == "'" and (text.startswith("'\"'", i) or text.startswith("'\\\"'", i)):
            # a character literal of a quote, not the start of a string
            k = 3 if text.startswith("'\"'", i) else 4
            cur.append(" " * k); i += k
            continue
        elif c == '"':
            string = True; cur.append(" ")
        else:
            cur.append(" ")
        i += 1
    out.append("".join(cur))
    return out


def tag_hits(line, path=False, words=None):
    """The work tags of one line, or of one path (`path`: every part between `/`, `_`, `-` and
    `.` that has the shape is one); `words`: the line's prose (`prose_of`), where the shapes that a
    name in code may have are looked for too."""
    if path:
        return [p for p in re.split(r"[/_.@-]", line)
                if (TAG_PART.fullmatch(p) or TAG_ROLE.fullmatch(p) or TAG_SUB_UPPER.fullmatch(p))
                and p.upper() not in FKEYS and p.lower() not in TAG_WORDS]
    found = [m.group(0) for m in TAG_UPPER.finditer(line)]
    if words is not None:
        # the shapes that only prose is read for (a name in code may have them): a capital sub-tag, a tag joined to
        # a role word, a short letter-digit-letter (not hexadecimal, not a `\x3c` escape)
        found += [m.group(0) for m in TAG_SUB_UPPER.finditer(words) if not re.fullmatch(r"[0-9A-F]+", m.group(0))]
        found += [m.group(0) for m in TAG_ROLE.finditer(words)]
        found += [m.group(0) for m in TAG_SHORT.finditer(words)
                  if not re.fullmatch(r"[0-9a-f]+|x\d[0-9a-f]", m.group(0))]
    # (a hexadecimal word, a colour or a commit, and a `uXXXX` escape are not tags)
    found += [m.group(0) for m in TAG_DOUBLE.finditer(line)
              if not re.fullmatch(r"[0-9a-f]+|u[0-9a-f]{4}", m.group(0))]
    found += [m.group(0) for m in TAG_LOWER.finditer(line)
              if not (FKEY_LOWER.fullmatch(m.group(0)) and not line[:m.start()].endswith(("ideil-", "ideil_")))]
    return [t for t in found if t not in FKEYS and t.lower() not in TAG_WORDS]


# The files read as prose whole; in the others only their comments are prose (`prose_of`).
PROSE_EXT = (".md", ".txt", ".html", ".list")
CODE_COMMENT = {".sh": "#", ".py": "#", ".toml": "#", ".c": "//", ".h": "//", ".m": "//", ".js": "//", ".mjs": "//",
                ".css": None}


def prose_of(rel, line, prose):
    """The prose of one line of file `rel`: a text file's whole line; a Lean file's comments,
    docstrings and strings (`prose`, from `lean_prose`) without the `{…}` code of interpolated
    strings; a shell or Python file's comment (from a `#` at a word's start), a C-like file's `//`
    or `/* … */` comment; "" for anything else."""
    if rel.endswith(PROSE_EXT):
        return line
    if rel.endswith(".lean"):
        return re.sub(r"\{[^{}\n]*\}", " ", prose)
    ext = os.path.splitext(rel)[1]
    mark = CODE_COMMENT.get(ext)
    if mark == "#":
        m = re.search(r"(?:^|\s)#(.*)", line)
        return m.group(1) if m else ""
    if mark == "//":
        m = re.search(r"//(.*)|/\*(.*?)(?:\*/|$)|^\s*\*(.*)", line)
        return next((g for g in m.groups() if g), "") if m else ""
    return ""


def line_hits(line, path=False, prose=None, words=None):
    """The (rule, matched text) pairs of one line, or of one path (`path`), for the pattern rules;
    `prose`: the part of the line the tag rule reads (a Lean file's comments and strings); `words`:
    the line's prose (`prose_of`), read for the shapes a name in code may have."""
    out = [(rule, m.group(0)) for rule, pats in RULES.items() for p in pats for m in [p.search(line)] if m]
    out += [("home-path", m.group(0)) for m in HOME.finditer(line) if m.group(1) not in PLACEHOLDER_HOMES]
    out += [("tag", t) for t in tag_hits(line if prose is None else prose, path, words)]
    out += [("email", m.group(0)) for m in EMAIL.finditer(line) if not EMAIL_OK.search(m.group(1))
            and not m.group(1).endswith((".png", ".jpg", ".svg"))]
    return out


def ref_exists(tree, ref, after):
    """Whether the path `ref` named in a text is in `tree`: the file or folder itself, or, when the
    text goes on with a pattern character or the name is cut (`after`), something it is a prefix of.
    When the tree is a list of files (LISTED), the list decides, not the folder."""
    if BUILT.search(ref):
        return True
    open_ended = ref.endswith(".") or after.startswith(OPEN_ENDED)
    name = os.path.normpath(ref)
    if name == "." or name.startswith(".."):
        return True  # a path that leaves the tree (a test's escape attempt) names no file of it
    if LISTED is not None:
        return any(f == name or f.startswith(name + "/") or (open_ended and f.startswith(name))
                   for f in LISTED)
    full = os.path.join(tree, ref)
    if os.path.exists(full):
        return True
    parent, stem = os.path.split(full.rstrip("/"))
    if open_ended:
        return os.path.isdir(parent) and any(n.startswith(stem) for n in os.listdir(parent))
    return False


def scan(tree, paths=()):
    """Every finding of `tree` before the allow-list: (rule, path, line number, what, line). With
    `paths`, the findings of those files and folders only (and no `required` finding)."""
    out = []
    for name in () if paths else REQUIRED:
        if not os.path.isfile(os.path.join(tree, name)):
            out.append(("required", name, 0, "missing", name))
    for rel in files(tree, paths):
        path = os.path.join(tree, rel)
        if not os.path.islink(path) and os.path.getsize(path) > LIMIT:
            out.append(("size", rel, 0, f"{os.path.getsize(path)} bytes", rel))
        out += [(rule, rel, 0, what, rel) for rule, what in line_hits(rel, path=True)]
        text = None if rel == ALLOW else text_of(path)
        if text is None:
            continue
        lines = text.split("\n")
        prose = lean_prose(text) if rel.endswith(".lean") else lines
        for i, line in enumerate(lines, 1):
            words = prose_of(rel, line, prose[i - 1])
            out += [(rule, rel, i, what, line) for rule, what in line_hits(line, prose=prose[i - 1], words=words)]
            for m in REF.finditer(line):
                if not ref_exists(tree, m.group(0), line[m.end():]):
                    out.append(("dangling", rel, i, m.group(0), m.group(0)))
    return out


def allow_rows(path):
    """The rows of the allow-list at `path`: (line number, rule, path glob, compiled expression)."""
    rows = []
    if not os.path.isfile(path):
        return rows
    for i, line in enumerate(open(path, encoding="utf-8").read().split("\n"), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 2)
        if len(parts) != 3:
            raise SystemExit(f"release-check: {path}:{i}: a row is `<rule> <path glob> <expression>`")
        rows.append((i, parts[0], parts[1], re.compile(parts[2])))
    return rows


def check(tree, allow=None, paths=()):
    """Check `tree`; returns the lines to print for what is not accepted (empty: the tree passes).
    With `paths`, only those files and folders are read, and unused allow rows are not reported."""
    rows = allow_rows(allow or os.path.join(tree, ALLOW))
    used = set()
    out = []
    for rule, rel, n, what, line in scan(tree, paths):
        ok = False
        for i, r, glob, rx in rows:
            if r == rule and fnmatch.fnmatch(rel, glob) and rx.search(what if rule == "tag" else line):
                used.add(i)
                ok = True
        if not ok:
            where = f"{rel}:{n}" if n else rel
            out.append(f"{rule}: {where}: {what}" + (f" | {line.strip()[:120]}" if n and rule != "dangling" else ""))
    if not paths:
        out += [f"allow-list: row {i} ({r} {glob}) accepts nothing: remove it"
                for i, r, glob, _ in rows if i not in used]
    return out


def selftest():
    """One planted fault per rule, an allowed line, a stale allow row and a clean tree."""
    def put(root, rel, text):
        """Write `text` to `rel` under `root`, making its folders."""
        full = os.path.join(root, rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8") as f:
            f.write(text)

    def clean(root):
        """A tree the check accepts."""
        for name in REQUIRED:
            put(root, name, "text\n")
        put(root, "docs/a.md", "see scripts/b.sh and docs/a.md, tests/x/*.txt and /Users/me/proj\n")
        put(root, "scripts/b.sh", "echo ok\n")
        put(root, "tests/x/one.txt", "1\n")
        put(root, "scripts/release-allow.txt", "")

    plants = {
        "home-path": ("docs/p.md", "/Users/" + rot("wnarqbr") + "/x\n"),
        "scratch": ("docs/p.md", rot("/cevingr/gzc/pynhqr") + "-501/x\n"),
        "session": ("docs/p.md", rot("uggcf://pynhqr.nv/pbqr/frffvba_0123NOPQ") + "\n"),
        "branch": ("docs/p.md", "on " + rot("pynhqr/vqrvy-") + "x\n"),
        "work-id": ("docs/p.md", "the fix of " + rot("SK-NPP8") + "\n"),
        "round": ("docs/p.md", "in " + rot("ebhaq 7") + " this moved\n"),
        "diary": ("docs/p.md", "see the " + rot("avtug ercbeg") + "\n"),
        "role": ("docs/p.md", "the " + rot("birefrre") + " merges\n"),
        "private": ("docs/p.md", "under " + rot("rzonetb") + "\n"),
        "workflow": ("docs/p.md", "as " + rot("qrpvfvba") + " 12 says\n"),
        "history": ("docs/p.md", "the gate " + rot("hfrq gb") + " run twice\n"),
        "tag": ("docs/p.md", "the " + "T" "1b flow\n"),
        "email": ("docs/p.md", "write to someone@" + "real-mail.net\n"),
        "dangling": ("docs/p.md", "see docs/missing.md\n"),
        "size": ("docs/big.bin", "x" * (LIMIT + 1)),
        "required": (None, None),
    }
    ok = True
    with tempfile.TemporaryDirectory(prefix="release-check-") as d:
        base = os.path.join(d, "clean")
        clean(base)
        if check(base):
            print("selftest: the clean tree fails:", check(base)); ok = False
        for rule, (rel, text) in plants.items():
            root = os.path.join(d, rule)
            clean(root)
            if rel is None:
                os.remove(os.path.join(root, "SECURITY.md"))
            else:
                put(root, rel, text)
            got = check(root)
            if not got or not all(g.startswith(rule + ":") for g in got):
                print(f"selftest: planted {rule} not caught as such: {got}"); ok = False
        # a path that carries an id, an allowed line, and a stale row
        root = os.path.join(d, "path")
        clean(root)
        put(root, "tests/" + rot("DN" "1-01") + "_x.txt", "1\n")
        if not any(g.startswith("work-id:") for g in check(root)):
            print("selftest: an id in a path is not caught"); ok = False
        # the other shapes of the tag rule, the other homes, the new roots of dangling paths
        cases = [("tag", "tests/gui/" + "qa" "6_glyphs.txt", "1\n"),
                 ("tag", "docs/q.md", "run `" + "t" "1b`\n"),
                 ("tag", "docs/q.md", "the " + "th" "12_slots flow\n"),
                 ("tag", "docs/q.md", "see /tmp/" + "qa" "9/x\n"),
                 ("tag", "scripts/q.sh", "bash x/" + "v" "5.sh\n"),
                 ("tag", "Ideil/Q.lean", "-- the " + "B" "5 digests\ndef x := 1\n"),
                 ("home-path", "docs/q.md", "/" + "home/" + rot("wnarqbr") + "/x\n"),
                 ("dangling", "docs/q.md", "see Ideil/Missing.lean\n"),
                 ("history", "docs/q.md", "it is " + rot("ab ybatre penfurf") + "\n"),
                 ("workflow", "docs/q.md", "the " + rot("ongpu tngr") + " passed\n"),
                 ("workflow", "docs/q.md", rot("Qrpvfvba") + " 68 says so\n"),
                 ("diary", "docs/q.md", "the " + rot("CYNA") + "-3 checklist\n"),
                 ("tag", "Ideil/Q.lean", "def q := '\"'\ndef r := \"the " + "T" "1b flow\"\n"),
                 ("tag", "LeanTests/Q.lean", "def p := \"/tmp/ideil-" + "f" "3-import.lean\"\n"),
                 # the manual's Verso text, a docstring in each source folder, a tag with its sub-tag
                 ("tag", "manual/Manual/Q.lean", "import X\n#doc (Manual) \"Q\" =>\nThe " + "W" "12 flow.\n"),
                 ("tag", "manual/Manual/Q.lean", "#doc (Manual) \"Q\" =>\n\n```lean\ndef a := 1\n```\nsee " + "R" "5a\n"),
                 ("tag", "manual/Manual/Q.lean", "#doc (Manual) \"Q\" =>\nthe " + "w" "1b2rev file\n"),
                 ("tag", "Ideil/Q.lean", "/-- The " + "W" "1b2 rule. -/\ndef q := 1\n"),
                 ("tag", "IdeilGui/Q.lean", "/-- The " + "W" "12 rule. -/\ndef q := 1\n"),
                 ("tag", "proofs/IdeilProofs/Q.lean", "/-- As " + "R" "5a says. -/\ntheorem q : True := trivial\n"),
                 ("tag", "LeanTests/Q.lean", "/-- The " + "w" "1b2rev check. -/\ndef q := 1\n"),
                 ("tag", "docs/q.md", "the " + "w" "1b2 review\n"),
                 # a capital sub-tag, a tag joined to a role word, a short tag: in the four places (Markdown,
                 # a Lean docstring, the manual's Verso text, a script's comment) and in a file name
                 ("tag", "docs/q.md", "as " + "W" "1A4 found\n"), ("tag", "docs/q.md", "the " + "W" "1D batch\n"),
                 ("tag", "Ideil/Q.lean", "/-- As " + "r" "5arev says. -/\ndef q := 1\n"),
                 ("tag", "manual/Manual/Q.lean", "#doc (Manual) \"Q\" =>\nAfter " + "r" "5a, the rule.\n"),
                 ("tag", "scripts/q.sh", "x=1  # as " + "w" "1e asked\n"),
                 ("tag", "docs/q.md", "see the " + "W" "1D" "2 notes\n"),
                 ("tag", "Ideil/Q.lean", "-- the " + "w" "1d2qa pass\ndef q := 1\n"),
                 ("tag", "tests/gui/" + "r" "5arev_flow.txt", "1\n"),
                 ("work-id", "docs/q.md", "the " + rot("J1p12") + " review\n"),
                 ("work-id", "docs/q.md", "in " + rot("j" "1p12eri") + "/flow\n"),
                 ("work-id", "docs/q.md", "the worker " + rot("j" "2n6") + " found it\n"),
                 # the waves, the records and the steps of the work, and its units named with their word
                 ("round", "docs/q.md", rot("Jnir 1") + " starts\n"),
                 ("round", "docs/q.md", "in " + rot("jnir 2") + ", the view\n"),
                 ("round", "docs/q.md", "the " + rot("Jnir-1") + " notes\n"),
                 ("workflow", "docs/q.md", "after " + rot("gur frpbaq jnir") + "\n"),
                 ("workflow", "docs/q.md", rot("Gur ohvyqre ynaqf") + " it\n"),
                 ("workflow", "docs/q.md", "on " + rot("gur ynaqvat chfu") + "\n"),
                 ("workflow", "docs/q.md", rot("gur pybfvat ebhaq") + " runs it\n"),
                 ("workflow", "docs/q.md", "kept as " + rot("na hcfgernz bssre") + "\n"),
                 ("diary", "docs/q.md", "see the " + rot("EHA YBT") + "\n"),
                 ("diary", "docs/q.md", "see " + rot("YNAQVATF.zq") + "\n"),
                 ("diary", "docs/q.md", "from " + rot("QRYGN.zq") + "\n"),
                 ("work-id", "docs/q.md", "the " + rot("cnpxntr CVA") + " moves it\n"),
                 ("work-id", "docs/q.md", rot("Cnpxntr K" "0") + " is a memo\n"),
                 ("work-id", "docs/q.md", "the sketcher " + rot("cnpxntr (Fx1)") + "\n"),
                 ("work-id", "docs/q.md", "a research memo on the driver " + rot("(K" "0)") + "\n"),
                 ("work-id", "Ideil/Q.lean", "-- the " + rot("CVA cnpxntr") + "\ndef q := 1\n"),
                 ("work-id", "docs/q.md", "the sketcher and the memo " + rot("(Fx1, K" "0)") + "\n"),
                 ("work-id", "docs/q.md", "the sketcher " + rot("(Fx1 S)") + "\n"),
                 ("work-id", "docs/q.md", "the notice " + rot("(K" "0)") + "\n"),
                 ("diary", "docs/q.md", "see " + rot("VQRNF.zq") + "\n"),
                 ("workflow", "docs/q.md", "after " + rot("gur ohvyqre'f ebhaq") + "\n")]
        for rule, rel, text in cases:
            root = os.path.join(d, "case-" + str(cases.index((rule, rel, text))))
            clean(root)
            put(root, rel, text)
            got = check(root)
            # a work id of the w-shape is also a tag in prose: either rule may report it beside the other
            also = {"tag", "work-id"} if rule in ("tag", "work-id") else {rule}
            if not any(g.startswith(rule + ":") for g in got) or \
                    not all(g.split(":", 1)[0] in also for g in got):
                print(f"selftest: {rule} in {rel} not caught as such: {got}"); ok = False
        # what must pass: technical words of the shape, a variable in Lean code, a reserved
        # mail domain, an Apple chip, a build folder, a version, a lone letter and digit
        root = os.path.join(d, "fine")
        clean(root)
        put(root, "docs/f.md", "F12 and UTF8, SHA1, x86, an M2 Ultra, v4.35.0, `x0`, a@example.org,"
                               " manual/_out/html-multi, the h1 heading\n")
        put(root, "Ideil/F.lean", "def f (h1 : B" "0 = B" "0) := h1\n")
        # waves, points, codes and keys in their ordinary sense, and a short name alone
        put(root, "docs/p.md", "A sine wave of period 2, (wave 2 14 5 1.4 6), the wave equation, the first wave front,"
                               " the second wave-number, the next wave arrives.\n"
                               "The initial point (X0), a PIN code (PIN), personal identification number (PIN),"
                               " Build (F7).\n"
                               "The package's pin moves; the pin of each package; the lattice package of Mathlib.\n"
                               "A closing round bracket; the press lands on the row; upstream offers no API;"
                               " the run log.\n"
                               "The block Sk1 and the point X0 of the sketch.\n"
                               "The whole wave is reflected; the current, an earlier and a later wave of research.\n"
                               "Install the X11 package; the package S3 bucket; the gate arguments of a circuit.\n"
                               "Notice that the personal identification number (PIN) has four digits.\n"
                               "The sketcher places the first point at the origin (X0); the sketcher's points (X0, Y0).\n")
        # the shapes read only in prose: names in code, hexadecimal words, an escape, an interpolated name, words
        put(root, "docs/g.md", "the W" "3C example, end to end (e" "2e), P" "2P, colour CC" "3E44, U+D" "83D, I" "2C\n")
        put(root, "scripts/g.py", "x" "1b = BIG" "50K + r" "9b  # see the W" "3C note\n")
        put(root, "Ideil/G.lean", "def g (s" "3b : Nat) : String := s!\"{s" "3b} \\\\x" "3c\"\n")
        # in Verso text: code in a fenced block and in an inline span, a colour, an escape
        put(root, "manual/Manual/F.lean", "#doc (Manual) \"F\" =>\n\n```lean\ndef " + "q" "1b2 := 1\n```\n"
                                          "The level {name}`" + "S" "1` and `" + "T" "1b` are code; ff7b72, u00e9.\n")
        if check(root):
            print("selftest: legitimate shapes fail:", check(root)); ok = False
        root = os.path.join(d, "allowed")
        clean(root)
        put(root, "docs/p.md", "the lock's " + rot("bjare") + " file\n")
        put(root, "scripts/release-allow.txt", "role docs/*.md " + rot("bjare") + " file\n")
        if check(root):
            print("selftest: an allowed line fails:", check(root)); ok = False
        put(root, "docs/p.md", "nothing\n")
        if not any(g.startswith("allow-list:") for g in check(root)):
            print("selftest: a stale allow row is not reported"); ok = False
    print("release-check selftest:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def main(argv):
    """Command line: TREE [--allow FILE] [--paths PATH...] | --selftest."""
    if argv[1:] == ["--selftest"]:
        return selftest()
    args = argv[1:]
    allow = None
    if "--allow" in args:
        i = args.index("--allow")
        allow = args[i + 1]
        del args[i:i + 2]
    if "--files-from" in args:
        i = args.index("--files-from")
        global LISTED
        with open(args[i + 1], encoding="utf-8") as f:
            LISTED = {name for name in f.read().split("\0") if name}
        del args[i:i + 2]
    paths = ()
    if "--paths" in args:
        i = args.index("--paths")
        paths = tuple(args[i + 1:])
        del args[i:]
    if len(args) != 1 or not os.path.isdir(args[0]):
        print("usage: release_check.py TREE [--allow FILE] [--files-from F] [--paths PATH...] | --selftest",
              file=sys.stderr)
        return 2
    bad = check(os.path.abspath(args[0]), allow, paths)
    for line in bad:
        print(line)
    print(f"release-check: {len(files(args[0], paths))} files, {len(bad)} finding(s):", "FAIL" if bad else "PASS")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
