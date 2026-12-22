#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Toolchain gate: no suite can pick up the toolchain `elan default` names.

The toolchain a suite runs under is fixed in one place (docs/design/testing.md):
`scripts/env.sh`, sourced by `scripts/home-isolate.sh`, and its Python twin `home_isolate.pin_toolchain`
read this checkout's `lean-toolchain` and put that toolchain's own bin first on PATH, without asking
elan. This check fails, naming the file and line, when a suite could still reach elan's default:

  A. a bare `lean` or `lake` (a shell command, or the program of a Python / JavaScript process call)
     in a file that does not go through that set-up (sources env.sh or home-isolate.sh, imports
     home_isolate or the pty harness); a full path to a toolchain's own bin
     (`"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake"`, `"$tc/bin/lean"`) is fine. `$ELAN_HOME/bin/lake` is a
     full path too, but to elan's proxy, which takes the toolchain from the folder's lean-toolchain
     and installs it when missing: it is how the test projects are built on purpose (their own
     toolchain), and rule F keeps the checkout's own proofs gate off it;
  B. a bare `elan` other than `elan --version` (`elan toolchain list` and the like read elan's state:
     ask `ideil_toolchain_dir <name>` / `home_isolate.toolchain_dir(name)` instead);
  C. a Lake project under tests/ (a folder with a lakefile) without a `lean-toolchain`
     that names one toolchain; another toolchain than the checkout's is fine (its tests run it by full
     path and skip, naming it, when it is not installed);
  D. a script that writes a lakefile but never a `lean-toolchain`;
  E. elan's proxies put on PATH ahead of the pinned toolchain (a PATH that names elan's bin without
     IDEIL_SUITE_TOOLCHAIN_DIR before it), outside the set-up itself;
  F. the set-up itself: with a fake ELAN_HOME whose default is another toolchain and whose `lean`
     proxy answers for that default, sourcing env.sh (and calling the Python twin) from a folder with
     no lean-toolchain must give the checkout's toolchain first on PATH; without ELAN_HOME both must
     look in the real home's .elan (IDEIL_REAL_HOME) and not in a scratch HOME's; with an ELAN_HOME that
     lacks the toolchain and a recording elan proxy on PATH, both must fail closed (env.sh status 1,
     the twin RuntimeError) and leave no `lean` or `lake` that reaches the proxy; home-isolate.sh must
     source env.sh and `home_isolate.isolate` must call `pin_toolchain`; under an ELAN_HOME whose
     bin holds recording proxies and no toolchain, `scripts/proofs-check.sh` must exit non-zero
     without calling them, and `scripts/qa.sh` must stop when sourcing env.sh fails;
  G. `elan default` run by any script, the exempt ones included: a script must not change the
     machine's default toolchain. On macOS `scripts/bootstrap.sh --toolchain-only` also runs under a
     scratch ELAN_HOME whose `elan` only records its arguments: it must install the checkout's
     toolchain, never run `elan default`, and print the `elan default <toolchain>` command for those
     who want it; and once more with an `elan` whose install fails: it must exit non-zero and not
     say that the toolchain was installed.
  I. a bare `lean` or `lake` in a script that runs under a scratch HOME (it sources
     home-isolate.sh, imports home_isolate or the pty harness, or sets `HOME=` on the command):
     even with the set-up's PATH first it is a name that elan's proxies answer once PATH changes, so
     such a script runs the pinned toolchain's own by its full path
     (`"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake"`); a command given to a stage runner (`stage <name>
     <seconds> lake …`, `step <name> lake …`) or to `bash -c '…'` counts as a call;
  H. the checkout's nested Lake packages (a folder with a manifest that requires the checkout by
     the path `..`: proofs/, manual/; a folder that the checkout's manifest requires by path:
     sketch/ and cadview/; or one that requires such a folder by path: sketch-proofs/) pin what the
     checkout pins: their lean-toolchain equals the checkout's, and every git package their
     manifest shares with the checkout's manifest (LeAnTeX, leancad), by its name or by its
     repository's URL (leancad_proofs, a package in leancad's repository), is at the checkout's
     revision, and so is every `rev` their `lakefile.toml` requires such a package at. Lake copies these pins when a package is added; nothing updates them afterwards, so a
     toolchain, LeAnTeX or leancad bump must touch each copy.

The Lean test mains run the product's own resolution (IDEiL's toolchain by its folder, another one
by its path) under the PATH their runner pinned; they are not scanned here.

Python, not Lean: a gate over plain source text and two shell probes that must run without a build;
it writes only in a temporary folder.

    toolchain-suites-check.py [--root DIR]   check; exit 0 when nothing is found, 1 otherwise, 2 usage
    toolchain-suites-check.py --selftest     plant one case per rule; exit 0 iff each is caught
"""
import os
import re
import subprocess
import sys
import tempfile

SCAN = ("tests", "scripts")
FIXTURE_SCAN = ("tests",)
SKIP_DIRS = {"node_modules", "shots", ".lake", "__pycache__", ".git"}
EXTS = (".sh", ".py", ".mjs", ".js")
# The set-up itself, and this check (its texts name every pattern).
CENTRAL = {"scripts/env.sh", "scripts/home-isolate.sh", "scripts/home_isolate.py",
           "scripts/toolchain-suites-check.py"}
# Files outside the rules, with the reason.
EXEMPT = {
    "scripts/bootstrap.sh": "sets up a new machine (installs elan and the toolchain); not a suite",
    "scripts/trust-suites-check.py": "plants a lakefile for its own static self-test; runs no Lake",
}
# Lake projects without a lean-toolchain, with the reason.
EXEMPT_FIXTURES = {
    "tests/fixtures/review": "the golden reference folder: a lean-toolchain would add a row to the "
                               "explorer every golden shows; it runs no Lake build, and the app's "
                               "`lean` in a project without one is the pinned toolchain on PATH",
}
# Going through the toolchain set-up.
SETUP = re.compile(r"\benv\.sh\b|home-isolate\.sh|\bhome_isolate\b|\bharness_py\b")
# A shell command word: after a separator or a keyword, past `VAR=value` prefixes.
SH_CMD = re.compile(
    r"(?:^|[;&|(!{`]|\$\(|\b(?:then|do|else|elif|if|while|until|exec|time|xargs|command|nice)\s)"
    r"\s*(?:[A-Za-z_]\w*=(?:\"[^\"]*\"|'[^']*'|[^\s\"';|&]*)\s+)*"
    r"(lean|lake|elan)(?=\s|$|[;&>])(\s+--version\b)?")
# A variable set to a bare program name (`lake=lake`), run later as "$lake".
SH_ASSIGN = re.compile(r"\b[A-Za-z_]\w*=(lean|lake|elan)(?=\s|$|[;&])()")
# The same with a variable whose name says it holds the program (`lake=lake`): rule I reads only
# these (`layout=lean` is a word, not a program).
SH_ASSIGN_PROG = re.compile(r"\b\w*(?:lake|lean)\w*=(lean|lake)(?=\s|$|[;&])()")
# A command given to a stage runner of the gates (`stage build 600 lake build`, `step reach lake …`)
# or to `bash -c '…'`.
SH_WRAPPED = re.compile(r"\b(?:stage|tstage|step)\s+[\w-]+\s+(?:\d+\s+)?(lean|lake)(?=\s|$)()")
SH_BASH_C = re.compile(r"\bbash\s+-c\s+['\"]\s*(lean|lake)(?=\s|$)()")
# A bare call with `HOME=` set on its own command line.
SH_INLINE_HOME = re.compile(r"(?:^|[;&|(\s])HOME=\S*\s+(?:[A-Za-z_]\w*=\S*\s+)*(lean|lake)(?=\s|$)")
# Running under a scratch HOME.
SCRATCH_HOME = re.compile(r"home-isolate\.sh|\bhome_isolate\b|\bharness_py\b")
# A process call whose program is a bare name (Python subprocess, Node child_process, which()).
PY_CALL = re.compile(
    r"\b(?:run|Popen|call|check_call|check_output|spawn|spawnSync|execFile|execFileSync|execSync|"
    r"exec|which)\(\s*\[?\s*[\"'](lean|lake|elan)(?=[\"'\s])((?:[\"']\s*,\s*[\"']|\s)--version)?")
# A double-quoted shell string with no command substitution in it (its words are text).
SH_TEXT = re.compile(r'"(?:[^"\\$]|\\.|\$(?!\())*"')
# A PATH that names elan's bin.
ELAN_PATH = re.compile(r"\bPATH=\S*?(?:ELAN_HOME|\.elan)\}?/bin")
# A shell or Python write of a lakefile.
LAKEFILE_WRITE = re.compile(r">\s*[\"']?[^\s\"';|&]*lakefile\.(?:toml|lean)|tee\s+\S*lakefile\.")
PY_LAKEFILE_WRITE = re.compile(r"lakefile\.(?:toml|lean).*(?:[\"']w[\"']|write_text|writeFileSync)|"
                               r"(?:write_text|writeFileSync).*lakefile\.(?:toml|lean)")
TOOLCHAIN_TEXT = re.compile(r"^[A-Za-z0-9._:/+-]+$")
# `elan default` as a shell command (quoted text and comments are stripped first) or as the start
# of a process call's argument list.
SH_DEFAULT = re.compile(
    r"(?:^|[;&|(!{`]|\$\(|\b(?:then|do|else|elif|if|while|until|exec|time|command|nice)\s)"
    r"\s*(?:[A-Za-z_]\w*=(?:\"[^\"]*\"|'[^']*'|[^\s\"';|&]*)\s+)*"
    r"(?:\S*/)?elan\s+default\b")
PY_DEFAULT = re.compile(r"[\"'](?:\S*/)?elan[\"']\s*,\s*[\"']default[\"']")


def strip_comment(line):
    """`line` without a trailing shell comment (a `#` after a blank, outside quotes)."""
    q = None
    for i, c in enumerate(line):
        if q:
            if c == q:
                q = None
        elif c in "\"'":
            q = c
        elif c == "#" and (i == 0 or line[i - 1] in " \t"):
            return line[:i]
    return line


HEREDOC = re.compile(r"<<-?\s*[\"']?(\w+)[\"']?")


def code_lines(text, shell):
    """(line number, code, words) for each line of `text` that is not a comment: `code` without a
    trailing shell comment, `words` also without the text of plain double-quoted strings (in shell),
    and `None` for `words` on the lines of a shell here-document (data, or a Python program)."""
    out, end = [], None
    for n, ln in enumerate(text.splitlines(), 1):
        if end is not None:
            if ln.strip() == end:
                end = None
            elif not ln.lstrip().startswith(("#", "//")):
                out.append((n, ln, None))
            continue
        if ln.lstrip().startswith(("#", "//", "*")):
            continue
        if not shell:
            out.append((n, ln, ln))
            continue
        code = strip_comment(ln)
        out.append((n, code, SH_TEXT.sub('""', code)))
        m = HEREDOC.search(code)
        if m:
            end = m.group(1)
    return out


def bare_calls(rel, text, scratch=False):
    """[(line, program, is `--version`)] of the bare program calls in file `rel` (a here-document's
    lines are read as a Python program); a command given to a stage runner or to `bash -c` counts.
    `scratch`: the calls rule I reads (an assignment only to a variable named for the program)."""
    shell = rel.endswith(".sh")
    found = []
    for n, code, words in code_lines(text, shell):
        if shell and words is not None:
            rxs = ((SH_CMD, words), (SH_ASSIGN_PROG if scratch else SH_ASSIGN, words),
                   (SH_WRAPPED, words), (SH_BASH_C, code))
        else:
            rxs = ((PY_CALL, code),)
        for rx, txt in rxs:
            for m in rx.finditer(txt):
                found.append((n, m.group(1), bool(m.group(2))))
    return found


def scratch_findings(rel, text):
    """The findings of rule I in file `rel`: bare `lean` / `lake` calls when the file runs under a
    scratch HOME, and any with `HOME=` set on the same command."""
    shell = rel.endswith(".sh")
    lines = code_lines(text, shell)
    code = "\n".join(c for _, c, _ in lines)
    bad = []
    why = ("under a scratch HOME (run the pinned toolchain's own by its full path, "
           "\"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/{0}\")")
    if SCRATCH_HOME.search(code):
        for n, prog, _ in bare_calls(rel, text, scratch=True):
            if prog != "elan":
                bad.append(f"{rel}:{n}: bare `{prog}` " + why.format(prog))
    elif shell:
        for n, _, words in lines:
            for m in SH_INLINE_HOME.finditer(words or ""):
                bad.append(f"{rel}:{n}: bare `{m.group(1)}` with HOME= set " + why.format(m.group(1)))
    return sorted(set(bad))


def scripts(root):
    """{relative path: text} of every script under SCAN."""
    out = {}
    for top in SCAN:
        for dp, dn, fn in os.walk(os.path.join(root, top)):
            dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
            for f in sorted(fn):
                if f.endswith(EXTS):
                    p = os.path.join(dp, f)
                    with open(p, encoding="utf-8", errors="replace") as fh:
                        out[os.path.relpath(p, root)] = fh.read()
    return out


def script_findings(root):
    """(the findings of rules A, B, D, E and I as `path:line: reason`, number of files with a bare
    call)."""
    bad, callers = [], 0
    for rel, text in scripts(root).items():
        if rel in CENTRAL or rel in EXEMPT:
            continue
        shell = rel.endswith(".sh")
        lines = code_lines(text, shell)
        code = "\n".join(c for _, c, _ in lines)
        setup = SETUP.search(code) is not None
        calls = bare_calls(rel, text)
        callers += bool(calls)
        for n, prog, version in calls:
            if prog == "elan" and not version:
                bad.append(f"{rel}:{n}: bare `elan` reads elan's own state (ask ideil_toolchain_dir)")
            elif prog != "elan" and not setup:
                bad.append(f"{rel}:{n}: bare `{prog}` without the toolchain set-up "
                           "(source scripts/env.sh, or a full path)")
        for n, ln, _ in lines:
            m = ELAN_PATH.search(ln)
            if m and "IDEIL_SUITE_TOOLCHAIN_DIR" not in ln[:m.end()]:
                bad.append(f"{rel}:{n}: elan's proxies ahead of the pinned toolchain on PATH")
        bad += scratch_findings(rel, text)
        writes = LAKEFILE_WRITE if shell else PY_LAKEFILE_WRITE
        if any(writes.search(ln) for _, ln, _ in lines) and "lean-toolchain" not in code:
            bad.append(f"{rel}: writes a lakefile but no lean-toolchain")
    return bad, callers


def fixture_findings(root):
    """(the findings of rule C, number of Lake projects, number on another toolchain than the checkout's)."""
    with open(os.path.join(root, "lean-toolchain"), encoding="utf-8") as fh:
        own = fh.read().strip()
    bad, n, other = [], 0, 0
    for top in FIXTURE_SCAN:
        for dp, dn, fn in os.walk(os.path.join(root, top)):
            dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
            if "lakefile.lean" not in fn and "lakefile.toml" not in fn:
                continue
            rel = os.path.relpath(dp, root)
            n += 1
            if rel in EXEMPT_FIXTURES:
                continue
            try:
                with open(os.path.join(dp, "lean-toolchain"), encoding="utf-8") as fh:
                    lines = [ln.strip() for ln in fh.read().strip().splitlines()]
            except OSError:
                bad.append(f"{rel}: a Lake project without a lean-toolchain")
                continue
            if len(lines) != 1 or not TOOLCHAIN_TEXT.match(lines[0]) or ".." in lines[0]:
                bad.append(f"{rel}/lean-toolchain: does not name one toolchain")
            elif lines[0] != own:
                other += 1
    return bad, n, other


def nested_findings(root):
    """(the findings of rule H, the number of nested packages checked)."""
    import json
    with open(os.path.join(root, "lean-toolchain"), encoding="utf-8") as fh:
        own = fh.read().strip()
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as fh:
            own_pkgs = json.load(fh).get("packages", [])
    except (OSError, ValueError):
        own_pkgs = []
    git = [p for p in own_pkgs if p.get("type") == "git"]
    revs = {p["name"]: p.get("rev") for p in git}
    by_url = {repository(p.get("url")): p.get("rev") for p in git if p.get("url")}

    def pinned(name, url):
        """The checkout's revision of the package `name`, or of another one in its repository."""
        return revs[name] if name in revs else by_url.get(repository(url))
    # the folders the checkout requires by path (`./sketch`, `./cadview`), by their first component
    required = {os.path.normpath(str(p.get("dir"))).split(os.sep)[0] for p in own_pkgs
                if p.get("type") == "path" and p.get("dir")}
    bad, n = [], 0
    for name in sorted(os.listdir(root)):
        dp = os.path.join(root, name)
        man = os.path.join(dp, "lake-manifest.json")
        if name in SKIP_DIRS or not os.path.isfile(man):
            continue
        try:
            with open(man, encoding="utf-8") as fh:
                pkgs = json.load(fh).get("packages", [])
        except (OSError, ValueError):
            bad.append(f"{name}/lake-manifest.json: not readable JSON")
            continue
        # the folders it requires by path, from the checkout's folder (`.` is the checkout itself)
        paths = {os.path.normpath(os.path.join(name, str(p.get("dir")))) for p in pkgs
                 if p.get("type") == "path"}
        if name not in required and not paths & (required | {"."}):
            continue
        n += 1
        try:
            with open(os.path.join(dp, "lean-toolchain"), encoding="utf-8") as fh:
                tc = fh.read().strip()
        except OSError:
            tc = None
        if tc is not None and tc != own:
            bad.append(f"{name}/lean-toolchain: names {tc!r}, the checkout pins {own!r}")
        for p in pkgs:
            own_rev = pinned(p.get("name"), p.get("url")) if p.get("type") == "git" else None
            if own_rev is not None and p.get("rev") != own_rev:
                bad.append(f"{name}/lake-manifest.json: {p['name']} at {str(p.get('rev'))[:12]}, "
                           f"the checkout's manifest pins {str(own_rev)[:12]}")
        for req, url, rev in toml_requires(os.path.join(dp, "lakefile.toml")):
            own_rev = pinned(req, url)
            if own_rev is not None and rev is not None and rev != own_rev:
                bad.append(f"{name}/lakefile.toml: requires {req} at {str(rev)[:12]}, "
                           f"the checkout's manifest pins {str(own_rev)[:12]}")
    return bad, n


def repository(url):
    """The URL `url` of a git repository without the end `.git` and a last slash (None for None)."""
    return url.rstrip("/").removesuffix(".git") if isinstance(url, str) else None


def toml_requires(path):
    """The `(name, git URL, rev)` of each `[[require]]` table of the Lake configuration `path` (the
    URL and `rev` are None where the table gives none); nothing when the file is absent. TOML is read as data."""
    import tomllib
    try:
        with open(path, "rb") as fh:
            data = tomllib.load(fh)
    except OSError:
        return []
    except tomllib.TOMLDecodeError as e:
        return [(f"<unreadable: {e}>", None, None)]
    return [(r.get("name"), r.get("git"), r.get("rev")) for r in data.get("require", []) if isinstance(r, dict)]


def default_findings(root):
    """The findings of rule G: `elan default` in any script (the exempt ones included), and the
    bootstrap's toolchain step under a scratch ELAN_HOME (macOS)."""
    bad = []
    for rel, text in scripts(root).items():
        if rel in CENTRAL:
            continue
        shell = rel.endswith(".sh")
        for n, code, words in code_lines(text, shell):
            rx = SH_DEFAULT if shell and words is not None else PY_DEFAULT
            if rx.search(code if words is None else words):
                bad.append(f"{rel}:{n}: runs `elan default` (the machine's default toolchain is "
                           "the user's; print the command instead)")
    boot = os.path.join(root, "scripts", "bootstrap.sh")
    if sys.platform != "darwin" or not os.path.exists(boot):
        return bad
    with open(os.path.join(root, "lean-toolchain"), encoding="utf-8") as fh:
        own = fh.read().strip()
    with tempfile.TemporaryDirectory(prefix="ideil-bootstrap-check.") as d:
        elan, log = os.path.join(d, "elan"), os.path.join(d, "elan.log")
        write(os.path.join(elan, "bin", "elan"), f'#!/bin/sh\necho "$*" >>"{log}"\n', 0o755)
        write(log, "")
        env = {"HOME": os.path.join(d, "home"), "ELAN_HOME": elan,
               "PATH": os.path.join(elan, "bin") + ":/usr/bin:/bin"}
        p = subprocess.run(["bash", boot, "--toolchain-only"], cwd=d, env=env,
                           capture_output=True, text=True, timeout=60)
        with open(log, encoding="utf-8") as fh:
            calls = [ln.strip() for ln in fh if ln.strip()]
        if p.returncode != 0:
            bad.append(f"scripts/bootstrap.sh --toolchain-only: exit {p.returncode} "
                       f"{p.stderr.strip()[-200:]!r}")
        if f"toolchain install {own}" not in calls:
            bad.append(f"scripts/bootstrap.sh: does not install {own} "
                       f"(elan was called with {calls})")
        if any(c.split()[:1] == ["default"] for c in calls):
            bad.append(f"scripts/bootstrap.sh: ran `elan default` (elan was called with {calls})")
        if f"elan default {own}" not in p.stdout:
            bad.append(f"scripts/bootstrap.sh: does not print `elan default {own}` for those who "
                       "want it as the default")
        # an elan whose install fails: the script says so, exits non-zero, and reports nothing as
        # installed
        write(os.path.join(elan, "bin", "elan"),
              '#!/bin/sh\ncase "$1 $2" in "toolchain install") echo "error: no network" >&2; exit 1;; '
              'esac\n', 0o755)
        p = subprocess.run(["bash", boot, "--toolchain-only"], cwd=d, env=env,
                           capture_output=True, text=True, timeout=60)
        if p.returncode == 0 or "Installed" in p.stdout:
            bad.append("scripts/bootstrap.sh --toolchain-only: reports the toolchain installed "
                       f"when elan's install failed (exit {p.returncode}, {p.stdout.strip()[:80]!r})")
    return bad


def write(path, text, mode=0o644):
    """Write `text` to `path` (parents made) with permission bits `mode`."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    os.chmod(path, mode)


def setup_findings(root):
    """The findings of rule F (the central set-up), from two probes under a fake ELAN_HOME."""
    if sys.platform != "darwin":
        return []
    bad = []
    hi = os.path.join(root, "scripts", "home-isolate.sh")
    if os.path.exists(hi):
        with open(hi, encoding="utf-8") as fh:
            if not re.search(r"^\s*(?:source|\.)\s.*env\.sh", fh.read(), re.M):
                bad.append("scripts/home-isolate.sh: does not source env.sh")
    with open(os.path.join(root, "lean-toolchain"), encoding="utf-8") as fh:
        own = fh.read().strip()
    own_dir = (own if ":" in own else "leanprover/lean4:" + own).replace("/", "--").replace(":", "---")
    with tempfile.TemporaryDirectory(prefix="ideil-toolchain-check.") as d:
        elan = os.path.join(d, "elan")
        default = os.path.join(elan, "toolchains", "leanprover--lean4---v0.0.0-default")
        write(os.path.join(default, "bin", "lean"), "#!/bin/sh\necho default\n", 0o755)
        write(os.path.join(elan, "toolchains", own_dir, "bin", "lean"), "#!/bin/sh\necho pinned\n", 0o755)
        write(os.path.join(elan, "bin", "lean"),  # elan's proxy, answering for its default
              f'#!/bin/sh\n[ "$1" = --print-prefix ] && {{ echo "{default}"; exit 0; }}\n'
              f'exec "{default}/bin/lean" "$@"\n', 0o755)
        write(os.path.join(elan, "settings.toml"),
              'default_toolchain = "leanprover/lean4:v0.0.0-default"\nversion = "12"\n')
        cwd = os.path.join(d, "elsewhere")
        os.makedirs(cwd)
        env = {"HOME": os.path.join(d, "home"), "PATH": "/usr/bin:/bin", "ELAN_HOME": elan}
        probe = ('source "$1" >/dev/null 2>&1; printf "%s|" "${IDEIL_SUITE_TOOLCHAIN:-}"; lean')
        sh = subprocess.run(["bash", "-c", probe, "probe", os.path.join(root, "scripts", "env.sh")],
                            cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
        if sh.stdout.strip() != f"{own}|pinned":
            bad.append(f"scripts/env.sh: under a default of another toolchain gives "
                       f"{sh.stdout.strip() or sh.stderr.strip()[-200:]!r}, want {own}|pinned")
        twin = os.path.join(root, "scripts", "home_isolate.py")
        if os.path.exists(twin):
            py = ("import os, subprocess, sys; sys.path.insert(0, sys.argv[1]); import home_isolate; "
                  "home_isolate.pin_toolchain(); "
                  "print(os.environ.get('IDEIL_SUITE_TOOLCHAIN', '') + '|' + "
                  "subprocess.run(['lean'], capture_output=True, text=True).stdout.strip())")
            p = subprocess.run([sys.executable, "-I", "-c", py, os.path.join(root, "scripts")],
                               cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
            if p.stdout.strip() != f"{own}|pinned":
                bad.append(f"scripts/home_isolate.py: pin_toolchain under a default of another toolchain "
                           f"gives {p.stdout.strip() or p.stderr.strip()[-200:]!r}, want {own}|pinned")
        bad += fail_closed_findings(root, d, own, own_dir)
        if os.path.exists(twin):
            with open(twin, encoding="utf-8") as fh:
                body = fh.read().split("def isolate", 1)[-1].split("\ndef ", 1)[0]
            if "pin_toolchain()" not in body:
                bad.append("scripts/home_isolate.py: isolate() does not call pin_toolchain()")
    return bad


def fail_closed_findings(root, d, own, own_dir):
    """Rule F's fail-closed half, in the scratch folder `d`: ELAN_HOME from IDEIL_REAL_HOME, and a
    missing toolchain with a recording elan proxy on PATH (nothing may reach the proxy)."""
    bad = []
    twin = os.path.join(root, "scripts", "home_isolate.py")
    real = os.path.join(d, "real")  # the real home: its .elan holds the toolchain
    write(os.path.join(real, ".elan", "toolchains", own_dir, "bin", "lean"), "#!/bin/sh\necho pinned\n",
          0o755)
    os.makedirs(os.path.join(d, "scratch-home"), exist_ok=True)
    cwd = os.path.join(d, "elsewhere")
    env = {"HOME": os.path.join(d, "scratch-home"), "IDEIL_REAL_HOME": real, "PATH": "/usr/bin:/bin"}
    probe = 'source "$1" >/dev/null 2>&1; printf "%s|" "${IDEIL_SUITE_TOOLCHAIN:-}"; lean'
    sh = subprocess.run(["bash", "-c", probe, "probe", os.path.join(root, "scripts", "env.sh")],
                        cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
    if sh.stdout.strip() != f"{own}|pinned":
        bad.append(f"scripts/env.sh: without ELAN_HOME does not use IDEIL_REAL_HOME's .elan: "
                   f"{sh.stdout.strip() or sh.stderr.strip()[-200:]!r}")
    # the missing toolchain: an empty ELAN_HOME, and elan's proxies (recording) on PATH
    empty = os.path.join(d, "empty-elan")
    proxy = os.path.join(d, "user", ".elan", "bin")
    log = os.path.join(d, "proxy.log")
    for name in ("elan", "lean", "lake"):
        write(os.path.join(proxy, name), f'#!/bin/sh\necho "{name} $*" >> "{log}"\necho proxy\n', 0o755)
    os.makedirs(os.path.join(empty, "toolchains"), exist_ok=True)
    env = {"HOME": os.path.join(d, "scratch-home"), "ELAN_HOME": empty,
           "PATH": f"{proxy}:/usr/bin:/bin"}
    probe = ('source "$1" >/dev/null 2>&1; echo "status=$?"; command -v lean || echo none; '
             'command -v lake || echo none; lean --version 2>/dev/null; lake build 2>/dev/null; true')
    sh = subprocess.run(["bash", "-c", probe, "probe", os.path.join(root, "scripts", "env.sh")],
                        cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
    lines = sh.stdout.split()
    if not lines or lines[0] != "status=1" or "proxy" in sh.stdout or os.path.exists(log):
        bad.append(f"scripts/env.sh: with the pinned toolchain missing it does not fail closed "
                   f"(status 1, no elan proxy reachable): {sh.stdout.strip()[-200:]!r}")
    if os.path.exists(twin):
        py = ("import os, shutil, subprocess, sys; sys.path.insert(0, sys.argv[1]); import home_isolate\n"
              "try:\n  home_isolate.pin_toolchain(); print('no error')\n"
              "except RuntimeError:\n  print('error')\n"
              "print(shutil.which('lean') or 'none', shutil.which('lake') or 'none')")
        p = subprocess.run([sys.executable, "-I", "-c", py, os.path.join(root, "scripts")],
                           cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
        if p.stdout.split()[:3] != ["error", "none", "none"] or os.path.exists(log):
            bad.append(f"scripts/home_isolate.py: with the pinned toolchain missing pin_toolchain does not "
                       f"fail closed (RuntimeError, no elan proxy reachable): "
                       f"{(p.stdout.strip() or p.stderr.strip())[-200:]!r}")
    bad += gate_findings(root, d)
    return bad


def gate_findings(root, d):
    """Rule F for the checkout's gates: `scripts/proofs-check.sh` run under an ELAN_HOME whose bin
    holds recording proxies and no toolchain must exit non-zero without calling them (they stand
    for elan: nothing may be downloaded), and `scripts/qa.sh` must stop when
    sourcing env.sh fails (read, not run: a run that went on would be a whole gate)."""
    bad = []
    gate = os.path.join(root, "scripts", "proofs-check.sh")
    if os.path.exists(gate):
        elan = os.path.join(d, "proxy-elan")
        log = os.path.join(d, "gate-proxy.log")
        for name in ("elan", "lean", "lake", "leanexport"):
            write(os.path.join(elan, "bin", name), f'#!/bin/sh\necho "{name} $*" >> "{log}"\n', 0o755)
        os.makedirs(os.path.join(elan, "toolchains"), exist_ok=True)
        env = {"HOME": os.path.join(d, "scratch-home"), "ELAN_HOME": elan,
               "PATH": os.path.join(elan, "bin") + ":/usr/bin:/bin"}
        p = subprocess.run(["bash", gate], cwd=root, env=env, capture_output=True, text=True,
                           timeout=60)
        if p.returncode == 0 or os.path.exists(log):
            called = open(log, encoding="utf-8").read().split("\n")[0] if os.path.exists(log) else ""
            bad.append(f"scripts/proofs-check.sh: with the pinned toolchain missing it exits "
                       f"{p.returncode} and calls elan's proxy ({called!r})")
    qa = os.path.join(root, "scripts", "qa.sh")
    if os.path.exists(qa):
        with open(qa, encoding="utf-8") as fh:
            text = fh.read()
        if not re.search(r"^\s*(?:source|\.)\s.*env\.sh\S*\s*\|\|.*\bexit\b", text, re.M):
            bad.append("scripts/qa.sh: goes on when sourcing env.sh fails (no `|| ... exit`)")
    return bad


def check(root):
    """(all findings, a summary of what was counted)."""
    s_bad, callers = script_findings(root)
    f_bad, n, other = fixture_findings(root)
    c_bad = setup_findings(root)
    g_bad = default_findings(root)
    h_bad, nested = nested_findings(root)
    summary = (f"{callers} scripts call lean, lake or elan, {n} Lake projects in the fixtures "
               f"({other} on their own toolchain, {len(EXEMPT_FIXTURES)} exempt), set-up pinned, "
               f"no `elan default`, {nested} nested packages pinned as the checkout")
    return s_bad + f_bad + c_bad + g_bad + h_bad, summary


OLD_ENV_SH = ('export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"\n'
              'p="$(lean --print-prefix 2>/dev/null)"; [ -n "$p" ] && export PATH="$p/bin:$PATH"\n')


def selftest():
    """A tree with one planted case per rule beside lines that must not count: the check must name
    exactly the planted ones."""
    with tempfile.TemporaryDirectory(prefix="ideil-toolchain-selftest.") as d:
        files = {
            "lean-toolchain": "leanprover/lean4:v4.36.0\n",
            "scripts/env.sh": OLD_ENV_SH,                       # F: asks elan's proxy
            "scripts/home-isolate.sh": "export HOME=/tmp/x\n",    # F: does not source env.sh
            "tests/a_ok.sh": ('source scripts/home-isolate.sh\n"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build x\n'
                              '(cd "$p" && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build)\n'
                              'case $k in a) layout=lean ;; esac\n'),
            "tests/a_env.sh": 'source scripts/env.sh\nlake build x\n(cd "$p" && lake build)\n',
            "tests/p_scratch.sh": 'source scripts/home-isolate.sh\n(cd "$p" && lake build)\n',       # I
            "tests/q_scratch.py": 'import harness_py\nsubprocess.run(["lake", "build"], cwd=r)\n',   # I
            "tests/r_inline.sh": 'source scripts/env.sh\n(cd "$s" && HOME="$h" lake build)\n',      # I
            "tests/s_stage.sh": ("source scripts/home-isolate.sh\nstage build 600 lake build --wfail\n"
                                 "step reach bash -c 'lake build && x'\n"),                     # I
            "tests/b_bare.sh": 'cd /tmp && lake build\n',                                   # A
            "tests/c_elan.sh": 'source scripts/env.sh\nif elan toolchain list | grep -q v4; then :; fi\n',  # B
            "tests/d_version.sh": 'source scripts/env.sh\nelan --version\n',
            "tests/e_text.sh": ('echo "== lake build (manual/)"\ncase x in\n  lean) ;;\nesac\n'
                                "grep -E '^(lake|lean)$' f\n# lake build\nx=1  # then lake build\n"),
            "tests/f_full.sh": '"$ELAN_HOME/bin/lake" build\n"$tc/bin/lean" --version\n',
            "tests/g_path.sh": 'source scripts/env.sh\nexport PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"\n',  # E
            "tests/h_path_ok.sh": 'source scripts/env.sh\nP="PATH=$w:$IDEIL_SUITE_TOOLCHAIN_DIR/bin:$ELAN_HOME/bin"\n',
            "tests/i_test.py": 'import subprocess\nsubprocess.run(["lean", "--print-prefix"])\n',  # A
            "tests/j_test.py": ('import harness_py, os\nsubprocess.run([os.path.join(os.environ['
                                '"IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake"), "build"], cwd=r)\n'),
            "tests/k_mk.sh": 'source scripts/env.sh\nprintf \'name = "x"\\n\' > "$d/lakefile.toml"\n',  # D
            "tests/l_mk.sh": ('source scripts/env.sh\nprintf \'name = "x"\\n\' > "$d/lakefile.toml"\n'
                              'cp lean-toolchain "$d/lean-toolchain"\n'),
            "tests/m_assign.sh": 'command -v "$lake" || lake=lake\n',                       # A
            # G
            "tests/n_default.py": 'import subprocess\nsubprocess.run(["elan", "default", "x"])\n',
            "tests/o_hint.sh": 'echo "to make it the default: elan default x"  # elan default\n',
            # G, in an exempt file: the planted bootstrap runs only the scratch `elan`
            "scripts/bootstrap.sh": 'set -e\n[ "$1" = --toolchain-only ]\n'
                                    'elan toolchain install leanprover/lean4:v4.36.0\n'
                                    'elan default leanprover/lean4:v4.36.0\n',
            "tests/fixtures/good/lakefile.toml": 'name = "g"\n',
            "tests/fixtures/good/lean-toolchain": "leanprover/lean4:v4.36.0\n",
            "tests/fixtures/other/lakefile.toml": 'name = "o"\n',
            "tests/fixtures/other/lean-toolchain": "leanprover/lean4:v4.36.0-rc2\n",
            "tests/fixtures/bad/lakefile.lean": "import Lake\n",                            # C
            "tests/fixtures/garbage/lakefile.toml": 'name = "x"\n',                         # C
            "tests/fixtures/garbage/lean-toolchain": "two\nlines\n",
            # F: the proofs gate on elan's proxy, and a qa.sh that goes on after env.sh failed
            "scripts/proofs-check.sh": 'lake="${LAKE:-${ELAN_HOME:-$HOME/.elan}/bin/lake}"\n'
                                       '"$lake" build\n',
            "scripts/qa.sh": 'source "$HERE/scripts/env.sh"\nlake build\n',
            # H: a nested package's pins drifted from the checkout's
            "lake-manifest.json": ('{"packages": [{"name": "leantex", "type": "git", "rev": "aaa",'
                                   ' "url": "https://example.com/leantex.git"},'
                                   ' {"name": "sketch", "type": "path", "dir": "./sketch"}]}\n'),
            # H: a package the checkout requires by path, its pin drifted
            "sketch/lakefile.toml": ('name = "sketch"\n[[require]]\nname = "leantex"\n'
                                     'git = "https://example.com/leantex.git"\nrev = "eee"\n'),
            "sketch/lean-toolchain": "leanprover/lean4:v4.36.0\n",
            "sketch/lake-manifest.json": '{"packages": [{"name": "leantex", "type": "git", "rev": "ddd"}]}\n',
            "proofs/lakefile.lean": "import Lake\n",
            "proofs/lean-toolchain": "leanprover/lean4:v4.34.1\n",
            "proofs/lake-manifest.json": ('{"packages": [{"name": "ideil", "type": "path", "dir": ".."},'
                                          ' {"name": "leantex", "type": "git", "rev": "aaa"}]}\n'),
            "manual/lakefile.lean": "import Lake\n",
            "manual/lean-toolchain": "leanprover/lean4:v4.36.0\n",
            "manual/lake-manifest.json": ('{"packages": [{"name": "ideil", "type": "path", "dir": ".."},'
                                          ' {"name": "leantex", "type": "git", "rev": "bbb"},'
                                          ' {"name": "verso", "type": "git", "rev": "ccc"}]}\n'),
            # H: a package that requires a required one by path: the pin of the checkout's package
            # and of a second package in that package's repository drifted, and its toolchain
            "sketch-proofs/lakefile.toml": ('name = "x"\n[[require]]\nname = "leantex_proofs"\n'
                                            'git = "https://example.com/leantex"\nrev = "fff"\n'),
            "sketch-proofs/lean-toolchain": "leanprover/lean4:v4.34.1\n",
            "sketch-proofs/lake-manifest.json": (
                '{"packages": [{"name": "sketch", "type": "path", "dir": "../sketch"},'
                ' {"name": "leantex_proofs", "type": "git", "rev": "fff",'
                ' "url": "https://example.com/leantex.git"},'
                ' {"name": "mathlib", "type": "git", "rev": "x", "url": "https://example.com/m"}]}\n'),
            "other/lake-manifest.json": '{"packages": [{"name": "leantex", "type": "git", "rev": "x"}]}\n',
        }
        for rel, text in files.items():
            write(os.path.join(d, rel), text)
        found, _ = check(d)
        got = sorted({f.split(":")[0] for f in found})
        want = sorted(["tests/b_bare.sh", "tests/c_elan.sh", "tests/g_path.sh", "tests/i_test.py",
                       "tests/k_mk.sh", "tests/m_assign.sh", "tests/n_default.py",
                       "tests/p_scratch.sh", "tests/q_scratch.py", "tests/r_inline.sh",
                       "tests/s_stage.sh",
                       "scripts/bootstrap.sh", "tests/fixtures/bad",
                       "tests/fixtures/garbage/lean-toolchain", "scripts/env.sh",
                       "scripts/home-isolate.sh", "scripts/proofs-check.sh", "scripts/qa.sh",
                       "proofs/lean-toolchain", "manual/lake-manifest.json",
                       "sketch/lake-manifest.json", "sketch/lakefile.toml",
                       "sketch-proofs/lake-manifest.json", "sketch-proofs/lakefile.toml",
                       "sketch-proofs/lean-toolchain"])
        if sys.platform != "darwin":
            want = [w for w in want if not w.startswith("scripts/") or w == "scripts/bootstrap.sh"]
        if got != want:
            print(f"toolchain-suites selftest: FAIL (named {got}, want {want})")
            for f in found:
                print(f"  {f}")
            return 1
    print("toolchain-suites selftest: PASS")
    return 0


def main(argv):
    """Parse the arguments, run the check or the selftest, print one summary line."""
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    args = list(argv)
    if args == ["--selftest"]:
        return selftest()
    if len(args) == 2 and args[0] == "--root":
        root = args[1]
    elif args:
        print(__doc__.strip().splitlines()[-2], file=sys.stderr)
        return 2
    found, summary = check(root)
    for f in found:
        print(f"could pick up elan's default: {f}")
    print(f"toolchain-suites: {'FAIL' if found else 'PASS'} ({summary})")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
