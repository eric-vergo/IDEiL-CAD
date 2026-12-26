#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""GUI flow gate: every scripted GUI flow aims at named targets and checks what it does.

The scripted flows (`IdeilGui.Script`: the step files `tests/gui/*.txt`, and the steps the runners
write themselves) once pressed window cells; when the layout moved, the presses hit nothing and the
flows, which asserted nothing, still passed. This check keeps them honest, from the text alone:

  * no step aims at a window position: `mouse <kind> <col> <row>` and `move <col> <row>` are refused
    (a named target `@<name>`, a text target `@text:` / `@chrome:`, or a named target with an offset
    `@<name> by <dx> <dy>` instead), in the flow files and in the step lines the runners print
    (shell and Python sources under scripts/, tests/gui/, tests/parity/);
  * a flow that acts (`key`, `type`, `mouse`, `move`, `menu`, `web`) has at least one `expect`;
  * an `expect` pattern has no run of spaces (the parser joins the words of a step with one space,
    so such a pattern never matches as written);
  * a flow named `*_mouse.txt` is mouse-only: no `key` or `type` step;
  * a flow that puts a page's code into the Scratchpad (`web <n> click .ideil-scratch-link a`) and
    then expects result rows checks first that Enter alone is refused (`expect message ~ came from
    a page`) and runs it with the Scratchpad's Run button (`mouse click @panel.button:Run`): code a
    page put there runs only on that press, and the books flows once drifted apart on it;
  * `scripts/docs-shots.sh` without names takes no mouse-only flow (`docs_*_mouse.txt` are
    `scripts/gui-smoke.sh`'s flows, not pictures of the manual): its `--list` is read.
  * no page the flows serve from `tests/fixtures/web/` has an inline script that would run in its
    body (`<script>` without `src`, of a script type): the server's content policy runs only the
    inline scripts of a page's head, so such a script never runs and its flow waits for nothing.
    `served-policy.html` keeps one there on purpose (the policy's own test).
  * no flow, served page under `tests/fixtures/` or runner source under `tests/gui/` pins a line
    number of IDEiL's own source (`Ideil/…/X.lean:<line>`, `IdeilGui/…`), and no flow expects a
    cursor line (`expect cursor = <line>:…`) in such a file: those lines move whenever the file
    changes, so the runner computes the line from the file it copies (`@LINE@` in the flow and the
    page, `tests/gui/app-flows.sh ownsrc`).

The allow-lists below name the few files that must keep a position or may go without an `expect`,
each with its reason.

Python, not Lean: a gate over plain text that must run without a build; it writes nothing.

    gui-flow-check.py [--root DIR]   check; exit 0 when every flow passes, 1 otherwise, 2 usage
    gui-flow-check.py --selftest     plant one flow per fault; exit 0 iff each is caught
"""
import os
import re
import subprocess
import sys
import tempfile

# A step that aims at a window position (cells): `mouse <kind> <col> <row>`, `move <col> <row>`.
RAW = re.compile(r"\b(?:mouse (?:press|release|click|drag|wheel|hwheel) \d+ \d+|move \d+ \d+)\b")
# A step that acts on the app.
ACTION = ("key", "type", "mouse", "move", "menu", "web")

# A step that puts a page's code into the Scratchpad; the step that shows Enter alone refused; the
# press that runs it; an expect of the Scratchpad's result rows (not `=` empty, not `!~`).
PAGE_FILL = re.compile(r"^web \d+ click \.ideil-scratch-link a$")
PAGE_REFUSED = re.compile(r"^expect (?:\d+ )?message ~ came from a page")
PAGE_RUN = re.compile(r"^mouse (?:click|press) @panel\.button:Run$")
ROWS = re.compile(r"^expect (?:\d+ )?scratchrows ~ \S")

# The served test pages, and the pages that keep a body script on purpose, with the reason.
WEB_FIXTURES = "tests/fixtures/web"
ALLOW_BODY_SCRIPT = {
    "tests/fixtures/web/served-policy.html":
        "the content policy's own test: a script element in the body must not run",
}
SCRIPT_TAG = re.compile(r"<script(?=[\s/>])([^>]*)>", re.I)
HEAD_END = re.compile(r"</head(?=[\s/>])|<body(?=[\s/>])", re.I)
ATTR = re.compile(r"([^\s=/>]+)(?:\s*=\s*(\"[^\"]*\"|'[^']*'|[^\s>]+))?")
SCRIPT_TYPES = ("javascript", "ecmascript", "jscript", "livescript")

# Files that may keep a window position, with the reason.
ALLOW_POSITIONS = {
    "tests/parity/ideil/feel.sh":
        "the feel runner's wheel scenarios: measured figures compared across runs; any point over the "
        "editor's text serves, and moving it would change the series",
    "tests/gui/goal_hover.txt":
        "a manual repro (goal spans hovered inside the infoview at fixed cells); run by no "
        "runner",
    "tests/gui/cad_layout.txt":
        "the pointer is put aside on the empty title band before each picture, so that no entry of "
        "the ribbon is drawn as hovered; no target stands there",
    "tests/gui/cad_tree.txt":
        "the pointer is put aside on the empty title band, as in cad_layout.txt",
}

# Flows that act without an `expect`, with the reason (their runner checks the result otherwise).
ALLOW_NO_EXPECT = {
    "tests/gui/goal_hover.txt": "a manual repro run by no runner (see ALLOW_POSITIONS)",
}

# A line number of a file of IDEiL's own source (`Ideil/Core/Buffer.lean:23`), and a flow's step that
# says which file is open (`expect file ~ <path>`) or expects a cursor line (`expect cursor = 23:1`).
SOURCE_LINE = re.compile(r"(?<![\w.-])(?:Ideil|IdeilGui)/[\w./-]*\.lean:\d+")
FILE_STEP = re.compile(r"^expect (?:\d+ )?file ~ (\S+)")
CURSOR_STEP = re.compile(r"^expect (?:\d+ )?cursor = \d+")
OWN_SOURCE = re.compile(r"(?:^|/)(?:Ideil|IdeilGui)/")
# The served pages and the runner sources scanned for pinned source lines.
FIXTURES = "tests/fixtures"
SOURCE_LINE_RUNNERS = ("tests/gui",)

# The sources whose printed step lines are scanned for positions.
EMBED_DIRS = ("scripts", "tests/gui", "tests/parity")
EMBED_EXT = (".sh", ".py", ".mjs")


def flow_errors(rel, text):
    """The faults of one flow file (`rel` its path under the root)."""
    errs = []
    acts = False
    expects = 0
    mouse_only = os.path.basename(rel).endswith("_mouse.txt")
    # after a page's fill: whether the refusal of Enter was checked and the Run button pressed
    page = None
    own_file = False  # whether the last `expect file ~` step named a file of IDEiL's own source
    for n, line in enumerate(text.splitlines(), 1):
        t = line.strip()
        if not t or t.startswith("#"):
            continue
        w = t.split(" ", 1)[0]
        m = FILE_STEP.match(t)
        if m:
            own_file = bool(OWN_SOURCE.search(m.group(1)))
        for m in SOURCE_LINE.finditer(t):
            errs.append("%s:%d: a pinned line of IDEiL's own source goes stale when the file changes "
                        "(compute it in the runner, @LINE@): %s" % (rel, n, m.group(0)))
        if own_file and CURSOR_STEP.match(t):
            errs.append("%s:%d: a pinned cursor line in a file of IDEiL's own source goes stale when "
                        "the file changes (compute it in the runner, @LINE@): %s" % (rel, n, t))
        if PAGE_FILL.match(t):
            page = {"refused": False, "run": False}
        elif page is not None and PAGE_REFUSED.match(t):
            page["refused"] = True
        elif page is not None and PAGE_RUN.match(t):
            page["run"] = page["refused"]
        elif page is not None and ROWS.match(t):
            if not page["run"]:
                errs.append("%s:%d: code a page put into the Scratchpad expects result rows without "
                            "first checking that Enter is refused (expect message ~ came from a page) "
                            "and pressing @panel.button:Run: %s" % (rel, n, t))
            page = None
        if w in ACTION:
            acts = True
        if w == "expect":
            expects += 1
            if "  " in t:
                errs.append("%s:%d: an expect pattern with a run of spaces never matches as written: %s"
                            % (rel, n, t))
        if RAW.match(t) and rel not in ALLOW_POSITIONS:
            errs.append("%s:%d: a step aims at a window position (use a named target): %s" % (rel, n, t))
        if mouse_only and w in ("key", "type"):
            errs.append("%s:%d: a mouse-only flow (*_mouse.txt) has a %s step: %s" % (rel, n, w, t))
    if acts and expects == 0 and rel not in ALLOW_NO_EXPECT:
        errs.append("%s: the flow acts but checks nothing (no expect step)" % rel)
    return errs


def embed_errors(rel, text):
    """The printed step lines of a runner source that aim at a window position."""
    if rel in ALLOW_POSITIONS:
        return []
    errs = []
    for n, line in enumerate(text.splitlines(), 1):
        s = line.strip()
        if s.startswith("#") or s.startswith("//"):
            continue
        for m in RAW.finditer(line):
            # a step printed by the runner: inside quotes on its line
            before = line[:m.start()]
            if before.count('"') % 2 == 1 or before.count("'") % 2 == 1:
                errs.append("%s:%d: a printed step aims at a window position: %s" % (rel, n, m.group(0)))
    return errs


def runs_inline(attrs):
    """Whether a script start tag's attribute text names an inline script that runs: no `src`, and
    no type or a script type (the server's `Serve.runsInline`)."""
    found = {m.group(1).lower(): (m.group(2) or "").strip("\"'") for m in ATTR.finditer(attrs)}
    if "src" in found:
        return False
    ty = found.get("type")
    if ty is None:
        return True
    ty = ty.strip().lower()
    return ty in ("", "module", "importmap") or any(k in ty for k in SCRIPT_TYPES)


def body_script_errors(rel, text):
    """The inline scripts of the served page `rel` that would run but sit after its head's end (the
    first `</head` or `<body` tag), where the content policy lets no inline script run."""
    if rel in ALLOW_BODY_SCRIPT:
        return []
    end = HEAD_END.search(text)
    if end is None:
        return []
    errs = []
    for m in SCRIPT_TAG.finditer(text, end.start()):
        if runs_inline(m.group(1)):
            n = text.count("\n", 0, m.start()) + 1
            errs.append("%s:%d: an inline script in the page's body never runs under the content "
                        "policy (only the head's inline scripts do): move it into the head" % (rel, n))
    return errs


def source_line_errors(rel, text, comments=False):
    """The pinned lines of IDEiL's own source in the page or runner source `rel` (comment lines of a
    runner source skipped when `comments`)."""
    errs = []
    for n, line in enumerate(text.splitlines(), 1):
        if comments and line.strip().startswith("#"):
            continue
        for m in SOURCE_LINE.finditer(line):
            errs.append("%s:%d: a pinned line of IDEiL's own source goes stale when the file changes "
                        "(compute it in the runner, @LINE@): %s" % (rel, n, m.group(0)))
    return errs


def pinned_source_errors(root):
    """The pinned source lines of the served pages under `tests/fixtures/` and of the runner sources
    under `tests/gui/` (`source_line_errors`)."""
    errs = []
    for d, exts, comments in ((FIXTURES, (".html", ".htm"), False),) + tuple(
            (r, EMBED_EXT, True) for r in SOURCE_LINE_RUNNERS):
        for dirpath, dirnames, files in os.walk(os.path.join(root, d)):
            dirnames[:] = sorted(x for x in dirnames if x not in ("node_modules", ".lake"))
            for f in sorted(files):
                if f.endswith(exts):
                    p = os.path.join(dirpath, f)
                    with open(p, encoding="utf-8", errors="replace") as h:
                        errs += source_line_errors(os.path.relpath(p, root), h.read(), comments)
    return errs


def web_fixture_errors(root):
    """The faults of every served page under `tests/fixtures/web/` (`body_script_errors`)."""
    top = os.path.join(root, WEB_FIXTURES)
    errs = []
    if os.path.isdir(top):
        for f in sorted(os.listdir(top)):
            if f.endswith((".html", ".htm")):
                with open(os.path.join(top, f), encoding="utf-8", errors="replace") as h:
                    errs += body_script_errors(WEB_FIXTURES + "/" + f, h.read())
    return errs


def docs_shots_errors(root):
    """The mouse-only flows `scripts/docs-shots.sh` under `root` would take without names (none when
    the script is absent)."""
    sh = os.path.join(root, "scripts", "docs-shots.sh")
    if not os.path.exists(sh):
        return []
    r = subprocess.run(["bash", sh, "--list"], capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        return ["scripts/docs-shots.sh --list: exit %d %s" % (r.returncode, r.stderr.strip())]
    return ["scripts/docs-shots.sh: a run without names takes tests/gui/docs_%s.txt, a mouse-only "
            "flow of scripts/gui-smoke.sh, not a picture of the manual" % n
            for n in r.stdout.split() if n.endswith("_mouse")]


def check(root):
    """Every fault under `root`, and the number of flows and runner sources read."""
    errs = []
    gui = os.path.join(root, "tests", "gui")
    flows = sorted(f for f in os.listdir(gui) if f.endswith(".txt")) if os.path.isdir(gui) else []
    for f in flows:
        rel = "tests/gui/" + f
        with open(os.path.join(gui, f), encoding="utf-8", errors="replace") as h:
            errs += flow_errors(rel, h.read())
    srcs = 0
    for d in EMBED_DIRS:
        top = os.path.join(root, d)
        for dirpath, dirnames, files in os.walk(top):
            dirnames[:] = sorted(x for x in dirnames if x not in ("node_modules", ".lake"))
            for f in sorted(files):
                if not f.endswith(EMBED_EXT):
                    continue
                p = os.path.join(dirpath, f)
                rel = os.path.relpath(p, root)
                if rel == "scripts/gui-flow-check.py":
                    continue
                srcs += 1
                with open(p, encoding="utf-8", errors="replace") as h:
                    errs += embed_errors(rel, h.read())
    errs += web_fixture_errors(root)
    errs += pinned_source_errors(root)
    stale = [k for k in list(ALLOW_POSITIONS) + list(ALLOW_NO_EXPECT) + list(ALLOW_BODY_SCRIPT)
             if not os.path.exists(os.path.join(root, k))]
    errs += ["%s: on an allow-list but missing (remove its row)" % k for k in stale]
    errs += docs_shots_errors(root)
    return errs, len(flows), srcs


def selftest():
    """Plant one flow per fault (and a clean one) in a scratch tree; each fault must be caught."""
    plants = {
        "raw.txt": ("wait 100\nmouse press 5 2\nexpect tab = a\n", "window position"),
        "move.txt": ("move 40 6\nexpect tab = a\n", "window position"),
        "silent.txt": ("menu View Problems\nshot x.png\n", "checks nothing"),
        "spaces.txt": ("menu View Problems\nexpect screen ~ a  b\n", "run of spaces"),
        "keys_mouse.txt": ("key C-q\nexpect overlay ~ dialog\n", "mouse-only"),
        "clean_mouse.txt": ("mouse press @tab:a.lean\nmouse drag @sash:sidebar by 56 0\n"
                            "expect tab = a.lean\nquit\n", None),
        "idle.txt": ("resize 140 40\nwait 800\nquit\n", None),
        "pinned.txt": ("web 1 click #lean\nexpect file ~ Ideil/Core/Buffer.lean\n"
                       "expect cursor = 23:1\n", "pinned cursor line"),
        "pinnedlink.txt": ("web 1 eval location.href = 'ideil:source/IdeilGui/Loop.lean:40:1'\n"
                           "expect line ~ x\n", "pinned line"),
        "computed.txt": ("web 1 click #lean\nexpect file ~ Ideil/Core/Buffer.lean\n"
                         "expect cursor = @LINE@:1\nexpect file ~ T/A.lean\nexpect cursor = 3:1\n"
                         "expect file ~ Ideil/Core/Buffer.lean\nexpect line ~ structure Pos\n", None),
        "page_enter.txt": ("web 1 click .ideil-scratch-link a\nkey Enter\n"
                           "expect 5000 scratchrows ~ cmd:\n", "came from a page"),
        "page_run.txt": ("web 1 click .ideil-scratch-link a\nexpect scratchrows =\nkey Enter\n"
                         "expect message ~ came from a page\nmouse click @panel.button:Run\n"
                         "expect 5000 scratchrows ~ cmd:\n", None),
    }
    bad = []
    with tempfile.TemporaryDirectory(prefix="gui-flow-check.") as t:
        os.makedirs(os.path.join(t, "tests", "gui"))
        os.makedirs(os.path.join(t, "scripts"))
        for f, (text, _) in plants.items():
            with open(os.path.join(t, "tests", "gui", f), "w") as h:
                h.write(text)
        with open(os.path.join(t, "scripts", "runner.sh"), "w") as h:
            h.write('echo "mouse press 70 3"\n# mouse press 1 1 in a comment\necho "mouse press @pick.row:0"\n')
        errs, _, _ = check(t)
        for f, (_, want) in plants.items():
            got = [e for e in errs if e.startswith("tests/gui/" + f)]
            if want is None and got:
                bad.append("clean %s flagged: %s" % (f, got))
            if want is not None and not any(want in e for e in got):
                bad.append("%s: no '%s' fault caught (%s)" % (f, want, got))
        os.makedirs(os.path.join(t, FIXTURES, "web"))
        with open(os.path.join(t, FIXTURES, "web", "src.html"), "w") as h:
            h.write('<a href="ideil:source/Ideil/Core/Buffer.lean:23:1">x</a>\n'
                    '<a href="ideil:source/Ideil/Core/Buffer.lean:@LINE@:1">y</a>\n'
                    '<a href="lean:source/Viewer/Alpha.lean:7:0">z</a>\n')
        with open(os.path.join(t, "tests", "gui", "run.sh"), "w") as h:
            h.write('# Ideil/Core/Buffer.lean:23 in a comment\necho "ideil:source/IdeilGui/Loop.lean:9:1"\n')
        errs, _, _ = check(t)
        page = [e for e in errs if e.startswith(FIXTURES + "/web/src.html")]
        if len(page) != 1 or ":1:" not in page[0]:
            bad.append("a served page's pinned source line: %s" % page)
        run = [e for e in errs if e.startswith("tests/gui/run.sh")]
        if len(run) != 1 or ":2:" not in run[0]:
            bad.append("a runner source's pinned source line: %s" % run)
        runner = [e for e in errs if e.startswith("scripts/runner.sh")]
        if len(runner) != 1 or "70 3" not in runner[0]:
            bad.append("the printed step of a runner: %s" % runner)
        # the flow runner refuses a flow's name where its output folder belongs (the flow would
        # not run, and the run would still pass)
        here = os.path.dirname(os.path.abspath(__file__))
        runner = os.path.join(os.path.dirname(here), "tests", "gui", "app-flows.sh")
        for first in ("replay", "codesite", "results"):
            r = subprocess.run(["bash", runner, first, "no-such-flow"], capture_output=True, text=True)
            if r.returncode != 2 or "output folder" not in r.stderr:
                bad.append("app-flows.sh %s as the output folder: exit %d, %r"
                           % (first, r.returncode, r.stderr[-200:]))
        # docs-shots: a stand-in that lists a mouse-only flow, and the real script on the plants
        with open(os.path.join(t, "scripts", "docs-shots.sh"), "w") as h:
            h.write('[ "$1" = --list ] && printf "welcome\\nbutton_mouse\\n"\n')
        if not any("docs_button_mouse.txt" in e for e in docs_shots_errors(t)):
            bad.append("docs-shots: a listed mouse-only flow not caught")
        with open(os.path.join(here, "docs-shots.sh")) as src:
            real = src.read()
        with open(os.path.join(t, "scripts", "docs-shots.sh"), "w") as h:
            h.write(real)
        for f in ("docs_x_mouse.txt", "docs_y.txt"):
            with open(os.path.join(t, "tests", "gui", f), "w") as h:
                h.write("shot y.png\n")
        got = docs_shots_errors(t)
        if got:
            bad.append("docs-shots: the real script takes a mouse-only flow: %s" % got)
    # served pages: a body script that runs, one in the head, data and a page with a source
    pages = {
        "body.html": ("<html><head><title>x</title></head>\n<body>\n<script>t()</script></body>", True),
        "nohead.html": ("<html><body><script type='module'>t()</script></body>", True),
        "head.html": ("<html><head><script>t()</script></head><body><p>x</p></body>", False),
        "data.html": ("<html><head></head><body><script type=\"application/json\">{}</script>"
                      "<script src=\"a.js\"></script></body>", False),
    }
    for f, (text, want) in pages.items():
        got = body_script_errors(WEB_FIXTURES + "/" + f, text)
        if bool(got) != want:
            bad.append("served page %s: %s" % (f, got or "no body script caught"))
    for b in bad:
        print("gui-flow-check selftest:", b)
    print("gui-flow-check selftest: %s" % ("FAIL" if bad else "PASS"))
    return 1 if bad else 0


def main(argv):
    """Command line: check the tree at --root (default: the checkout), or --selftest."""
    if argv[1:] == ["--selftest"]:
        return selftest()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if len(argv) == 3 and argv[1] == "--root":
        root = argv[2]
    elif len(argv) != 1:
        print(__doc__.split("\n\n")[-1])
        return 2
    errs, nflows, nsrc = check(root)
    for e in errs:
        print("gui-flow-check: FAIL " + e)
    print("gui-flow-check: %s (%d flows, %d runner sources, %d faults)"
          % ("FAIL" if errs else "PASS", nflows, nsrc, len(errs)))
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
