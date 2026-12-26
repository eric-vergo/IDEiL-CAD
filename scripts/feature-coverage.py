#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Checker that keeps docs/FEATURES.md (the feature by test-layer matrix) complete and honest.

Run by scripts/feature-coverage.sh (which builds `ideil-features` first and pipes its dump in) and
by scripts/docs-coverage.sh, which imports it for `load_matrix`; never shipped in the app. Python
because it is text processing over Markdown tables, Lean test sources and shell scripts with the
standard library, and the gate must run without building anything.

Input: the registry dump of `lake exe ideil-features` (LeanTests/FeatureDump.lean: commands, menu
entries, key bindings, UI config keys) on stdin or `--dump FILE`, plus the `IDEIL_*` environment
variables grepped from the sources. Checks:

  1. every registered command / menu entry / key binding / config key / env var has a row in its
     section of docs/FEATURES.md, and every row of those sections names a registered feature
     (a removed command must lose its row);
  2. every test a row names exists:
       unit / stub   `File: name prefix`  a string literal starting with the prefix in
                     LeanTests/File.lean (unit: the files ideil-test / ideil-engine-test run;
                     stub: the ones ideil-gui-test runs), or `engine: text` (unit only) found in
                     tests/engine/run.sh;
       pty           `NAME` = tests/scenarios/NAME.txt, or `test_x.py::[Class.]test_name`;
       gui script    `NAME` = tests/gui/NAME.txt or .sh, or scripts/NAME.sh, run by a runner (below);
       real QA       free text (only backticked `scripts/*.sh` / `docs/*` paths are checked);
  3. a cell is a `; `-separated list of backticked refs, or `none`, `n.a.` / `n.a. (why)`,
     `pending (who)`; anything else is a format error.

The GUI check follows recognized script invocations and registered flow arguments from the
runner roots and the pty suite. It never executes the source or infers an edge from a bare
mention. See docs/design/gates.md for the supported forms and limits. The row can also cite
a manual check in its real-QA cell: `manual: docs/hand-tests/<file>.md`, a hand test that exists and
names the script.

Prints the counts (rows, covered, none, pending, per layer) and exits 1 on any error. `--suggest`
instead prints matrix rows for every registered feature with heuristically found tests (the
bootstrap of the matrix; review before pasting). `--missing` prints skeleton rows for the registered
features that have no row yet.

A unit test cited in the Unit column must also be about the row's feature: its name has to contain
(case-insensitively, plural `s` ignored) a word of the row's identifying cells (stop words and
words under three letters dropped, the command id split at its capitals), or, for a command row,
one of the key labels the Key bindings section binds to the command (whole token, so `Ctrl-R` is not
found in `Ctrl-Right`), or, on a key row, the word `keymap`. A citation that fails this is an error
unless UNIT_NAME_EXCEPTIONS lists it with a reason (a test that exercises the feature without
naming it). `--selftest` runs that rule on two in-memory rows and exits 1 on a wrong answer; it
needs no dump.
"""
import os
import re
import sys
from collections import OrderedDict, defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FEATURES = os.path.join(ROOT, "docs", "FEATURES.md")
LAYERS = ["unit", "stub", "pty", "gui script", "real QA"]
UNIT_FILES = {"Unit", "Engine", "Kernel", "Rt", "Interp", "SpawnClass", "LakeReuse", "LakeServerSetup",
              "CachedImports",  # run by Engine
              "SharedRuntime", "NotBuiltImports", "ProjectToolchain", "WorkerStop", "ToolchainSources",
              "TypedBelow", "LeftRunning", "PrivateLake",  # run by Engine, and PrivateLake by LakeServerSetup
              "KeptEngines", "ExternalProbe", "GoalsSlowTail", "WorkerPreamble", "FreshImports"}
# SpawnClass, LakeReuse, LakeServerSetup, SharedRuntime, ProjectToolchain, WorkerStop, ToolchainSources,
# KeptEngines, ExternalProbe, GoalsSlowTail, WorkerPreamble, FreshImports: run by Engine; NotBuiltImports by
# LakeServerSetup
SECTIONS = OrderedDict([
    ("Commands", "command"), ("Menu items", "menu"), ("Key bindings", "key"),
    ("Mouse targets", "mouse"), ("Settings and environment", "setting"), ("Behaviours", "behaviour"),
])


def join_string_gaps(text):
    """`text` with every string gap (a `\\` at the end of a line and the next line's indentation)
    joined, so a check name broken over lines for the 100-column limit reads as one string."""
    return re.sub(r"(?<!\\)((?:\\\\)*)\\\n[ \t]*", r"\1", text)


def read(p):
    """The text of the UTF-8 file `p`."""
    with open(p, encoding="utf-8") as f:
        return f.read()


# ---------------------------------------------------------------- registry

def load_registry(dump_text):
    """Parse the registry dump `dump_text` (tab-separated lines) into commands, menu entries, key
    bindings and config keys, and add the IDEIL_* environment variable names found in the sources.
    """
    reg = {"command": OrderedDict(), "menu": OrderedDict(), "key": OrderedDict(), "config": [], "env": []}
    for line in dump_text.splitlines():
        f = line.split("\t")
        if f[0] == "command":
            reg["command"][f[1]] = {"title": f[2], "flags": f[3]}
        elif f[0] == "menu":
            reg["menu"][f"{f[1]} > {f[2]}"] = {"target": f[3], "shell": f[4]}
        elif f[0] == "key":
            reg["key"][(f[1], f[2])] = {"scope": f[3], "shell": f[4]}
        elif f[0] == "config":
            reg["config"].append(f[1])
    env = set()
    for d in ["Ideil", "IdeilGui", "c"]:
        for dp, _, fs in os.walk(os.path.join(ROOT, d)):
            for fn in fs:
                if fn.endswith((".lean", ".c", ".m", ".h")):
                    env.update(re.findall(r'"(IDEIL_[A-Z0-9_]+)"', read(os.path.join(dp, fn))))
    for fn in ["Main.lean", "EngineMain.lean", "CadEntry.lean", "CadEntry/Driver.lean"]:
        p = os.path.join(ROOT, fn)
        if os.path.exists(p):
            env.update(re.findall(r'"(IDEIL_[A-Z0-9_]+)"', read(p)))
    reg["env"] = sorted(env)
    return reg


# ---------------------------------------------------------------- matrix

def strip_code(s):
    """`s` without its surrounding Markdown code-span backticks (kept as is when it has none)."""
    s = s.strip()
    m = re.fullmatch(r"(`+)\s?(.*?)\s?\1", s)
    return m.group(2) if m else s


def split_row(line):
    """The cells of a Markdown table row, split on `|` outside code spans and stripped."""
    # cells split on `|` outside code spans
    cells, cur, tick = [], "", 0
    i = 0
    body = line.strip()
    if body.startswith("|"):
        body = body[1:]
    if body.endswith("|"):
        body = body[:-1]
    while i < len(body):
        ch = body[i]
        if ch == "`":
            j = i
            while j < len(body) and body[j] == "`":
                j += 1
            n = j - i
            if tick == 0:
                tick = n
            elif tick == n:
                tick = 0
            cur += body[i:j]
            i = j
            continue
        if ch == "|" and tick == 0:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += ch
        i += 1
    cells.append(cur.strip())
    return cells


def load_matrix(path):
    """Parse the feature sections of the Markdown file `path` into {section kind: [(line number,
    identifying cells, the five layer cells)]}, skipping headers and separator rows.
    """
    rows = defaultdict(list)  # section kind -> [(lineno, id cells, layer cells)]
    kind = None
    for n, line in enumerate(read(path).splitlines(), 1):
        if line.startswith("## "):
            title = line[3:].strip()
            kind = next((k for s, k in SECTIONS.items() if title.startswith(s)), None)
            continue
        if kind is None or not line.startswith("|"):
            continue
        cells = split_row(line)
        if len(cells) < 6 or set(cells[0]) <= set("-: ") or cells[-5:] == LAYERS:
            continue
        rows[kind].append((n, cells[:-5], cells[-5:]))
    return rows


STOP_WORDS = {"the", "and", "for", "with", "lean", "env"}  # grammar words and the menu prefix `Lean:`

# (first 40 characters of the row's first cell, cited unit name) -> why the name does not say it
UNIT_NAME_EXCEPTIONS = {
    ("toggleSidebar", "hidden at 80 columns"): "the check presses Ctrl-B at 80 columns: the sidebar refuses",
    ("Ctrl-B", "hidden at 80 columns"): "the same check",
    ("toggleInfoview", "auto-show does not come back"): "F9 hides the infoview, which stays hidden",
    ("F9", "auto-show does not come back"): "the same check",
    ("hover", "an unanswered request keeps the slot"): "the slot is the hover request's",
    ("completion", "answer opens the popup"): "the popup is the completion popup",
    ("gitRefresh", "status on a temp repo"): "Git: Refresh reads this status",
    ("Ctrl-`", "Ctrl-"): "a prefix of a check whose name goes on with the backtick",
    ("IDEIL_FAULT", "a worker without hello is reported (label)"): "the fault the check injects",
    ("IDEIL_FAULT_HANG_MS", "a worker without hello is reported (label)"): "the fault the check injects",
    ("Scheduling classes: builds the user star", "SpawnClass: a child spawned"):
        "spawns children in each scheduling class",
    ("Control files read before trust (a FIFO,", "find?:"): "the toolchain lookup that reads those files",
    ("A stopped file is never shown as checked", "worker stop: imports that do not build"):
        "the stopped worker of that name",
    ("The cursor line's outline on the text's ", "dirFg?"): "the folder colour of its changes",
}


def name_words(text):
    """The lower-case words of `text` worth matching: the identifier split at its capitals, plural
    `s` dropped, stop words and words under three letters left out."""
    text = re.sub(r"([a-z])([A-Z])", r"\1 \2", text)
    ws = (re.sub(r"s$", "", w.lower()) for w in re.findall(r"[A-Za-z0-9]+", text))
    return {w for w in ws if len(w) >= 3 and w not in STOP_WORDS}


def unit_name_error(kind, ids, name, keys_of):
    """None if the unit test name `name` names the feature of the row (`kind`, identifying cells
    `ids`; `keys_of` maps a command id to the key labels bound to it), else the reason it does not.
    """
    low = name.lower().strip()
    cells = [strip_code(i) for i in ids]
    if (cells[0][:40], name.strip()) in UNIT_NAME_EXCEPTIONS:
        return None
    words = set()
    for c in (cells[1:] if kind == "key" else cells):
        words |= name_words(c)
    keys = [k.lower() for c in cells for k in keys_of.get(c, [])]
    if kind == "key":
        keys += [cells[0].lower(), "keymap"]
    if any(w in low for w in words) or \
            any(re.search(r"(?<![a-z0-9])" + re.escape(k) + r"(?![a-z0-9])", low) for k in keys):
        return None
    return f"unit test {name!r} names none of the row's words ({', '.join(sorted(words)) or 'none'}) " \
           f"or keys ({', '.join(keys) or 'none'})"


# The runners a gui script must be reachable from (paths under ROOT), and the folders whose scripts the closure may add.
RUNNER_ROOTS = ["scripts/qa.sh", "scripts/accept.sh", "scripts/gate.sh", "scripts/gui-smoke.sh", "scripts/gui-regress.sh",
                "tests/gui/app-flows.sh"]
# Only script positions in recognized invocations can contribute edges.
NOT_A_RUN = {"--selftest", "selftest", "-selftest", "--self-test", "--classify", "--help", "-h", "--can-run"}


def launch(argv):
    """Yield normalized local script arguments of one literal process invocation."""
    if not argv or NOT_A_RUN.intersection(argv):
        return
    if argv[0] in ("bash", "sh", "python3", "python"):
        suffix = ".py" if argv[0].startswith("python") else ".sh"
        argv = argv[1:]
        if suffix == ".py" and argv[:1] == ["-I"]:
            argv = argv[1:]
        if argv[:1] == ["--"]:
            argv = argv[1:]
        if not argv or not argv[0].endswith(suffix):
            return
    script = os.path.normpath(argv[0])
    if script == "gui-drive":
        script = "scripts/gui-drive.sh"
    if not script.startswith(("tests/", "scripts/")) or not script.endswith((".sh", ".py")):
        return
    yield script
    if (script in ("scripts/gui-drive.sh", "scripts/reference-shots.sh")
            and len(argv) > 1 and argv[1].endswith(".txt")):
        yield os.path.normpath(argv[1])


def python_calls(text):
    """Follow literal subprocess argv in module statements and called local functions."""
    import ast
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return

    def walk(body, names, functions, active):
        """Resolve simple assignments in order, with a private environment per call."""
        def value(node):
            """Return a literal string, an argv list, or None for an unknown expression."""
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                return node.value
            if isinstance(node, ast.Name):
                return names.get(node.id)
            if isinstance(node, (ast.List, ast.Tuple)):
                return [value(x) for x in node.elts]
            return None

        for stmt in body:
            if isinstance(stmt, (ast.Return, ast.Raise)):
                break
            if isinstance(stmt, ast.Import):
                for alias in stmt.names:
                    names[alias.asname or alias.name] = ast.Import if alias.name == "subprocess" else None
            if isinstance(stmt, ast.FunctionDef):
                names.pop(stmt.name, None)
                functions[stmt.name] = stmt
            if not isinstance(stmt, (ast.Expr, ast.Assign)):
                continue
            call = stmt.value
            if isinstance(call, ast.Call):
                args = [value(x) for x in call.args]
                if isinstance(call.func, ast.Name) and call.func.id in functions:
                    fn = functions[call.func.id]
                    if fn not in active and len(args) == len(fn.args.args):
                        env = dict(names)
                        env.update((p.arg, v) for p, v in zip(fn.args.args, args))
                        yield from walk(fn.body, env, dict(functions), active | {fn})
                elif (isinstance(call.func, ast.Attribute) and isinstance(call.func.value, ast.Name)
                      and names.get(call.func.value.id) is ast.Import and call.func.attr in
                      ("run", "call", "Popen", "check_call", "check_output") and len(args) == 1
                      and not any(k.arg in (None, "shell", "executable") for k in call.keywords)
                      and isinstance(args[0], list) and all(isinstance(x, str) for x in args[0])):
                    yield from launch(args[0])
            if isinstance(stmt, ast.Assign):
                for target in stmt.targets:
                    if isinstance(target, ast.Name):
                        # Named lists can change through aliases. Accept only inline argv lists.
                        names[target.id] = None if isinstance(stmt.value, ast.List) else value(stmt.value)
                        functions.pop(target.id, None)
    yield from walk(tree.body, {}, {}, set())


def shell_lines(text):
    """Join continuations and omit comments, here documents and literal false branches."""
    import shlex
    end = None
    continued = ""
    skip = False
    for line in text.replace("\\\n", "").splitlines():
        if end:
            if line.strip() == end:
                end = None
            continue
        if continued:
            line = continued + "\n" + line
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        doc = re.search(r"""(?<!<)<<-?\s*['"]?(\w+)""", line)
        if doc:
            end = doc[1]
        try:
            shlex.split(line, comments=True)
        except ValueError:
            continued = line
            continue
        if continued:
            continued = ""
            continue
        if re.match(r"\s*(?:if|while) false(?:\s*;|\s*$)", line):
            skip = True
        if skip:
            skip = not re.search(r"\b(?:fi|done)\b", line)
            continue
        yield line


def shell_words(line):
    """Split simple commands at unquoted shell operators. Ignore unsupported quoting."""
    import shlex
    # Preserve escaped operators as data even when shlex removes their backslashes.
    # NUL cannot be part of a real path. Other commands on the line remain visible.
    line = re.sub(r"\\[;&|]", "\0", line)
    # A common runner captures GUI output with name="$(ENV=... bash ...)".
    line = re.sub(r'(^|;\s*(?:do )?)\s*\w+="\$\((.*?)\)"(?=\s|;|$)', r'\1\2', line)
    # shlex otherwise makes quoted separators and literal dollars indistinguishable
    # from operators and expansions. Decline ambiguous commands.
    if re.search(r"""(["'])[;&|]+\1|\\\$|(?:^|[ =])'[^']*\$[^']*'""", line):
        return
    lexer = shlex.shlex(line, posix=True, punctuation_chars=";&|")
    lexer.whitespace_split = True
    try:
        words = list(lexer)
    except ValueError:
        return
    cmd = []
    disabled = False
    for token in words + [";"]:
        if re.fullmatch(r"[;&|]+", token):
            if cmd and not disabled:
                yield cmd
            disabled = (cmd == ["false"] and token == "&&") or (cmd == ["true"] and token == "||")
            cmd = []
        else:
            cmd.append(token)


def registered_lines(root, path, text):
    """Restrict the three flow dispatchers to their lists and named, optional app flows."""
    smoke = path == "scripts/gui-smoke.sh"
    app = path == "tests/gui/app-flows.sh"
    if not (smoke or app or path == "scripts/gui-regress.sh"):
        yield from shell_lines(text)
        return
    if smoke or app:
        listing = "app-flows.list" if app else "smoke-flows.list"
        file = os.path.join(root, "tests/gui", listing)
        flows = set(shell_lines(read(file))) if os.path.isfile(file) else set()
        if app:
            # Explicit app-flows.sh selections for the built books, bundles and acceptance.
            flows.update(("docs", "bundle-books", "bundle-proved", "bundle-codesite",
                          "trust-fsmonitor", "codesite"))
    else:
        values = re.search(r'^all="([\w ]+)"', text, re.M)
        flows = set(values[1].split()) if values else set()
    arm = r"^    ([a-z0-9|-]+)\)" if app else r"^([a-z0-9_|*-]+)\)"
    enabled = True
    for line in shell_lines(text):
        match = re.match(arm, line)
        if match:
            enabled = bool(flows.intersection(match[1].split("|")))
        if line == ("  esac" if app else "esac"):
            enabled = True
        if enabled:
            yield line


def shell_commands(path, text, root=ROOT):
    """Recognize runner registrations, literal commands, and invoked shell helpers."""
    functions = {}
    body = []
    stack = [("", body)]
    for line in registered_lines(root, path, text):
        fn = re.match(r"^(\s*)(?:function +)?([\w-]+)(?:\s*\(\s*\))?\s*\{(.*)", line)
        if fn and (re.search(r"\(\s*\)", line) or line.lstrip().startswith("function ")):
            indent, name, line = fn.groups()
            functions[name] = []
            stack.append((indent, functions[name]))
        indent, lines = stack[-1]
        if len(stack) > 1 and (re.match(r"^" + indent + r"\}\s*(?:#.*)?$", line)
                               or ((fn or line.strip().endswith(("); }", "done; }")))
                                   and re.search(r";\s*\}\s*(?:#.*)?$", line))):
            lines.append(line[:line.rfind("}")])
            stack.pop()
        else:
            lines.append(line)

    # Require each adapter to bind its first argument to the driver's input slot.
    # Check the prefix in order so a reassignment or early return also breaks the contract.
    helper = [line.strip() for line in functions.get("run", []) if line.strip() and not line.lstrip().startswith("#")]
    bound = False
    if path == "tests/gui/app-flows.sh" and len(helper) >= 4:
        bound = (helper[:3] == [
            'local name="$1" work="$2" env="$3"; shift 3',
            'local t0 r code n script="tests/gui/$name.txt"; t0=$(date +%s)',
            'if [ -f "$work.run/$name.txt" ]; then script="$work.run/$name.txt"; '
            'elif [ -f "$work/$name.txt" ]; then script="$work/$name.txt"; fi']
            and re.fullmatch(r'r="\$\((?:GUI_DRIVE_\w+="[^"]*" +)+bash scripts/gui-drive\.sh '
                             r'"\$script" "\$@"\)"; code=\$\?', helper[3]))
    elif path == "scripts/gui-regress.sh" and len(helper) >= 2:
        bound = (helper[0] == "local res code"
                 and re.fullmatch(r'res="\$\((?:GUI_DRIVE_\w+="[^"]*" +)+bash scripts/gui-drive\.sh '
                                  r'"tests/gui/\$1" "tests/fixtures/\$2"\)"; code=\$\?', helper[1]))
    elif path == "tests/gui/golden.sh" and len(helper) >= 3:
        bound = (helper[:2] == [
            'local name="$1" script="$root/tests/gui/$1" log="$2" base="$3"; shift 3',
            '[ "$bg" = watch ] && script="$(bash "$root/scripts/watch.sh" pace "$script")"']
            and re.fullmatch(r'\(cd "\$base" && env (?:IDEIL_\w+=[^ ]+ +)+IDEIL_GUI_SCRIPT="\$script" +'
                             r'IDEIL_GUI_SHOT_DIR="\$out" +IDEIL_GUI_SCALE=2 +\$\{GOLDEN_ENV:-\} +'
                             r'"\$root/\.lake/build/bin/ideil-gui" "\$@" >"\$log" 2>&1\) &', helper[2]))

    def scan(lines, env, active):
        """Follow a function at the call site with its positional parameters."""
        choices = {}
        for line in lines:
            if re.fullmatch(r"(?:exit|return)(?: +[0-9]+)?(?: +#.*)?", line):
                return
            if path == "tests/gui/app-flows.sh":
                # Each hostile fixture selects an input by gate. Hot exit and the forms of a part select by flow.
                for key, name in re.findall(r"\) (hflow|cflow)=(\w+) ;;", line):
                    choices.setdefault(key, []).append(name)
                if line.startswith("      edit="):
                    choices["edit"] = re.findall(r"\bedit=(\w+)", line)
            if path == "scripts/gui-smoke.sh":
                loop = re.search(r"for (t|wflow|nflow|f14) in ([\w/. ]+); do", line)
                if loop:
                    choices[loop[1]] = loop[2].split()
            for words in shell_words(line):
                while words and words[0] in ("if", "then", "else", "elif", "do", "!"):
                    words = words[1:]
                if words[:1] == ["local"]:
                    for arg in words[1:]:
                        k, _, v = arg.partition("=")
                        if v.startswith("$"):
                            env[k] = env.get(v[1:], v)
                    continue
                while words and re.match(r"^\w+=", words[0]):
                    key, val = words.pop(0).split("=", 1)
                    if not words:
                        env[key] = env.get(val[1:], val) if val.startswith("$") else val
                if not words:
                    continue
                if words[0] == "unset":
                    for key in words[1:]:
                        env.pop(key, None)
                    continue
                argv = [re.sub(r"\$(\w+)", lambda m: env.get(m[1], m[0]), w) for w in words]
                cmd = argv[0]
                slot = {"hostile_run": 3, "run": 1}.get(cmd, 2)
                var = re.fullmatch(r"(?:tests/gui/)?\$(\w+)(?:\.txt)?", words[slot]) if len(words) > slot else None
                if var and var[1] in choices and cmd in ("hostile_run", "bash", "run"):
                    for val in choices[var[1]]:
                        branch = list(argv)
                        branch[slot] = words[slot].replace("$" + var[1], val)
                        yield from dispatch(branch, env, active)
                else:
                    yield from dispatch(argv, env, active)

    def dispatch(argv, env, active):
        """Apply the argument convention of a known runner or a local helper."""
        cmd = argv[0]
        if cmd in ("job", "tjob") and path == "scripts/accept.sh" and len(argv) == 3:
            yield from scan([argv[2]], dict(env), active)
        elif cmd in ("stage", "tstage") and path == "scripts/qa.sh" and len(argv) > 3:
            yield from dispatch(argv[3:], env, active)
        elif cmd in ("step", "beside") and path == "scripts/gate.sh" and len(argv) > 2:
            yield from dispatch(argv[2:], env, active)
        elif argv[:2] == ["bash", "-c"] and len(argv) >= 3:
            yield from scan([argv[2]], dict(env), active)
        elif cmd == "run" and cmd in functions and len(argv) >= 2 and path in (
                "tests/gui/app-flows.sh", "scripts/gui-regress.sh", "tests/gui/golden.sh"):
            suffix = ".txt" if path == "tests/gui/app-flows.sh" else ""
            if bound:
                yield "tests/gui/" + argv[1] + suffix
        elif cmd in functions and cmd not in active:
            local = dict(env)
            local.update((str(i), v) for i, v in enumerate(argv[1:], 1))
            yield from scan(functions[cmd], local, active | {cmd})
        else:
            yield from launch(argv)
    yield from scan(body, {}, set())


def runner_closure(root=ROOT):
    """Collect reachable local scripts and GUI inputs without executing runner source."""
    todo = [r for r in RUNNER_ROOTS if os.path.isfile(os.path.join(root, r))]
    pty = os.path.join(root, "tests", "pty")
    if os.path.isdir(pty):
        todo += sorted("tests/pty/" + n for n in os.listdir(pty) if n.startswith("test_") and n.endswith(".py"))
    seen = set()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        if not f.endswith((".sh", ".py")):
            continue
        text = read(os.path.join(root, f))
        refs = python_calls(text) if f.endswith(".py") else shell_commands(f, text, root)
        for ref in refs:
            if (ref.startswith(("scripts/", "tests/")) and ".." not in ref.split("/")
                    and os.path.isfile(os.path.join(root, ref))):
                todo.append(ref)
    return seen


def run_error(root, closure, ref, path, real_qa):
    """Return an error unless the relative path is registered or has a cited hand test."""
    if path in closure:
        return None
    for doc in re.findall(r"manual: (docs/hand-tests/[\w./-]+\.md)", real_qa or ""):
        full = os.path.join(root, doc)
        if os.path.isfile(full) and ref in read(full):
            return None
    return (f"{path} is run by no runner (qa.sh, accept.sh, gate.sh, gui-smoke, gui-regress, app-flows, the pty "
            f"suite, or a script they run); wire it into one, or mark it `manual: docs/hand-tests/<file>.md` in "
            f"the real-QA cell")


def selftest_runners():
    """The run-by-a-runner rule on a planted tree: a script reached through a runner passes, one nothing runs
    fails, and one marked manual with an existing hand test passes; returns the faults found."""
    import tempfile
    bad = []
    with tempfile.TemporaryDirectory(prefix="feature-coverage-") as d:
        def put(rel, text):
            """Write `text` to `rel` under the planted tree."""
            os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
            with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
                f.write(text)
        put("scripts/inner.sh", "bash tests/gui/reached.sh; gui-drive tests/gui/flow_reached.txt\n")
        put("tests/gui/reached.sh", "true\n")
        put("tests/gui/orphan.sh", "true\n")
        put("tests/gui/flow_reached.txt", "expect x = y\n")
        put("tests/gui/flow_orphan.txt", "expect x = y\n")
        put("tests/gui/flow_word.txt", "expect x = y\n")
        put("tests/gui/selftest_py.py", "pass\n")
        put("tests/pty/test_a.py", "import subprocess\ndef run(p): subprocess.run(['bash', p])\n"
                                   "run('tests/gui/from_pty.sh')\n")
        put("tests/gui/from_pty.sh", "true\n")
        put("docs/hand-tests/display.md", "Run tests/gui/orphan.sh by hand and look.\n")
        # mentions that run nothing: a comment and a message in a runner, a comment and a docstring in a pty test
        put("scripts/qa.sh", "bash scripts/inner.sh\n# bash tests/gui/in_comment.sh\nx=1  # tests/gui/in_comment2.sh\n"
                             "echo 'see tests/gui/in_echo.sh'\nbash -c 'bash tests/gui/quoted.sh'\n"
                             # only a self-test or a usage text is run: the test itself is not
                             "bash tests/gui/selftest_only.sh --selftest && python3 tests/gui/selftest_py.py selftest\n"
                             "bash tests/gui/classify_only.sh --classify a b\n"
                             # a step script's name given to a runner's self-test runs nothing
                             "bash tests/gui/flows_selftest.sh --selftest flow_word\n")
        put("tests/pty/test_b.py", '"""Mentions tests/gui/in_docstring.sh."""\n# run tests/gui/in_pycomment.sh\n'
                                   'import subprocess\nS = "tests/gui/by_name.sh"\nsubprocess.run(["bash", S])\n'
                                   'x = "tests/gui/unused_string.sh"\n')
        for n in ("in_comment", "in_comment2", "in_echo", "quoted", "in_docstring", "in_pycomment", "by_name",
                  "unused_string", "selftest_only", "classify_only"):
            put("tests/gui/%s.sh" % n, "true\n")
        c = runner_closure(d)
        cases = [("reached", "tests/gui/reached.sh", "", True), ("flow_reached", "tests/gui/flow_reached.txt", "", True),
                 ("from_pty", "tests/gui/from_pty.sh", "", True), ("orphan", "tests/gui/orphan.sh", "", False),
                 ("flow_orphan", "tests/gui/flow_orphan.txt", "", False),
                 ("orphan", "tests/gui/orphan.sh", "manual: docs/hand-tests/display.md", True),
                 ("orphan", "tests/gui/orphan.sh", "manual: docs/hand-tests/none.md", False),
                 ("flow_orphan", "tests/gui/flow_orphan.txt", "manual: docs/hand-tests/display.md", False),
                 ("in_comment", "tests/gui/in_comment.sh", "", False), ("in_comment2", "tests/gui/in_comment2.sh", "", False),
                 ("in_echo", "tests/gui/in_echo.sh", "", False), ("quoted", "tests/gui/quoted.sh", "", True),
                 ("in_docstring", "tests/gui/in_docstring.sh", "", False),
                 ("in_pycomment", "tests/gui/in_pycomment.sh", "", False), ("by_name", "tests/gui/by_name.sh", "", True),
                 ("unused_string", "tests/gui/unused_string.sh", "", False),
                 ("selftest_only", "tests/gui/selftest_only.sh", "", False),
                 ("classify_only", "tests/gui/classify_only.sh", "", False),
                 ("flow_word", "tests/gui/flow_word.txt", "", False)]
        for ref, path, qa, ok in cases:
            got = run_error(d, c, ref, path, qa) is None
            if got != ok:
                bad.append(f"{path} with {qa or 'no mark'}: {'passes' if got else 'fails'}, want {'pass' if ok else 'fail'}")
        # Only the command and GUI input slots are evidence. Never execute a planted file.
        script = "tests/gui/orphan.sh"
        spaced = script.removesuffix(".sh") + " with spaces.sh"
        put(spaced, "exit 1\n")
        probes = [
            ("quoted separator", 'echo ";" bash tests/gui/orphan.sh', "", False),
            ("quoted expansion", "p=tests/gui/orphan.sh\nbash '$p'", "", False),
            ("multiline output", 'echo "demo\nbash tests/gui/orphan.sh\n"', "", False),
            ("changed arguments", "", 'args=["bash","tests/gui/orphan.sh"]\n'
                                      'args.append("--selftest")\nsubprocess.run(args)', False),
            ("shell assignment", "old_test=tests/gui/orphan.sh", "", False),
            ("Python message", "", 'print("tests/gui/orphan.sh")', False),
            ("Python comment", "", '# subprocess.run(["bash", "tests/gui/orphan.sh"])', False),
            ("Python argument", "", 'subprocess.run(["echo", "tests/gui/orphan.sh"])', False),
            ("Python classifier", "", 'subprocess.run(["bash", "tests/gui/orphan.sh", "--selftest"])', False),
            ("Python syntax", "", 'subprocess.run(["bash", "tests/gui/orphan.sh"]', False),
            ("Python helper", "", 'def invoke(p): subprocess.run(["bash", p])\ninvoke("tests/gui/orphan.sh")', True),
            ("unused helper", "", 'def invoke(): subprocess.run(["bash", "tests/gui/orphan.sh"])', False),
            ("dead branch", "", 'if False: subprocess.run(["bash", "tests/gui/orphan.sh"])', False),
            ("shell helper", 'invoke() { bash "$1"; }\np=tests/gui/orphan.sh\ninvoke "$p"', "", True),
            ("unused function", 'invoke() {\n  bash tests/gui/orphan.sh\n}', "", False),
            ("quoted text", 'printf "%s" "bash tests/gui/orphan.sh"', "", False),
            ("input document", "cat <<'END'\nbash tests/gui/orphan.sh\nEND", "", False),
            ("false branch", "if false; then bash tests/gui/orphan.sh; fi", "", False),
            ("short circuit", "false && bash tests/gui/orphan.sh", "", False),
            ("unreachable", "exit 0\nbash tests/gui/orphan.sh", "", False),
            ("unset", 'p=tests/gui/orphan.sh\nunset p\nbash "$p"', "", False),
            ("shell argument", "bash scripts/inner.sh tests/gui/orphan.sh", "", False),
            ("other directory", "bash elsewhere/tests/gui/orphan.sh", "", False),
            ("path suffix", f"bash {script}.old", "", False),
            ("relative path", "bash ./tests/gui/orphan.sh # --help", "", True),
            ("file predicate", "test -f tests/gui/orphan.sh", "", False),
        ]
        for separator in ("|", "||", "&", "&&", ";", ";;"):
            escaped = "".join("\\" + c for c in separator)
            probes.append(("escaped " + separator, f"echo {escaped} bash {script}", "", False))
        probes.append(("real separator", f"echo example | bash {script}", "", True))
        for label, shell, python, expected in probes:
            put("scripts/qa.sh", shell + "\n")
            put("tests/pty/test_b.py", "import subprocess\n" + python + "\n")
            if (script in runner_closure(d)) != expected:
                bad.append(label)
        put("scripts/qa.sh", f'bash "{spaced}"\n')
        if spaced not in runner_closure(d):
            bad.append("quoted shell path")
        put("scripts/qa.sh", "")
        put("tests/pty/test_b.py", f'import subprocess\nsubprocess.run(["bash", "{spaced}"])')
        if spaced not in runner_closure(d):
            bad.append("Python path with spaces")
        put("scripts/accept.sh", 'job probe "bash tests/gui/orphan.sh"\n')
        put("scripts/gui-smoke.sh", 'flow() {\ncase "$1" in\nexample)\n'
                                    'bash scripts/gui-drive.sh tests/gui/flow_word.txt\n;;\nesac\n}\nflow "$one"\n')
        put("tests/gui/smoke-flows.list", "example\n")
        if not {script, "tests/gui/flow_word.txt"} <= runner_closure(d):
            bad.append("acceptance job or registered smoke arm")
        put("tests/gui/smoke-flows.list", "other\n")
        if "tests/gui/flow_word.txt" in runner_closure(d):
            bad.append("unregistered arm")
    # Mutate the real launchers in memory. No runner or fixture is executed.
    for path, original, replacement, step in [
            ("tests/gui/app-flows.sh", 'bash scripts/gui-drive.sh "$script"', 'echo "$script"', "chrome_targets"),
            ("tests/gui/app-flows.sh", 'name="$1" work="$2"', 'name="$2" work="$2"', "chrome_targets"),
            ("scripts/gui-regress.sh", 'bash scripts/gui-drive.sh "tests/gui/$1"',
             "bash scripts/gui-drive.sh tests/gui/dialog_shot.txt", "glyphs_cjk"),
            ("tests/gui/golden.sh", 'IDEIL_GUI_SCRIPT="$script"', 'IDEIL_GUI_SCRIPT="$log"', "golden_empty_mouse"),
            ("tests/gui/golden.sh", '"$root/.lake/build/bin/ideil-gui"', 'echo', "golden_empty_mouse")]:
        source = read(os.path.join(ROOT, path))
        target = "tests/gui/" + step + ".txt"
        if (target not in shell_commands(path, source)
                or target in shell_commands(path, source.replace(original, replacement))):
            bad.append(f"{path}: check the binding of {step} to its driver")
    return bad


def selftest():
    """Run `unit_name_error` on two in-memory rows (a related citation, an unrelated one) and the
    run-by-a-runner rule on a planted tree; 1 if either answers wrongly, else 0."""
    runner_faults = selftest_runners()
    for f in runner_faults:
        print(f"selftest: runner rule: {f}")
    keys_of = {"quit": ["Ctrl-Q"]}
    ids = ["`quit`", "Quit"]
    good = unit_name_error("command", ids, "quit: with unsaved changes the first Ctrl-Q asks", keys_of)
    bad = unit_name_error("command", ids, "replace in files: the confirm dialog opens (", keys_of)
    near = unit_name_error("command", ["`restartEngine`", "Lean: Restart Engine"],
                           "motion: Ctrl-Right moves a word", {"restartEngine": ["Ctrl-R"]})
    if good is None and bad is not None and near is not None and not runner_faults:
        print("selftest: PASS")
        return 0
    print(f"selftest: FAIL (related {good!r}, unrelated {bad!r}, key prefix {near!r})")
    return 1


def split_refs(cell):
    """`; `-separated tokens, code spans kept whole."""
    toks, cur, tick = [], "", 0
    i = 0
    while i < len(cell):
        ch = cell[i]
        if ch == "`":
            j = i
            while j < len(cell) and cell[j] == "`":
                j += 1
            n = j - i
            tick = n if tick == 0 else (0 if tick == n else tick)
            cur += cell[i:j]
            i = j
            continue
        if ch == ";" and tick == 0:
            toks.append(cur.strip())
            cur = ""
        else:
            cur += ch
        i += 1
    if cur.strip():
        toks.append(cur.strip())
    return toks


class Tests:
    def __init__(self):
        """Read every file the references can name: the LeanTests sources, tests/engine/run.sh, the
        gui runner scripts and step files, and the tests/pty modules.
        """
        self.lean = {}
        d = os.path.join(ROOT, "LeanTests")
        for fn in os.listdir(d):
            if fn.endswith(".lean"):
                self.lean[fn[:-5]] = join_string_gaps(read(os.path.join(d, fn)))
        # the parts of a test module, in the folder of its name, belong to it when it or a part imports them
        for name in list(self.lean):
            seen = set()
            while True:
                new = set(re.findall(rf"^import LeanTests\.{name}\.(\w+)$", self.lean[name], re.M)) - seen
                if not new:
                    break
                for part in sorted(new):
                    self.lean[name] += "\n" + join_string_gaps(read(os.path.join(d, name, part + ".lean")))
                seen |= new
        self.engine = read(os.path.join(ROOT, "tests", "engine", "run.sh"))
        # what runs the gui scripts, and their text (for the stricter checks)
        self.runners = ""
        for f in ["scripts/gui-smoke.sh", "scripts/gui-regress.sh", "scripts/reference-shots.sh", "scripts/gui-session-check.sh",
                  "scripts/mac-smoke.sh", "scripts/mac-menu-check.sh"] + [os.path.join("tests", "gui", n) for n in os.listdir(os.path.join(ROOT, "tests", "gui")) if n.endswith(".sh")]:
            fp = os.path.join(ROOT, f)
            if os.path.exists(fp):
                self.runners += read(fp) + "\n"
        self.guitext = {}
        gd = os.path.join(ROOT, "tests", "gui")
        for fn in os.listdir(gd):
            if fn.endswith(".txt"):
                self.guitext[fn[:-4]] = read(os.path.join(gd, fn))
        self.closure = runner_closure()
        self.pyfiles = {}
        pd = os.path.join(ROOT, "tests", "pty")
        for fn in os.listdir(pd):
            if fn.startswith("test_") and fn.endswith(".py"):
                self.pyfiles[fn] = read(os.path.join(pd, fn))

    def lean_ok(self, ref, layer):
        """None if `ref` (`File: name prefix`) names a check in LeanTests/<File>.lean that the given
        `layer` (unit or stub) runs, else the error text.
        """
        m = re.fullmatch(r"([A-Za-z0-9]+): (.+)", ref)
        if not m:
            return f"not `File: name prefix`: {ref}"
        f, prefix = m.group(1), m.group(2)
        if f not in self.lean:
            return f"no LeanTests/{f}.lean"
        if layer == "unit" and f not in UNIT_FILES:
            return f"LeanTests/{f}.lean is not run by ideil-test / ideil-engine-test (put it under stub)"
        if layer == "stub" and f in UNIT_FILES:
            return f"LeanTests/{f}.lean is run by ideil-test (put it under unit)"
        if ('"' + prefix) not in self.lean[f]:
            return f"no check named `{prefix}…` in LeanTests/{f}.lean"
        return None

    def check(self, layer, ref, real_qa=""):
        """None if the test reference `ref` exists for `layer` (a gui script: and a runner runs it, or the row's
        `real_qa` cell marks it manual), else the error text."""
        if layer in ("unit", "stub"):
            if layer == "unit" and ref.startswith("engine: "):
                return None if ref[8:] in self.engine else f"`{ref[8:]}` not in tests/engine/run.sh"
            return self.lean_ok(ref, layer)
        if layer == "pty":
            if "::" in ref:
                f, t = ref.split("::", 1)
                if f not in self.pyfiles:
                    return f"no tests/pty/{f}"
                meth = t.split(".")[-1]
                return None if re.search(rf"def {re.escape(meth)}\(", self.pyfiles[f]) else f"no {meth} in tests/pty/{f}"
            return None if os.path.exists(os.path.join(ROOT, "tests", "scenarios", ref + ".txt")) \
                else f"no tests/scenarios/{ref}.txt"
        if layer == "gui script":
            for p in [("tests", "gui", ref + ".txt"), ("tests", "gui", ref + ".sh"), ("scripts", ref + ".sh")]:
                if os.path.exists(os.path.join(ROOT, *p)):
                    # a script nothing runs tests nothing
                    return run_error(ROOT, self.closure, ref, "/".join(p), real_qa)
            return f"no tests/gui/{ref}.txt|.sh or scripts/{ref}.sh"
        if layer == "real QA":
            if re.fullmatch(r"(scripts|docs|tests)/\S+", ref):
                return None if os.path.exists(os.path.join(ROOT, ref)) else f"no {ref}"
            return None
        return "unknown layer"


PLAIN = re.compile(r"none|n\.a\.( \(.*\))?|pending \(.*\)")


def asserting(tests, ref):
    """A gui step script asserts when it has `expect` steps or its runner checks something after it
    (a trace grep / png probe / file check naming the script's shots or the script)."""
    t = tests.guitext.get(ref)
    if t is None:
        return True  # a .sh runner: its own checks
    if re.search(r"^\s*expect\b", t, re.M):
        return True
    shots = re.findall(r"^\s*shot\s+(\S+?)(?:\.png)?\s*$", t, re.M)
    return any(re.search(re.escape(sh) + r"\.png", tests.runners) and "png_probe" in tests.runners for sh in shots) or \
        bool(re.search(r"FAIL \(" + re.escape(ref) + r"[:)]", tests.runners))


WEAK = []


def check_cells(tests, kind, n, cells, errors, ids=(), keys_of=None):
    """-> 'covered' | 'pending' | 'none', per-layer bools."""
    has = {}
    # a backticked `@name` in the feature's text must be addressed by a cited gui step script
    want = [w for w in re.findall(r"`@([^`\s]+)`", " ".join(ids)) if w != "name"]
    scripts = [strip_code(t) for t in split_refs(cells[3]) if t.startswith("`") and strip_code(t) in tests.guitext]
    for w in want:  # some cited step script must press / move at that target
        if not any("@" + w in tests.guitext[r] for r in scripts):
            errors.append(f"FEATURES.md:{n}: gui script: no cited step script addresses @{w} ({', '.join(scripts) or 'none cited'})")
    for ref in scripts:
        if not asserting(tests, ref):
            WEAK.append((n, ref))
    pending = False
    for layer, cell in zip(LAYERS, cells):
        refs = 0
        for tok in split_refs(cell):
            if tok.startswith("`"):
                ref = strip_code(tok)
                err = tests.check(layer, ref, cells[4] if len(cells) > 4 else "")
                if not err and layer == "unit" and not ref.startswith("engine: ") and ids:
                    err = unit_name_error(kind, ids, ref.split(": ", 1)[1], keys_of or {})
                if err:
                    errors.append(f"FEATURES.md:{n}: {layer}: {err}")
                else:
                    refs += 1
            elif PLAIN.fullmatch(tok):
                pending = pending or tok.startswith("pending")
            elif layer == "real QA":
                pass
            else:
                errors.append(f"FEATURES.md:{n}: {layer}: bad cell token {tok!r} (refs go in backticks)")
        has[layer] = refs > 0
    covered = any(has[l] for l in LAYERS[:4])
    # a row whose four test cells all say `n.a.` has a written reason (not a gap)
    na = all(c.strip().startswith("n.a.") for c in cells[:4])
    return ("covered" if covered else "pending" if pending else "na" if na else "none"), has


def check_matrix(reg, rows):
    """Compare the matrix `rows` with the registry `reg` in both directions and check every test
    reference; returns (error strings, per-section statistics).
    """
    tests = Tests()
    errors = []
    # completeness, both ways
    want = {
        "command": set(reg["command"]),
        "menu": set(reg["menu"]),
        "key": set(reg["key"]),
        "setting": set(f"config:{k}" for k in reg["config"]) | set(f"env:{e}" for e in reg["env"]),
    }
    got = defaultdict(dict)
    for kind, rs in rows.items():
        for n, ids, _ in rs:
            if kind == "command":
                key = strip_code(ids[0])
            elif kind == "menu":
                key = strip_code(ids[0])
                cmd = strip_code(ids[1]) if len(ids) > 1 else ""
                tgt = reg["menu"].get(key, {}).get("target")
                if tgt is not None and cmd != tgt:
                    errors.append(f"FEATURES.md:{n}: menu row {key!r} names `{cmd}`, the menu runs `{tgt}`")
            elif kind == "key":
                key = (strip_code(ids[0]), strip_code(ids[1]) if len(ids) > 1 else "")
            elif kind == "setting":
                key = f"{strip_code(ids[1]) if len(ids) > 1 else ''}:{strip_code(ids[0])}"
            else:
                key = (n,)
            if key in got[kind]:
                errors.append(f"FEATURES.md:{n}: duplicate row {key!r} (also line {got[kind][key]})")
            got[kind][key] = n
    for kind, keys in want.items():
        for k in sorted(keys, key=str):
            if k not in got[kind]:
                errors.append(f"missing row in FEATURES.md ({kind}): {k!r}")
        for k, n in got[kind].items():
            if kind == "setting" and not (k.startswith("config:") or k.startswith("env:")):
                continue  # config files and other documented settings
            if k not in keys:
                errors.append(f"FEATURES.md:{n}: row {k!r} names no registered {kind}")
    # tests
    stats = OrderedDict()
    keys_of = defaultdict(list)  # command id -> the key labels bound to it
    for _, ids, _ in rows.get("key", []):
        if len(ids) > 1:
            keys_of[strip_code(ids[1])].append(strip_code(ids[0]))
    for kind, rs in rows.items():
        st = {"rows": 0, "covered": 0, "none": 0, "na": 0, "pending": 0, **{l: 0 for l in LAYERS}}
        for n, ids, cells in rs:
            status, has = check_cells(tests, kind, n, cells, errors, ids, keys_of)
            st["rows"] += 1
            st[status] += 1
            for l in LAYERS:
                st[l] += has[l]
        stats[kind] = st
    return errors, stats


# ---------------------------------------------------------------- suggest

def harness_tokens(label):
    """Key label -> the tests/pty harness / gui script key names it is typed as (a sequence)."""
    special = {"Esc b": ["A-b"], "Esc f": ["A-f"], "Alt-Shift-F": ["A-F"], "Alt-D": ["A-d"]}
    if label in special:
        return special[label]
    seq = []
    for part in label.split(" "):
        mods, key = part.split("-")[:-1], part.split("-")[-1]
        if part.endswith("--"):
            mods, key = part[:-2].split("-"), "Minus"
        pre = ""
        for m in mods:
            pre += {"Ctrl": "C-", "Shift": "S-", "Alt": "A-"}.get(m, "")
        key = {"Backspace": "BS", "Delete": "Del", "`": "Grave", "/": "Slash", "\\": "Backslash",
               "=": "Equal", "0": "0"}.get(key, key)
        if pre.startswith("C-") and len(key) == 1 and key.isalpha() and "S-" not in pre:
            key = key.lower()
        seq.append(pre + key)
    return seq


def scan_lean_checks(tests):
    """[(file, prefix, block text)] in source order."""
    out = []
    pat = re.compile(r'\b(?:check|chk|ck)\w*\s+(?:r\s+)?(?:s!)?"([^"\n]*)"?')
    for f, txt in tests.lean.items():
        last = 0
        for m in pat.finditer(txt):
            name = m.group(1).split("{")[0].rstrip(" (:,`")
            if "`" in name:
                name = name.split("`")[0].rstrip(" (:,")
            if len(name) < 6 or "|" in name:
                last = m.end()
                continue
            out.append((f, name, txt[last:m.end()]))
            last = m.end()
    return out


CMD_PATS = [re.compile(p) for p in [
    r"Command\.(?:run\s+)?\(?\.?([a-zA-Z][a-zA-Z0-9]*)\b", r"\.command\s+\.([a-zA-Z][a-zA-Z0-9]*)\b",
    r"\bcmd\s+[a-z0-9_']+\s+\.([a-zA-Z][a-zA-Z0-9]*)\b", r"\(\.([a-zA-Z][a-zA-Z0-9]*)\s*:\s*Command\)",
    r"\bmenuId\s+\.([a-zA-Z][a-zA-Z0-9]*)\b", r"\bidOf\s+\.([a-zA-Z][a-zA-Z0-9]*)\b"]]


def cmd_refs_in(block, keys):
    """The command keys from `keys` that appear in the last 40 lines of the source text `block`."""
    found = set()
    # only the last 40 lines before the check (arrange, act, assert)
    for line in block.splitlines()[-40:]:
        for p in CMD_PATS:
            for k in p.findall(line):
                if k in keys and k not in ("run", "all", "title", "key", "ofKey"):
                    found.add(k)
    return found


def suggest(reg):
    """Print matrix rows for every registered command, menu entry and key binding, with the tests
    found by heuristics (the bootstrap of the matrix).
    """
    tests = Tests()
    checks = scan_lean_checks(tests)
    keys = set(reg["command"])
    by_cmd = defaultdict(lambda: {"unit": [], "stub": []})
    for f, name, block in checks:
        layer = "unit" if f in UNIT_FILES else "stub"
        hits = cmd_refs_in(block, keys)
        for k, info in reg["command"].items():
            if info["title"] in name and len(info["title"]) > 5:
                hits.add(k)
        for k in hits:
            lst = by_cmd[k][layer]
            ref = f"{f}: {name}"
            if ref not in lst:
                lst.append(ref)
    # scenarios / gui scripts
    scen = {}
    sd = os.path.join(ROOT, "tests", "scenarios")
    for fn in sorted(os.listdir(sd)):
        if fn.endswith(".txt"):
            scen[fn[:-4]] = read(os.path.join(sd, fn))
    guis = {}
    gd = os.path.join(ROOT, "tests", "gui")
    for fn in sorted(os.listdir(gd)):
        if fn.endswith(".txt"):
            guis[fn[:-4]] = read(os.path.join(gd, fn))

    def typed(text, seq):
        """Whether the scenario text types the key sequence `seq` (consecutive `key` or `type`
        steps).
        """
        steps = []
        for line in text.splitlines():
            if line.startswith("key "):
                steps += line[4:].split()
            elif line.startswith("type "):
                steps += [t for t in re.findall(r"<([^<>]+)>|(.)", line[5:]) for t in [t[0] or t[1]]]
        for i in range(len(steps) - len(seq) + 1):
            if steps[i:i + len(seq)] == seq:
                return True
        return False

    key_pty, key_gui = defaultdict(list), defaultdict(list)
    for (label, cmd) in reg["key"]:
        seq = harness_tokens(label)
        for n, t in scen.items():
            if typed(t, seq):
                key_pty[(label, cmd)].append(n)
        for n, t in guis.items():
            if not n.endswith("_mouse") and typed(t, seq):
                key_gui[(label, cmd)].append(n)
    menu_gui = defaultdict(list)
    for n, t in guis.items():
        for line in t.splitlines():
            m = re.match(r"menu (\S+) (.+)$", line.strip())
            if m:
                k = f"{m.group(1)} > {m.group(2).strip()}"
                if n not in menu_gui[k]:
                    menu_gui[k].append(n)
    cmd_pty, cmd_gui = defaultdict(list), defaultdict(list)
    for (label, cmd), ns in key_pty.items():
        for n in ns:
            if n not in cmd_pty[cmd]:
                cmd_pty[cmd].append(n)
    for (label, cmd), ns in key_gui.items():
        for n in ns:
            if n not in cmd_gui[cmd]:
                cmd_gui[cmd].append(n)
    for k, ns in menu_gui.items():
        tgt = reg["menu"].get(k, {}).get("target")
        if tgt:
            for n in ns:
                if n not in cmd_gui[tgt]:
                    cmd_gui[tgt].append(n)
    for cmd, info in reg["command"].items():
        t = info["title"]
        for n, txt in scen.items():
            if re.search(r"^type .*" + re.escape(t[:max(8, len(t) // 2)].lower()), txt, re.M | re.I):
                if n not in cmd_pty[cmd]:
                    cmd_pty[cmd].append(n)

    def cell(refs, k=3):
        """A matrix cell for the first `k` references in `refs` (backticked, `; `-separated), or
        `none`.
        """
        return "; ".join(f"`{r}`" for r in refs[:k]) if refs else "none"

    print("## Commands\n")
    print("| Command | Title | " + " | ".join(LAYERS) + " |")
    print("|---|---|---|---|---|---|---|")
    for k, info in reg["command"].items():
        print(f"| `{k}` | {info['title']} | {cell(by_cmd[k]['unit'], 2)} | {cell(by_cmd[k]['stub'])} | "
              f"{cell(cmd_pty[k])} | {cell(cmd_gui[k])} | none |")
    print("\n## Menu items\n")
    print("| Menu item | Command | " + " | ".join(LAYERS) + " |")
    print("|---|---|---|---|---|---|---|")
    for k, info in reg["menu"].items():
        print(f"| {k} | `{info['target']}` | none | none | none | {cell(menu_gui[k])} | none |")
    print("\n## Key bindings\n")
    print("| Key | Command | " + " | ".join(LAYERS) + " |")
    print("|---|---|---|---|---|---|---|")
    for (label, cmd), info in reg["key"].items():
        lab = f"`` {label} ``" if "`" in label else f"`{label}`"
        print(f"| {lab} | `{cmd}` | none | none | {cell(key_pty[(label, cmd)])} | "
              f"{cell(key_gui[(label, cmd)])} | none |")


def missing(reg, rows):
    """Print one `missing row` line for each registered feature that has no row in the matrix
    `rows`.
    """
    errors, _ = check_matrix(reg, rows)
    for e in errors:
        if e.startswith("missing row"):
            print(e)


def main():
    """Command-line entry: read the registry dump, then check the matrix, or with `--suggest` or
    `--missing` print rows; returns the exit status (1 on any error).
    """
    args = sys.argv[1:]
    if "--selftest" in args:
        return selftest()
    dump = None
    if "--dump" in args:
        dump = read(args[args.index("--dump") + 1])
    else:
        dump = sys.stdin.read()
    reg = load_registry(dump)
    if "--suggest" in args:
        suggest(reg)
        return 0
    rows = load_matrix(FEATURES)
    if "--missing" in args:
        missing(reg, rows)
        return 0
    errors, stats = check_matrix(reg, rows)
    tot = defaultdict(int)
    for kind, st in stats.items():
        print(f"{kind:8} rows {st['rows']:4}  covered {st['covered']:4}  none {st['none']:4}  n.a. {st['na']:3}  pending {st['pending']:3}  "
              + "  ".join(f"{l} {st[l]}" for l in LAYERS))
        for k, v in st.items():
            tot[k] += v
    print(f"{'total':8} rows {tot['rows']:4}  covered {tot['covered']:4}  none {tot['none']:4}  n.a. {tot['na']:3}  pending {tot['pending']:3}  "
          + "  ".join(f"{l} {tot[l]}" for l in LAYERS))
    print(f"registry: {len(reg['command'])} commands, {len(reg['menu'])} menu entries, {len(reg['key'])} key bindings, "
          f"{len(reg['config'])} config keys, {len(reg['env'])} env vars")
    weak_rows = sorted(set(n for n, _ in WEAK))
    print(f"gui refs without an assertion (shots only): {len(WEAK)} refs on {len(weak_rows)} rows"
          + (" (--weak lists them)" if WEAK and "--weak" not in sys.argv else ""))
    if "--weak" in sys.argv:
        for n, r in WEAK:
            print(f"WEAK FEATURES.md:{n}: {r}")
    for e in errors:
        print("ERROR " + e)
    if errors:
        print(f"feature-coverage: FAIL ({len(errors)} errors)")
        return 1
    print("feature-coverage: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
