#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The shared lists that many branches add to: generated parts, union-merge rules and their checks.

Two branches that each add a line to the same hand-kept list conflict when they merge, although
neither change is wrong. The lists below are therefore either generated from the files they name
or merged by git's `union` driver (`.gitattributes`), which keeps the lines of both sides. A union
merge can leave a line twice, or the old and the new form of a line both edited on two branches;
this script's `--check` finds both, so a merge that went wrong in that way fails the static checks
instead of passing silently.

    python3 -I scripts/gen-registry.py              # rewrite the generated parts
    python3 -I scripts/gen-registry.py --check      # fail when a list is out of step (static checks)
    python3 -I scripts/gen-registry.py --selftest   # two scratch branches append, merge, check

The lists:

* `LeanTests/StubUnits.lean`: the stub suite's units (one line per unit, union-merged; the order
  is not a contract: the shards of `scripts/qa.sh` run the units in the order of their cost) and
  its imports, generated: one per module that declares a unit's function, sorted. The rest of the
  file is the fixed frame below.
* The test modules themselves: no module of `LeanTests/` runs checks in a `run_cmd`, where each
  build would run them and no count would show them, and each function of the type
  `Environment → IO (Array String)` has a unit (`LeanTests/Support/Header.lean`).
* `tests/gui/smoke-flows.list`, `tests/gui/app-flows.list`: the flows `scripts/gui-smoke.sh` and
  `tests/gui/app-flows.sh` run by default (union-merged); each named flow has its arm in the script.
* Keyed tables, union-merged, each key at most once: `manual/coverage.tsv` (kind and id), the
  recorded digests (`tests/digests/hit-digests.txt`, `tests/digests/frame-digests.txt`,
  `tests/digests/screen-digests.txt`: the frame's name, or its fields but the digest; a key twice means two branches recorded it, and
  it is re-recorded on the merged head), the ledger table of `docs/PURITY.md` (the path),
  `scripts/brand-allow.txt` and `manual/api-allow.txt` (the line).
* `docs/FEATURES.md` (union-merged): no table row twice.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

STUB = "LeanTests/StubUnits.lean"

HEADER = """/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Support.Units
"""

FRAME = """
/-!
# The stub suite's units

The test units of `ideil-gui-test` (`LeanTests/Gui.lean`'s `main` runs `all`). Each line `f … ck` or
`f … r` below is one unit (`LeanTests/Support/Units.lean`): a new test module adds its line here,
anywhere in the list, and runs `python3 -I scripts/gen-registry.py`, which writes the imports
above. The file is merged with git's `union` driver, so two branches that each add a unit merge
without a conflict; `python3 -I scripts/gen-registry.py --check` (a static check) fails on a unit
listed twice or an import out of step.
-/

namespace LeanTests.StubUnits

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Result Check)

-- one `do` block of every module's run: deeper than the default limit
set_option maxRecDepth 1024 in
/-- Run the stub suite's units with the result counter `r` and the check callback `ck`;
`coreChecks` is the suite's own unit, the checks of `LeanTests/Gui.lean`. -/
def all (r : IO.Ref Result) (ck : Check) (coreChecks : IO.Ref Result → IO Unit) :
    IO Unit := units% do
"""

FOOTER = """
end LeanTests.StubUnits
"""

UNIT_RE = re.compile(r"^  ([A-Za-z_][A-Za-z0-9_.']*)(?: [^-]*?)? (?:ck|r)(?: .*)?$")


def read(root, rel):
    """The text of `rel` under `root`, or None when it is missing."""
    try:
        with open(os.path.join(root, rel), encoding="utf-8") as f:
            return f.read()
    except OSError:
        return None


def decls(root):
    """Map each top-level declaration of `LeanTests/` to its module (`LeanTests.X.Y`)."""
    out = {}
    base = os.path.join(root, "LeanTests")
    for d, dirs, files in os.walk(base):
        dirs.sort()
        for fn in sorted(files):
            if not fn.endswith(".lean"):
                continue
            path = os.path.join(d, fn)
            rel = os.path.relpath(path, root)
            mod = rel[:-5].replace(os.sep, ".")
            if mod in ("LeanTests.Gui", "LeanTests.StubUnits"):
                continue
            ns = []
            with open(path, encoding="utf-8") as f:
                for line in f:
                    m = re.match(r"^namespace ([A-Za-z0-9_.']+)", line)
                    if m:
                        ns.append(m.group(1))
                        continue
                    m = re.match(r"^end ([A-Za-z0-9_.']+)", line)
                    if m and ns and ns[-1] == m.group(1):
                        ns.pop()
                        continue
                    m = re.match(r"^(?:@\[[^\]]*\] )?(?:(?:private|protected|partial|unsafe|"
                                 r"noncomputable) )*def ([A-Za-z0-9_.']+)", line)
                    if m and not line.startswith("private"):
                        full = ".".join(ns + [m.group(1)])
                        out.setdefault(full, mod)
    return out


def parse_stub(text):
    """(imports, unit lines, frame) of the stub registry's text; frame is the text without both."""
    imports, units, frame = [], [], []
    in_units = False
    for line in text.split("\n"):
        if line.startswith("import ") and not in_units:
            imports.append(line[len("import "):].strip())
            continue
        if in_units:
            if line.startswith("  "):
                units.append(line)
                continue
            in_units = False
        frame.append(line)
        if line.endswith(":= units% do"):
            in_units = True
    return imports, units, "\n".join(frame)


def unit_name(line):
    """The function a unit line calls, or None for a comment line."""
    if line.strip().startswith("--"):
        return None
    code = line.split("  --")[0].rstrip()
    m = UNIT_RE.match(code)
    return m.group(1) if m else ""


def stub_imports(root, units):
    """The sorted modules that declare the units' functions; errors for names found nowhere."""
    table = decls(root)
    mods, errs = set(), []
    for line in units:
        n = unit_name(line)
        if n is None or n == "coreChecks":
            continue
        hits = {m for full, m in table.items() if full == n or full.endswith("." + n)}
        if not hits:
            errs.append(f"{STUB}: no module under LeanTests/ declares the unit `{n}`")
        mods |= hits
    return sorted(mods), errs


def render_stub(imports, units):
    """The stub registry's text."""
    imp = "".join(f"import {m}\n" for m in ["LeanTests.Support.Units"] + imports)
    return HEADER.replace("import LeanTests.Support.Units\n", imp) + FRAME + \
        "\n".join(units) + "\n" + FOOTER


def check_stub(root):
    """Errors of the stub registry."""
    text = read(root, STUB)
    if text is None:
        return [f"{STUB}: missing"]
    imports, units, frame = parse_stub(text)
    errs = []
    seen = set()
    for line in units:
        n = unit_name(line)
        code = line.split("  --")[0].strip()
        if n == "":
            errs.append(f"{STUB}: not a unit line: {line.strip()}")
        elif n is not None:
            if code in seen:
                errs.append(f"{STUB}: the unit `{code}` is listed twice (a union merge kept both "
                            "sides: delete one line)")
            seen.add(code)
    want, e2 = stub_imports(root, units)
    errs += e2
    have = [m for m in imports if m != "LeanTests.Support.Units"]
    if len(set(have)) != len(have):
        errs.append(f"{STUB}: an import is listed twice")
    if set(have) != set(want):
        miss = sorted(set(want) - set(have))
        extra = sorted(set(have) - set(want))
        errs.append(f"{STUB}: imports out of step (missing {miss}, not needed {extra}): run "
                    "python3 -I scripts/gen-registry.py")
    _, _, want_frame = parse_stub(render_stub(have, units))
    if frame != want_frame:
        errs.append(f"{STUB}: the text outside the imports and the unit lines differs from the "
                    "generator's frame (a union merge of two edits?): run "
                    "python3 -I scripts/gen-registry.py and look at the diff")
    return errs


# the modules with a `run_cmd` that is no run of checks, each with why
RUN_CMD = {"LeanTests/CadBridge.lean": "reads the import list and the externals of a compiled module"}


def check_elaborated(root):
    """Errors of checks that a build would run, and of functions of checks that no unit runs."""
    errs, made, run, asked = [], {}, set(), []
    for d, dirs, files in os.walk(os.path.join(root, "LeanTests")):
        dirs.sort()
        for fn in sorted(files):
            if not fn.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(d, fn), root)
            text = read(root, rel)
            if rel not in RUN_CMD and re.search(r"^run_cmd\b", text, re.M):
                errs.append(f"{rel}: a `run_cmd` runs in each build of the module: give the checks a unit "
                            "with `LeanTests.Support.inHeader` (LeanTests/Support/Header.lean) and a line in "
                            f"{STUB}")
            names = re.findall(r"^def ([\w.']+) \(env : (?:Lean\.)?Environment\) :\s+IO \(Array String\)",
                               text, re.M)
            for n in names:
                made[(rel, n)] = True
            asked += [(rel, u) for u in re.findall(
                r"^def ([\w.']+) \([^)]*Check\) : IO Unit :=\s+(?:LeanTests\.Support\.)?inHeader\b",
                text, re.M)]
            here = re.findall(r"\binHeader\s+check\s+\"[^\"]*\"\s+([\w.']+)", text)
            run |= {(rel, n) for n in here if n in names}
            # (a function of another module, which this one imports)
            others = {n for n in here if n not in names}
            for m in re.findall(r"^import (LeanTests[\w.]*)", text, re.M):
                run |= {(m.replace(".", "/") + ".lean", n) for n in others}
    for rel, n in made:
        if (rel, n) not in run:
            errs.append(f"{rel}: no unit runs `{n}` (LeanTests.Support.inHeader)")
    # each unit made with `inHeader` has its line
    lines = {unit_name(l) for l in parse_stub(read(root, STUB) or "")[1]}
    full = {(m.replace(".", "/") + ".lean", n.split(".")[-1]): n for n, m in decls(root).items()}
    for rel, u in asked:
        if full.get((rel, u.split(".")[-1])) not in lines:
            errs.append(f"{rel}: the unit `{u}` has no line in {STUB}, so nothing runs it")
    return errs


def write_stub(root):
    """Rewrite the stub registry's imports (sorted) and drop exact duplicate unit lines."""
    text = read(root, STUB)
    _, units, _ = parse_stub(text)
    kept, seen = [], set()
    for line in units:
        code = line.split("  --")[0].strip()
        if code in seen and unit_name(line) is not None:
            continue
        seen.add(code)
        kept.append(line)
    imports, errs = stub_imports(root, kept)
    for e in errs:
        print(e, file=sys.stderr)
    new = render_stub(imports, kept)
    if new != text:
        with open(os.path.join(root, STUB), "w", encoding="utf-8") as f:
            f.write(new)
        print(f"gen-registry: wrote {STUB}")
    return 1 if errs else 0


def list_lines(text):
    """The non-comment, non-blank lines of a list file, stripped."""
    return [l.strip() for l in text.split("\n") if l.strip() and not l.lstrip().startswith("#")]


def check_flows(root):
    """Errors of the two default flow lists."""
    errs = []
    for lst, script, arm in [("tests/gui/smoke-flows.list", "scripts/gui-smoke.sh", r"^{}\)"),
                             ("tests/gui/app-flows.list", "tests/gui/app-flows.sh",
                              r"^    (?:[a-z0-9_-]+\|)*{}(?:\|[a-z0-9_-]+)*\)")]:
        text, src = read(root, lst), read(root, script)
        if text is None or src is None:
            errs.append(f"{lst}: missing, or {script} missing")
            continue
        seen = set()
        for name in list_lines(text):
            if name in seen:
                errs.append(f"{lst}: the flow `{name}` is listed twice")
            seen.add(name)
            if not re.search(arm.format(re.escape(name)), src, re.M):
                errs.append(f"{lst}: the flow `{name}` has no arm in {script}")
    return errs


def keyed(root, rel, key, rows=None):
    """Errors when a key of table `rel` appears twice; `rows` picks the table's lines."""
    text = read(root, rel)
    if text is None:
        return [f"{rel}: missing"]
    lines = rows(text) if rows else [l for l in text.split("\n")
                                     if l.strip() and not l.startswith("#")]
    seen, errs = {}, []
    for l in lines:
        k = key(l)
        if k is None:
            continue
        if k in seen:
            errs.append(f"{rel}: the key {k!r} appears twice (a union merge kept two versions, or "
                        "two branches added it): keep one")
        seen[k] = True
    return errs


def ledger_rows(text):
    """The rows of `docs/PURITY.md`'s ledger table."""
    m = re.search(r"<!-- ledger:begin -->(.*?)<!-- ledger:end -->", text, re.S)
    return [l for l in (m.group(1) if m else "").split("\n") if l.startswith("| `")]


def table_rows(text):
    """The body rows of every Markdown table in `text` (header and separator lines left out)."""
    lines = text.split("\n")
    out = []
    for i, l in enumerate(lines):
        if not l.startswith("|") or re.match(r"^\|[-:| ]+\|$", l):
            continue
        if i + 1 < len(lines) and re.match(r"^\|[-:| ]+\|$", lines[i + 1]):
            continue
        out.append(l)
    return out


def check_all(root):
    """Every error of every list."""
    errs = check_stub(root) + check_elaborated(root) + check_flows(root)
    errs += keyed(root, "manual/coverage.tsv", lambda l: tuple(l.split("\t")[:2]))
    for rel in ["tests/digests/hit-digests.txt", "tests/digests/screen-digests.txt"]:
        errs += keyed(root, rel, lambda l: l.split()[0])
    # a frame digest's key is its scene, view and surface: every field but the digest
    errs += keyed(root, "tests/digests/frame-digests.txt", lambda l: " ".join(l.split()[:-1]))
    errs += keyed(root, "docs/PURITY.md", lambda l: l.split("|")[1].strip(), ledger_rows)
    for rel in ["scripts/brand-allow.txt", "manual/api-allow.txt"]:
        errs += keyed(root, rel, lambda l: l.strip())
    for rel in ["docs/FEATURES.md"]:
        errs += keyed(root, rel, lambda l: l, table_rows)
    return errs


# where the self-test puts each side's arm in its copy of scripts/gui-smoke.sh
# (A: before the last arm; B: after the `case` line of `flow`)
FLOW_ARM_ANCHORS = {"A": ("*) echo \"gui-smoke: no flow $1 (--list names them)\"; exit 2 ;;", 0),
                    "B": ("case \"$1\" in", 1)}

UNION_FILES = [STUB, "tests/gui/smoke-flows.list", "tests/gui/app-flows.list",
               "manual/coverage.tsv", "tests/digests/hit-digests.txt", "tests/digests/frame-digests.txt",
               "tests/digests/screen-digests.txt", "docs/PURITY.md", "scripts/brand-allow.txt",
               "manual/api-allow.txt", "docs/FEATURES.md"]


def check_attributes(root):
    """Errors when a union-merged list has no `merge=union` rule in `.gitattributes`."""
    text = read(root, ".gitattributes") or ""
    rules = {l.split()[0] for l in text.split("\n") if "merge=union" in l and l.split()}
    return [f".gitattributes: no merge=union rule for {f}" for f in UNION_FILES if f not in rules]


def git(cwd, *args, ok=True):
    """Run git in `cwd` with a fixed identity; the completed process."""
    p = subprocess.run(["git", "-c", "user.name=selftest", "-c", "user.email=selftest@invalid",
                        "-c", "commit.gpgsign=false", *args], cwd=cwd, capture_output=True,
                       text=True)
    if ok and p.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {p.stdout}{p.stderr}")
    return p


def append(path, line, before=None):
    """Add `line` to the file at `path`: at the end, or at `before = (text, k)`: `k` lines after the
    first line equal to `text`."""
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    if before is None:
        if lines and lines[-1] == "":
            lines.insert(len(lines) - 1, line)
        else:
            lines.append(line)
    else:
        lines.insert(lines.index(before[0]) + before[1], line)
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def selftest():
    """Two scratch branches each append to every list; the merge is clean and the check passes;
    two different edits of one key merge cleanly and are then reported."""
    tmp = tempfile.mkdtemp(prefix="gen-registry-")
    try:
        for rel in UNION_FILES + [".gitattributes", "scripts/gui-smoke.sh", "tests/gui/app-flows.sh"]:
            os.makedirs(os.path.join(tmp, os.path.dirname(rel)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, rel), os.path.join(tmp, rel))
        shutil.copytree(os.path.join(ROOT, "LeanTests"), os.path.join(tmp, "LeanTests"),
                        dirs_exist_ok=True, ignore=shutil.ignore_patterns(".*"))
        errs = check_all(tmp) + check_attributes(tmp)
        assert not errs, f"the copied tree fails before any change: {errs}"
        git(tmp, "init", "-q", "-b", "base")
        git(tmp, "add", "-A")
        git(tmp, "commit", "-q", "-m", "base")
        end_marker = "\nend LeanTests.StubUnits\n"
        stub_text = read(tmp, STUB)
        last_unit = stub_text[:stub_text.index(end_marker)].rstrip("\n").split("\n")[-1]
        for side in ["A", "B"]:
            git(tmp, "checkout", "-q", "-b", f"side{side}", "base")
            with open(os.path.join(tmp, f"LeanTests/Self{side}.lean"), "w") as f:
                f.write(f"namespace Self{side}\n\ndef run (ck : Check) : IO Unit := pure ()\n\n"
                        f"end Self{side}\n")
            stub = os.path.join(tmp, STUB)
            text = read(tmp, STUB)
            text = text.replace(last_unit + "\n", last_unit + f"\n  Self{side}.run ck\n", 1)
            with open(stub, "w") as f:
                f.write(text)
            assert write_stub(tmp) == 0
            # a flow and its arm in the script copy
            append(os.path.join(tmp, "tests/gui/smoke-flows.list"), f"self_{side}")
            # (the arms are code: a new flow's arm goes beside a related flow, not at one end)
            append(os.path.join(tmp, "scripts/gui-smoke.sh"), f"self_{side}) ;;",
                   before=FLOW_ARM_ANCHORS[side])
            append(os.path.join(tmp, "manual/coverage.tsv"), f"command\tselfTest{side}\tsome-tag")
            append(os.path.join(tmp, "tests/digests/hit-digests.txt"), f"self-{side} 0123456789abcdef 1")
            append(os.path.join(tmp, "docs/FEATURES.md"),
                   f"| `self{side}` | Self | `Unit: self` | none | none | none | none |")
            text = read(tmp, "docs/PURITY.md")
            text = text.replace("<!-- ledger:end -->",
                                f"| `self/{side}.py` | code | G | p | w | l | f |\n"
                                "<!-- ledger:end -->", 1)
            with open(os.path.join(tmp, "docs/PURITY.md"), "w") as f:
                f.write(text)
            git(tmp, "add", "-A")
            git(tmp, "commit", "-q", "-m", f"side {side}")
        p = git(tmp, "merge", "-q", "--no-edit", "sideA", ok=False)
        assert p.returncode == 0, f"the merge of two appends conflicted: {p.stdout}{p.stderr}"
        st = git(tmp, "status", "--porcelain").stdout
        assert st == "", f"the merge left changes: {st}"
        errs = check_all(tmp)
        assert not errs, f"the merged tree fails the check: {errs}"
        stub = read(tmp, STUB)
        assert "SelfA.run ck" in stub and "SelfB.run ck" in stub, "a side's unit was lost"
        assert "import LeanTests.SelfA" in stub and "import LeanTests.SelfB" in stub
        # two different edits of one key: clean merge, then the check names the key
        for side in ["C", "D"]:
            git(tmp, "checkout", "-q", "-b", f"side{side}", "sideB")
            path = os.path.join(tmp, "tests/digests/hit-digests.txt")
            text = read(tmp, "tests/digests/hit-digests.txt")
            text = text.replace("self-A 0123456789abcdef 1", f"self-A {side * 16} 1")
            with open(path, "w") as f:
                f.write(text)
            git(tmp, "commit", "-q", "-am", f"side {side}")
        p = git(tmp, "merge", "-q", "--no-edit", "sideC", ok=False)
        assert p.returncode == 0, f"a union merge conflicted: {p.stdout}{p.stderr}"
        errs = check_all(tmp)
        assert any("'self-A' appears twice" in e for e in errs), \
            f"two versions of one key were not reported: {errs}"
        # checks that a build runs, and checks that nothing runs
        path = os.path.join(tmp, "LeanTests/SelfE.lean")
        with open(path, "w") as f:
            f.write("def lost (env : Environment) : IO (Array String) := return #[]\n\n"
                    "run_cmd do\n  let bad ← lost (← getEnv)\n\n"
                    "def kept (env : Environment) : IO (Array String) := return #[]\n\n"
                    "def alone (check : Check) : IO Unit :=\n  inHeader check \"kept\" kept\n")
        errs = check_elaborated(tmp)
        assert len(errs) == 3 and "run_cmd" in errs[0] and "no unit runs `lost`" in errs[1] and \
            "`alone` has no line" in errs[2], \
            f"checks in a build, or without a unit, were not reported: {errs}"
        print("gen-registry selftest: PASS (two appends to every list merged without a conflict "
              "and passed the check; two edits of one key were reported)")
        return 0
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    """Run the command named on the command line; the exit status."""
    args = sys.argv[1:]
    if args == ["--selftest"]:
        return selftest()
    if args == ["--check"]:
        errs = check_all(ROOT) + check_attributes(ROOT)
        for e in errs:
            print(f"gen-registry: {e}", file=sys.stderr)
        if errs:
            return 1
        print("gen-registry: PASS")
        return 0
    if args:
        print(__doc__, file=sys.stderr)
        return 2
    return write_stub(ROOT)


if __name__ == "__main__":
    sys.exit(main())
