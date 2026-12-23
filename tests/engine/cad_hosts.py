#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Exercise the private compiler, Lake and both worker programs on an ordinary local project.

Run with python3 -I tests/engine/cad_hosts.py from a build of the engine, hooks, shared engine,
runtime launcher and cad-entry. Add --only NAME to run one of the groups of INPUT_GROUPS alone, on a
private prefix of its own. After the builder verifies the test application and terminal
links, pass --installed APP TERMINAL_EXECUTABLE to use their files. The installed mode skips
the development-only staging failures and tests requiring the unbundled hook program.
No package download, installation or change to a toolchain.
"""

from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import home_isolate
import crashpad_off

BUILD = ROOT / ".lake/build"
# Each engine with the runtime of its worker: no worker, one that interprets the library, and one that loads
# its compiled code.
ENGINES = (("embedded", "builtin"), ("supervised", "builtin"), ("supervised", "shared"))
BASE = "import CadView\nopen LeanKernel Solid\n"
BLOCK = "#cad block (vec 0 0 0) (vec 2 3 {})\n"
DOC = BASE + BLOCK.format(4)
ENUM = BASE + """inductive Shade where
  | red | green | blue
  deriving DecidableEq, BEq, Ord

def height : Rat :=
  if Shade.red = Shade.green then 1
  else if Shade.green == Shade.blue then 2
  else if compare Shade.red Shade.blue == .lt then Shade.blue.ctorIdx + 6 else 3

#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat height))
"""
HEIGHT = BLOCK.format("(Surd.ofRat (height : Rat))")
PROJECT = BASE.replace("open", "import Dimensions\nopen") + HEIGHT
# Wrapper picks a literal from a module that no Lake job builds. Alias has a macro that expands to the
# measurement command, so a file that uses it does not mention the command.
WRAPPER = """import {}
def builtHeight : Nat := by
  first
  | guard_expr height =~ 4
    exact 4
  | exact 5
"""
ALIAS = BASE + 'macro "#part" h:term : command => `(' + BLOCK.format("(Surd.ofRat ($h : Rat))").rstrip() + ")\n"
USE = "import Wrapper\nimport Alias\n#part builtHeight\n"


def attempt(cwd, *args, env=None, stdin=None):
    """Run a command and collect both streams, with any exit status."""
    return subprocess.run(args, cwd=cwd, text=True, input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env=dict(os.environ, **(env or {})), timeout=180)


def capture(cwd, *args, env=None, status=0):
    """Collect diagnostic text and require the original exit status."""
    result = attempt(cwd, *args, env=env)
    if result.returncode != status:
        raise RuntimeError(f"{args}: exit {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result


def run(cwd, *args, env=None, status=0):
    """Require the exit status and separate the JSON stream of setup-file."""
    result = capture(cwd, *args, env=env, status=status)
    return result.stdout if "setup-file" in args else result.stdout + result.stderr


def exact(text, height=4):
    """Require both exact numbers, once each, with the edited dimensions."""
    for part, number in (("volume", 6 * height), ("area", 12 + 10 * height)):
        if text.count(f"{part} {number}, exact, not proved") != 1:
            raise AssertionError(text)


def approx(text):
    """An ordinary result needs both the weaker mark and the reason."""
    if "could not confirm the origin" not in text or ", approximate" not in text or "exact, not proved" in text:
        raise AssertionError(text)


def compilation(text):
    """A log may outlive its inputs, even if another tool prints only the value."""
    for item in ("volume ", "area ", "boundary "):
        rows = [line for line in text.splitlines() if item in line and not line.startswith("Guaranteed: ")]
        assert len(rows) == 1 and rows[0].endswith("(at compilation)"), text
    assert "Stock Lake with --old can show it after inputs change." in text, text


def snapshot(build):
    """Detect changes to files or folders, including writes of identical bytes."""
    return {p: (p.stat().st_mode, p.stat().st_mtime_ns, hashlib.sha256(p.read_bytes()).digest() if p.is_file() else None)
            for p in build.rglob("*")}


def prepare(work, build, tc):
    """Exercise failures in the development mirror before and during copying."""
    cmd = [build / "MacOS/cad-entry", "--prepare"]
    target = work / "new prefix"
    marker = work / "marker"
    marker.write_text("unchanged")
    run(work, *cmd, work, tc, status=1)
    assert marker.read_text() == "unchanged"
    inventory = build / "Resources/cad-inventory.json"
    original = inventory.read_bytes()
    stale = json.loads(original)
    stale["measure"][0] += 1
    inventory.write_text(json.dumps(stale))
    failure = run(work, *cmd, target, tc, status=1)
    assert "differ from the compiled records" in failure and not target.exists(), failure
    inventory.write_bytes(original)
    notice = build / "Resources/licenses/Lean-4-Apache-2.0.txt"
    notice.rename(work / "held")
    run(work, *cmd, target, tc, status=1)
    assert not target.exists()
    (work / "held").rename(notice)
    print("PASS existing destination, stale records and incomplete copy cleanup", flush=True)


def check_copy(build, stage, tc):
    """Compare the prefix to the installed records independently of its preparer."""
    res = build / "Resources"
    doc = json.loads((res / "cad-inventory.json").read_text())
    expected = {stage / "bin" / n: build / "MacOS/cad-entry" for n in ("lean", "lake")}
    expected[stage / "cad-compiler/bin/lean"] = tc / "bin/lean"
    for name in ("LICENSE", "LICENSES"):
        expected[stage / "cad-compiler" / name] = tc / name
    notice = "Lake-adaptations.txt"
    assert (stage / "licenses" / notice).read_bytes() == (ROOT / "vendor/licenses" / notice).read_bytes()
    assert f"(licenses/{notice})" in (ROOT / "manual/Manual/Licences.lean").read_text()
    assert f"`{notice}`" in (ROOT / "vendor/licenses/README.md").read_text()
    for path in (stage / "licenses").iterdir():
        expected[path] = res / "licenses" / path.name
    for path, original in expected.items():
        assert path.is_file() and not path.is_symlink() and path.read_bytes() == original.read_bytes(), path
    for name, (size, digest) in doc["files"]:
        if name.startswith(("lean-libs/", "lib/", "bin/")):
            path = stage / name.replace("lib/", "plugins/", 1)
            assert not path.is_symlink() and path.stat().st_size == size, path
            assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, path
    assert (stage / "toolchain").resolve() == tc.resolve()
    assert stage.stat().st_mode & 0o777 == 0o700
    print("PASS private compiler, aliases, plugins, libraries and notices match source records", flush=True)


def owner_loss(work, stage):
    """A short-lived parent exits with the request pipe still open partway through a frame."""
    code = """
import os, subprocess, sys
child = subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, env={"LEAN_NUM_THREADS": "4"})
print(child.pid, flush=True)
child.stdin.write(b'000')
child.stdin.flush()
os._exit(0)
"""
    out = run(work, sys.executable, "-I", "-c", code, stage / "bin/cad-measure")
    # The parent did not close the writer. EOF on our pipe also requires the grandchild
    # to close both inherited streams. Check the PID independently after it exits.
    pid = int(out.strip())
    for _ in range(100):
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            print("PASS real helper exit on loss of the parent process", flush=True)
            return
        time.sleep(0.02)
    raise AssertionError(f"orphaned helper {pid}")


def aliases(work, stage, tc):
    """Check both names and ordinary CLI behavior, including loss of CAD support."""
    lean, lake = stage / "bin/lean", stage / "bin/lake"
    stock = tc / "bin/lean"
    plain = work / "Args.lean"
    plain.write_text("def main (args : List String) : IO Unit := do\n  IO.println (← IO.currentDir)\n  IO.println args\n")
    for args in (["--print-prefix"], ["--run", plain, "--setup", "two words", "-D"], ["--help"]):
        assert run(work, lean, *args) == run(work, stock, *args)
    plain.write_text("#check undeclaredName\n")
    assert run(work, lean, plain, status=1) == run(work, stock, plain, status=1)
    plain.write_text(DOC)
    alias = work / "alias"
    alias.symlink_to(lean)
    exact(run(work, alias, plain))
    alias.unlink()
    alias.symlink_to(lake)
    assert run(work, alias, "--version") == run(work, tc / "bin/lake", "--version")
    record = stage / "launcher.sha256"
    saved = record.read_bytes()
    record.write_bytes(b"0" * 64)
    for entry in (lean, lake):
        assert "unverified alias" in run(work, entry, "--version", status=1)
    record.write_bytes(saved)
    link = stage / "include"
    target = os.readlink(link)
    link.unlink()
    link.symlink_to(tc / "lib")
    assert "unverified compiler link" in run(work, lean, "--version", status=1)
    link.unlink()
    link.symlink_to(target)
    for item in ("plugins/libcadview_CadView.dylib", "cad-compiler/bin/lean", "cad-compiler/launch"):
        path = stage / item
        path.rename(work / "held")
        approx(run(work, lean, plain))
        (work / "held").rename(path)
    args = ["--incr-load=absent", plain]
    assert run(work, lean, *args, status=1) == run(work, stock, *args, status=1)
    other = work / "Other.lean"
    other.write_text(BASE + BLOCK.format(5))
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(run, work, lean, file) for file in [plain, other]]
        exact(jobs[0].result())
        exact(jobs[1].result(), 5)
    assert not list((stage / "cad-compiler/launch").iterdir())
    print("PASS aliases, CLI, partial CAD, snapshots, simultaneous compilers and cleanup", flush=True)


def lifetime(work, stage):
    """Bounded synthetic pipe failures followed by a real calculation in the same slot."""
    root = work / "pipes"
    root.mkdir()
    (root / "scratch").mkdir()
    (root / "measure").symlink_to(stage / "bin/cad-measure")
    for name, command in (("blocked", "/bin/cat"), ("cancel", "/bin/cat"),
                          ("large", "/usr/bin/yes"), ("stderr", "/usr/bin/yes >&2")):
        file = root / name
        file.write_text(f'#!/bin/sh\necho $$ >"../../{name}.pid"\nexec {command}\n')
        file.chmod(0o500)
    test = ROOT / "tests/engine/MeasureLifetime.lean"
    out = run(work, stage / "bin/lean", test, env={"IDEIL_TEST_PIPE_DIR": str(root)})
    assert "CAD lifetime controls passed" in out, out
    markers = list(root.glob("*.pid"))
    assert len(markers) == 4
    for marker in markers:
        pid = int(marker.read_text())
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            continue
        raise AssertionError(f"{marker} child {pid} not reaped")
    print("PASS blocked pipes, output limits, cancellation, publication, reaping and slot reuse", flush=True)


def profiles(work, stage):
    """Compare direct and Lake-driven commands over the same text and data-only controls."""
    lean, lake = stage / "bin/lean", stage / "bin/lake"
    with (work / "lakefile.toml").open("a") as file:
        for name in ("Angles", "Denied", "Controls"):
            file.write(f'[[lean_lib]]\nname = "{name}"\n')
    clip = "#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees {0}).2) (degrees {0}).1 0) 0\n"
    angles = BASE + BLOCK.format(4) + "set_option cad.timeout 0 in\n" + BLOCK.format(4)
    angles += "#cad (Except.ok (block (vec 0 0 0) (vec 2 3 5)) : Res Solid)\n" + clip.format(20) + clip.format(90)
    (work / "Angles.lean").write_text(angles + ENUM.removeprefix(BASE))
    (work / "Denied.lean").write_text(BASE + "#cad block (vec 0 0 0) (vec 3 2 1) ∪ ball (vec 0 0 0) 0\n")
    shutil.copy(ROOT / "tests/fixtures/cad/MeasureControls.lean", work / "Controls.lean")
    for name in ("Angles", "Controls", "Denied"):
        file = name + ".lean"
        setup = work / f"{name}.json"
        setup.write_text(run(work, lake, "setup-file", file))
        commands = [[lean, file], [lean, "--setup", setup, file], [lake, "env", "lean", file], [lake, "build", name]]
        if name != "Denied":
            commands.append(commands[-1])
        for i, command in enumerate(commands):
            out = run(work, *command, status=int(name == "Denied"))
            if i == 4:
                assert "Replayed " + name in out, out
            if name == "Angles":
                assert out.count("volume 24, exact, not proved") == 2, out
                exact(out, 5)
                exact(out, 8)
                assert "volume 1, exact, not proved" in out and "marks the angle 20" in out, out
                assert re.search(r"volume 0\.18198\d+ ± 0\.0\d+, guaranteed, for a recipe marked rounded( \(at compilation\))?\n", out), out
                assert "has not finished" not in out, out
            elif name == "Controls":
                assert "CAD measurement controls passed" in out, out
            else:
                assert "leancad refused this part" in out and "exact, not proved" not in out, out
    print("PASS both result types, angles, refusals and data mismatches across compiler, setup and Lake", flush=True)


def lake_options(work, stage, tc):
    """Locate the actual compiler even when Lake supplies its own bin directory first."""
    # Check even undocumented commands and aliases. A new dispatch or option
    # handler needs a decision on build access and argument consumption.
    main = (tc / "src/lean/lake/Lake/CLI/Main.lean").read_text()
    table = main.split("def lakeCli :", 1)[1].split("| cmd", 1)[0]
    commands = re.findall(r'"([\w-]+)"', table)
    assert commands == ("new init build check-build query query-kind update upgrade resolve-deps "
                        "pack unpack upload cache setup-file test check-test lint check-lint clean "
                        "shake comparator check script scripts run serve env exe exec samply lean "
                        "translate-config reservoir-config version-tags self-check help").split(), commands
    grammar = main.split("def lakeShortOption :", 1)[1].split("/-! ## Actions", 1)[0]
    assert hashlib.sha256(grammar.encode()).hexdigest() == "bc4cfecc8ab2ca86b48b50e7752dfa762d252a1b0fea300bb37f6b93b89a68b0"
    for path, digest in (
        ("CLI/Main", "318d2dc0d75dc1fdf07f392defc9a4768b97db2fc5588729fa5af39f9937c173"),
        ("CLI/Serve", "013ee743584ca9d0f19ce886aa795cdb93f59e3c389965667626d09912e0d600"),
        ("Build/Module", "5bdf258922fb5b630e7342f0b67add3093219a8ab7b42f1b52d971a0ecfa25fc"),
    ):
        assert hashlib.sha256((tc / f"src/lean/lake/Lake/{path}.lean").read_bytes()).hexdigest() == digest
    lake = stage / "bin/lake"
    alternate = {"PATH": f"{tc}/bin:/usr/bin:/bin:/usr/sbin:/sbin"}
    probe = work / "Route.lean"
    probe.write_text(DOC + "def main (args : List String) : IO Unit := do\n"
                     "  IO.println (← IO.appPath)\n  IO.println args\n")
    forward = ["--run", probe, "env", "lean", "--dir", "two words", "--", "-K"]
    for before, after in (
        (["--dir", "."], []), (["--file", "lakefile.toml"], []),
        (["--log-level", "info"], []), (["--fail-level", "warning"], []),
        (["--dir=.", "--file lakefile.toml"], ["--log-level=info"]),
        (["-d.", "-flakefile.toml"], ["-K", "env"]),
        (["-d=.", "-f lakefile.toml"], ["-Koption=env"]),
        (["-v-d", ".", "-K=lean"], ["-H", "-R"]),
        (["--rev", "env", "--max-revs", "4", "--package", "env",
          "--toolchain", "lean", "--platform", "env", "--service", "lean",
          "--scope", "env", "--repo", "env/lean"], []),
        (["--packages", "lake-manifest.json", "--only", "env", "--add-downstream", "env",
          "--linters", "env", "--lint-only", "lean", "--checks", "env"],
         ["--config", "env", "--from-export", "lean", "--solution-from-export", "env",
          "--challenge-from-export", "lean"]),
        (["", "-o", "env", "--add-public-downstream", "lean"], ["", "--no-ansi"]),
    ):
        out = run(work, lake, *before, "env", *after, "lean", *forward, env=alternate)
        assert str(stage.resolve() / "cad-compiler/bin/lean") in out.splitlines(), out
        assert "[env, lean, --dir, two words, --, -K]" in out.splitlines(), out
        exact(out)
    assert run(work, lake, "env", "/bin/echo", "env", "lean", "--old", env=alternate).strip() == "env lean --old"
    assert "lake env [<cmd>]" in run(work, lake, "help", "env", env=alternate)
    print("PASS Lake option values, joining, grouping, actual compiler, CAD and forwarded arguments", flush=True)


def shadow_cad(stage, modules, package="cadview", root="CadView"):
    """Put a copy of the verified modules at the project's own import origin."""
    for item in (root + ".olean", root):
        original = stage / "lean-libs" / package / item
        if original.is_dir():
            shutil.copytree(original, modules / item)
        else:
            shutil.copyfile(original, modules / item)


def lake_replay(work, stage):
    """Require a fresh startup across either change of module origin or setup contents."""
    lake = stage / "bin/lake"
    modules = work / ".lake/build/lib/lean"
    source = (work / "Sample.lean").read_bytes()
    shadow_cad(stage, modules)
    for argv in (("env", "lean", "Sample.lean"), ("build", "--old", "Sample"), ("build", "Sample")):
        out = run(work, lake, *argv)
        approx(out)
        assert "volume about 24.000000, approximate" in out and "area about 52.000000, approximate" in out, out
    for item in ("CadView.olean", "CadView"):
        (modules / item).rename(work / item)
    exact(run(work, lake, "env", "lean", "Sample.lean"))
    for expected in ("Built Sample", "Replayed Sample"):
        out = run(work, lake, "build", "Sample")
        exact(out)
        assert expected in out, out
    setup = work / ".lake/build/ir/Sample.setup.json"
    options = json.loads(setup.read_text())
    options["importArts"]["CadView"] = [[str(work / "CadView.olean")]]
    setup.write_text(json.dumps(options))
    approx(run(work, stage / "bin/lean", "--setup", setup, "Sample.lean"))
    out = run(work, lake, "build", "Sample")
    assert "Built Sample" in out and "CadView" not in json.loads(setup.read_text())["importArts"], out
    exact(out)
    replay = run(work, lake, "--dir", ".", "build", "Sample", "--file", "lakefile.toml", "--no-build")
    assert "Replayed Sample" in replay, replay
    exact(replay)
    assert source == (work / "Sample.lean").read_bytes()
    assert not list((stage / "cad-compiler").glob("active-*"))
    print("PASS unchanged client across both root transitions and a changed setup", flush=True)


def query_replay(work, stage):
    """A trailing timestamp request must not revive either of two obsolete results."""
    project = work / "query"
    project.mkdir()
    shutil.copy(ROOT / "lean-toolchain", project)
    (project / "lakefile.toml").write_text('name = "query"\n[[lean_lib]]\nname = "Client"\n')
    client = project / "Client.lean"
    source = BASE + BLOCK.format(6)
    client.write_text(source)
    lake = stage / "bin/lake"
    exact(run(project, lake, "build", "Client"), 6)
    modules = project / ".lake/build/lib/lean"
    for root, package in (("CadView", "cadview"), ("LeanKernel", "leancad")):
        for target in ("Client", "+Client:olean"):
            for item in (root, root + ".olean"):
                original = stage / "lean-libs" / package / item
                if original.is_dir():
                    shutil.copytree(original, modules / item)
                else:
                    shutil.copyfile(original, modules / item)
            for argv in (("env", "lean", client), ("query-kind", target, "--old")):
                out = run(project, lake, *argv)
                approx(out)
                assert "volume about 36.000000, approximate" in out and "area about 72.000000, approximate" in out, out
                assert "Replayed Client" not in out, out
            for item in (root, root + ".olean"):
                (modules / item).rename(project / (item + target))
            exact(run(project, lake, "env", "lean", client), 6)
            out = run(work, lake, "query-kind", target, "--dir", "query", "--old")
            exact(out, 6)
            assert "Replayed Client" not in out, out
            out = run(work, lake, "-dquery", "--no-build", "query-kind", "--old", target)
            exact(out, 6)
            assert "Replayed Client" in out, out
    assert client.read_text() == source
    print("PASS both query-kind targets and both changes of each protected root", flush=True)


def lake_programs(work, stage, tc, terminal):
    """Compare ordinary library and executable traces with the pinned Lake."""
    for suffix, config in (
        ("toml", 'name = "plain"\ntestDriver = "hello"\nlintDriver = "hello"\n'
         '[leanOptions]\nautoImplicit = false\n'
         '[[lean_lib]]\nname = "Plain"\n'
         '[[lean_exe]]\nname = "hello"\nroot = "Demo"\n'),
        ("lean", 'import Lake\nopen Lake DSL\npackage plain where\n'
         '  testDriver := "hello"\n  lintDriver := "hello"\n'
         '  leanOptions := #[⟨`autoImplicit, false⟩]\nlean_lib Plain\n'
         'lean_exe hello where\n  root := `Demo\n'),
    ):
        for dist, prefix in (("stock", tc), ("private", stage)):
            lake = prefix / "bin/lake"
            project = work / f"{dist}-{suffix}"
            project.mkdir()
            shutil.copy(ROOT / "lean-toolchain", project)
            (project / f"lakefile.{suffix}").write_text(config)
            lib = project / "Plain.lean"
            lib.write_text('/- Example /- #cad -/ #cad -/\n'
                           'def sampleCommand := "#cad" -- #cad\n'
                           'def message := "hello"\n')
            (project / "Demo.lean").write_text(
                'import Plain\ndef main (args : List String) : IO UInt32 := do\n'
                '  if args == ["inspect"] then\n'
                '    for var in ["LEAN_SYSROOT", "LEAN", "LAKE", "LEAN_GITHASH"] do\n'
                '      IO.println (var ++ "=" ++ (← IO.getEnv var).getD "")\n'
                '    for cmd in ["lake", (← IO.getEnv "LAKE").getD ""] do\n'
                '      let r ← IO.Process.output { cmd, args := #["--no-build", "build", "Plain"] }\n'
                '      if r.exitCode != 0 then IO.eprintln r.stderr; return r.exitCode\n'
                '      IO.println ("nested=" ++ cmd)\n'
                '  IO.println (message ++ toString args)\n'
                '  return if args.contains "fail" then 7 else 0\n')
            run(project, lake, "build", "+Plain:ltar")
            run(project, lake, "build", "Plain")
            run(project, lake, "build", "Plain", "--no-build")
            run(project, lake, "build", "hello")
            build = project / ".lake/build"
            files = [build / rel for rel in ("lib/lean/Plain.olean", "lib/lean/Demo.olean",
                                              "ir/Demo.c.o.export", "bin/hello")]
            times = [f.stat().st_mtime_ns for f in files]
            check = project / "Check.lean"
            check.write_text("import Plain\ntheorem checkList (xs : List α) : xs.length = xs.length := rfl\n")
            for tool in (lake, (stage if prefix == tc else tc) / "bin/lake"):
                for target, kind in (("Plain", "unit"), ("hello", "filepath"), ("+Plain:olean", "filepath")):
                    out = run(project, tool, "--no-build", "query-kind", target, "--old")
                    assert kind in out.lower(), out
                    run(work, tool, "query-kind", target, "-d", project, "--no-build")
                run(project, tool, "build", "hello", "--no-build")
                setup = json.loads(run(project, tool, "--no-build", "setup-file", check))
                assert setup["options"]["autoImplicit"] is False, setup
                out = run(project, tool, "--no-build", "lean", check, status=1)
                assert "Unknown identifier" in out and "α" in out, out
            for mode in ("embedded", "supervised"):
                out = run(project, terminal / "ideil-engine", "--engine", mode, "--timeout", "60000",
                          "--diags", check)
                assert "project:" not in out and "Unknown identifier" in out and "α" in out, out
            assert times == [f.stat().st_mtime_ns for f in files]
            digest = run(project, tc / "bin/lake", "env", "/usr/bin/printenv", "LEAN_GITHASH").strip()
            for route in (["env", files[-1]], ["--no-build", "exe", "hello"],
                          ["--no-build", "test", "--"], ["--no-build", "lint", "--"]):
                lines = run(project, lake, *route, "inspect").splitlines()
                compiler = tc if route[0] == "env" else prefix
                for expected in (f"LEAN_SYSROOT={tc}", f"LEAN={compiler}/bin/lean",
                                 f"LAKE={tc}/bin/lake", f"LEAN_GITHASH={digest}",
                                 "nested=lake", f"nested={tc}/bin/lake", "hello[inspect]"):
                    assert expected in lines, (route, expected, lines)
            assert (tc / 'bin/leantar').is_file() and (tc / 'src/lean').is_dir()
            args = ["--old", "--dir", "two words", "--", "", "-K"]
            for command in ("exe", "exec"):
                for flags in (["--no-build"], [], ["--old", "--no-build"]):
                    out = run(project, lake, *flags, command, "hello", *args)
                    assert "hello[--old, --dir, two words, --, , -K]" in out.splitlines(), out
                run(project, lake, command, "--no-build", "hello", "fail", status=7)
                run(project, lake, "build", "--no-build", "hello")
                assert times == [f.stat().st_mtime_ns for f in files]
            for command in ("test", "lint"):
                out = run(project, lake, "--no-build", command, "--", *args)
                assert "hello[--old, --dir, two words, --, , -K]" in out.splitlines(), out
            run(project, lake, "--no-build", "query", "hello")
            run(project, lake, "--no-build", "setup-file", "Demo.lean")
            run(project, lake, "--no-build", "lean", "Demo.lean")
            run(project, lake, "--no-build", "build", "hello")
            assert times == [f.stat().st_mtime_ns for f in files]
            lib.write_text("def message := \"changed\"\n")
            for args in (["exe", "hello"], ["build", "Plain"], ["build", "Plain"],
                         ["query-kind", "Plain"]):
                run(project, lake, "--no-build", *args, status=3)
                clean_startups(stage)
            out = run(project, lake, "exec", "hello", "ok")
            assert "changed[ok]" in out.splitlines(), out
            run(project, lake, "--no-build", "build", "hello")
            if dist == "private":
                mixed_project(project, suffix, lake, terminal)
    print("PASS Lake library, exe, exec, arguments, exit, replay and edits in TOML and Lean", flush=True)


def mixed_project(project, suffix, lake, terminal):
    """A command in another file must not change settings or make obsolete imports usable."""
    config = project / f"lakefile.{suffix}"
    declaration = '\n[[lean_lib]]\nname = "Design"\n' if suffix == "toml" else '\nlean_lib Design\n'
    config.write_text(config.read_text() + declaration)
    check = project / "Check.lean"
    design = project / "Design.lean"

    def settings(implicit=False, stale=False):
        """Read the editor diagnostics for a file whose implicit variable depends on Lake."""
        for mode in ("embedded", "supervised"):
            out = run(project, terminal / "ideil-engine", "--engine", mode, "--timeout", "60000",
                      "--diags", check, status=3 if stale else 0)
            if stale:
                assert "imports not built: Plain" in out and "not applied" in out, out
            else:
                assert "project:" not in out, out
                assert ("Unknown identifier" in out) != implicit, out
                if not implicit:
                    assert "α" in out and "autoImplicit" in out, out
            assert "volume " not in out and "area " not in out, out

    run(project, lake, "build", "Plain")
    settings()
    design.write_text("import Plain\n" + DOC)
    settings()
    exact(run(project, lake, "build", "Design"))
    settings()
    for mode in ("embedded", "supervised"):
        out = run(project, terminal / "ideil-engine", "--engine", mode, "--timeout", "60000",
                  "--diags", design)
        exact(out)
        assert "project:" not in out and "could not confirm" not in out, out
    (project / "Plain.lean").write_text('def message := "stale"\n')
    settings(stale=True)
    config.write_text(config.read_text().replace("false", "true"))
    exact(run(project, lake, "build", "Design"))
    settings(implicit=True)
    print(f"PASS mixed {suffix} settings, edited option, stale module and independent CAD report", flush=True)


def selective_build(work, stage, tc, terminal, ext):
    """A partial CAD build cannot invalidate the rest of a package, even with a custom root."""
    project = work / ("partial " + ext)
    project.mkdir()
    shutil.copy(ROOT / "lean-toolchain", project)
    private, stock = stage / "bin/lake", tc / "bin/lake"
    dep = project / "local"
    dep.mkdir()
    (dep / "lakefile.toml").write_text('name = "local"\n[[lean_lib]]\nname = "Dimension"\n')
    (dep / "Dimension.lean").write_text("def dimLocal := 3\n")
    names = ("A", "B", "Design", "Wrapped", "Alias", "Indirect")
    if ext == "toml":
        cfg = ('name = "plain"\nbuildDir = "out"\n[leanOptions]\nautoImplicit = false\n'
               '[[require]]\nname = "local"\npath = "local"\n')
        cfg += "".join(f'[[lean_lib]]\nname = "{name}"\n' for name in names)
    else:
        cfg = ('import Lake\nopen Lake DSL\npackage plain where\n  buildDir := "out"\n'
               '  leanOptions := #[⟨`autoImplicit, false⟩]\nrequire «local» from "local"\n')
        cfg += "".join(f'lean_lib {name}\n' for name in names)
    (project / f"lakefile.{ext}").write_text(cfg)
    (project / "A.lean").write_text("import Dimension\ndef dimA := dimLocal\n")
    (project / "B.lean").write_text("module\npublic def dimB := 4\n")
    check = project / "Check.lean"
    design = project / "Design.lean"
    wrapped = project / "Wrapped.lean"
    header = "import A\nimport B\n"
    theorem = "theorem check (x : α) : x = x := rfl\n"
    run(project, private, "build", "A", "B")
    files = [project / "out/lib/lean" / f"{name}.olean" for name in ("A", "B")]
    times = [f.stat().st_mtime_ns for f in files]
    pinned = run(project, stock, "env", "/usr/bin/printenv", "LEAN_GITHASH")
    for lake in (private, stock):
        assert run(project, lake, "env", "/usr/bin/printenv", "LEAN_GITHASH") == pinned
        run(project, lake, "env", stock, "--no-build", "build", "A")
        run(project, lake, "shake", "B")
        run(project, lake, "samply", "missingTarget", status=1)
        run(project, lake, "check", "--help")
    design.write_text("import A\n" + DOC)
    wrapped.write_text("import Design\ndef dimW := dimA\n")
    exact(run(project, private, "build", "Design"))
    for imports, after in ((header, True), ("import B\nimport A\n", False)):
        base = imports + theorem if after else ""
        pad = "/-" + " " * (262143 - len(base.encode()) - 2)
        check.write_text(base + pad + "α-/\n" + ("" if after else imports + theorem))
        for lake in (private, stock):
            setup = json.loads(run(project, lake, "--no-build", "setup-file", check))
            assert setup["options"]["autoImplicit"] is False, setup
            run(project, lake, "--no-build", "build", "B", "A")
        check_implicit(project, terminal, check)
    run(project, private, "build", "B", "Wrapped")
    check.write_text("import Wrapped\n" + theorem)
    setup = json.loads(run(project, private, "--no-build", "setup-file", check))
    assert setup["options"]["autoImplicit"] is False, setup
    check_implicit(project, terminal, check)
    assert times == [f.stat().st_mtime_ns for f in files]
    (project / "A.lean").write_text("import Dimension\ndef dimA := dimLocal + 1\n")
    run(project, private, "--no-build", "setup-file", check, status=3)
    check_implicit(project, terminal, check, stale=True)
    exact(run(project, private, "build", "Wrapped"))
    check_implicit(project, terminal, check)
    design.write_text("import A\n")
    run(project, private, "build", "Wrapped")
    run(project, stock, "--no-build", "setup-file", check)
    check_implicit(project, terminal, check)
    if ext == "toml":
        (project / "Alias.lean").write_text(
            BASE + 'macro "#part" : command => `(#cad block (vec 0 0 0) (vec 2 3 4))\n')
        (project / "Indirect.lean").write_text("import Alias\n#part\n")
        approx(run(project, private, "build", "Indirect"))
        approx(run(project, private, "build", "Indirect"))
    print(f"PASS partial {ext}, nested Lake, path dependency, UTF-8 and CAD import chain", flush=True)


def check_implicit(project, terminal, check, stale=False):
    """Check disabled implicit variables, or the reason a stale project cannot apply that setting."""
    for mode in ("embedded", "supervised"):
        out = run(project, terminal / "ideil-engine", "--engine", mode, "--timeout", "60000",
                  "--diags", check, status=3 if stale else 0)
        if stale:
            assert "not applied" in out and "imports not built" in out, out
        else:
            assert all(s in out for s in ("Unknown identifier", "α", "autoImplicit")), out
            assert "project:" not in out, out
        assert "volume " not in out and "area " not in out, out


def fallback_import(work, stage, tc):
    """An import outside Lake's build graph can change without a new project stamp."""
    lake = stage / "bin/lake"
    for wrapped in (False, True):
        project = work / ("through-wrapper" if wrapped else "direct-fallback")
        project.mkdir()
        shutil.copy(ROOT / "lean-toolchain", project)
        wrapper = '[[lean_lib]]\nname = "Wrapper"\n' if wrapped else ''
        (project / 'lakefile.toml').write_text(
            'name = "fallback"\n[[lean_lib]]\nname = "Sample"\n' + wrapper)
        source = project / 'Dimensions.lean'
        dest = project / '.lake/build/lib/lean/Dimensions.olean'
        dest.parent.mkdir(parents=True)
        text = PROJECT
        if wrapped:
            (project / 'Wrapper.lean').write_text('import Dimensions\n')
            text = text.replace('import Dimensions', 'import Wrapper')
        (project / 'Sample.lean').write_text(text)
        (project / 'Check.lean').write_text("import Sample\n")

        def produce(height):
            """Compile only the import, using a real stock invocation."""
            source.write_text(f'def height : Nat := {height}\n')
            run(project, tc / 'bin/lean', '-o', dest, source)
            source.unlink()

        def check_stale():
            """Neither stream of a stale job may report a measurement."""
            for command in [('build', 'Sample'), ('query-kind', 'Sample'), ('setup-file', 'Check.lean')]:
                result = capture(project, lake, '--no-build', *command, status=3)
                assert 'volume' not in result.stdout + result.stderr, result
                assert 'area' not in result.stdout + result.stderr, result
                assert 'Dimensions' in result.stderr, result

        for route in ('build', 'query-kind'):
            produce(4)
            exact(run(project, lake, 'build', 'Sample'))
            produce(5)
            exact(run(project, lake, 'env', 'lean', 'Sample.lean'), 5)
            check_stale()
            out = run(project, lake, route, 'Sample')
            assert 'volume 24' not in out and 'area 52' not in out, out
            if route == 'build':
                exact(out, 5)
        dest.rename(project / 'held.olean')
        check_stale()
        out = run(project, lake, 'build', 'Sample', status=1)
        assert 'Dimensions' in out and 'volume' not in out and 'area' not in out, out
        (project / 'held.olean').rename(dest)
        exact(run(project, lake, 'build', 'Sample'), 5)
    print('PASS changed and missing compiled imports, direct and through a wrapper', flush=True)


def computed_wrapper(work, stage, tc, terminal):
    """Rebuild an intermediate numeral selected by a tactic when an undeclared input changes."""
    lake = stage / 'bin/lake'
    stock = tc / 'bin/lake'
    for phase in ('clean', 'private', 'stock'):
        project = work / ('computed-' + phase)
        project.mkdir()
        shutil.copy(ROOT / 'lean-toolchain', project)
        config = project / 'lakefile.toml'
        config.write_text('name="computed"\n[[lean_lib]]\nname="Sample"\n[[lean_lib]]\nname="Wrapper"\n')
        source = project / 'Dimensions.lean'
        dest = project / '.lake/build/lib/lean/Dimensions.olean'
        dest.parent.mkdir(parents=True)
        (project / 'Wrapper.lean').write_text(WRAPPER.format('Dimensions'))
        sample = project / 'Sample.lean'
        sample.write_text(PROJECT.replace('import Dimensions', 'import Wrapper').replace('height', 'builtHeight'))
        (project / 'Values.lean').write_text('import Wrapper\n#eval height\n#eval builtHeight\n')

        def produce(height):
            """Change only the independently compiled binary."""
            source.write_text(f'def height : Nat := {height}\n')
            run(project, tc / 'bin/lean', '-o', dest, source)
            source.unlink()

        def editors():
            """The lookup of a file that measures names the imported module that no Lake job covers."""
            for mode in ('embedded', 'supervised'):
                text = run(project, terminal / 'ideil-engine', '--engine', mode,
                           '--timeout', '60000', '--diags', sample, status=3)
                assert 'untracked import Dimensions' in text and 'rebuild' in text, text
                assert 'volume' not in text and 'area' not in text, text

        if phase != 'clean':
            produce(4)
            if phase == 'stock':
                run(project, stock, 'build', 'Wrapper')
                run(project, lake, '--no-build', 'build', 'Wrapper')
            else:
                exact(run(project, lake, 'build', 'Sample'))
            assert run(project, lake, 'env', 'lean', 'Values.lean').split() == ['4', '4']
        produce(5)
        if phase != 'clean':
            assert run(project, lake, 'env', 'lean', 'Values.lean').split() == ['5', '4']
            if phase == 'stock':
                raw = run(project, stock, '--no-build', 'setup-file', sample)
                assert list(json.loads(raw)['importArts']) == ['Wrapper'], raw
            editors()
            for action in ('build', 'query-kind'):
                out = run(project, lake, '--no-build', action, 'Sample', status=3)
                assert 'Dimensions' in out and 'volume' not in out and 'area' not in out, out
            if phase == 'stock':
                # The wrapper is compiled again although Lake fetches it before the file that measures.
                out = run(project, lake, 'build', 'Wrapper', 'Sample')
                assert 'Built Wrapper' in out and 'Built Sample' in out and reports(out, 5), out
                outside = project / 'Outside.lean'
                outside.write_text(sample.read_text())
                env = {'TMPDIR': str(project)}
                for file in (sample, outside):
                    for action in ('lean', 'setup-file'):
                        result = capture(project, lake, '--no-build', action, file, env=env, status=3)
                        text = result.stdout + result.stderr
                        assert 'untracked import Dimensions' in text and 'rebuild' in text, text
                        assert 'volume' not in text and 'area' not in text, text
                out = run(project, lake, 'lean', outside, env=env)
                assert 'Built Wrapper' in out, out
                exact(out, 5)
                assert run(project, lake, 'env', 'lean', 'Values.lean').split() == ['5', '5']
        for action in ('build', 'query-kind'):
            out = run(project, lake, action, 'Sample')
            assert 'Built Wrapper' in out and 'Built Sample' in out, out
            exact(out, 5)
            assert run(project, lake, 'env', 'lean', 'Values.lean').split() == ['5', '5']
        editors()
        config.write_text(config.read_text() + '[[lean_lib]]\nname="Dimensions"\n')
        source.write_text('def height : Nat := 5\n')
        exact(run(project, lake, 'build', 'Sample'), 5)
        for mode in ('embedded', 'supervised'):
            text = run(project, terminal / "ideil-engine", "--engine", mode,
                       "--timeout", "60000", "--diags", sample)
            exact(text, 5)
            assert 'at compilation' not in text, text
    print('PASS stock and private computed wrappers against an independent clean build', flush=True)


def effective_path(work, stage, tc, terminal):
    """An import reads the file that Lake names, also when another search root holds a module of that
    name."""
    project = work / 'effective-path'
    extra = project / 'extra'
    extra.mkdir(parents=True)
    for folder in (project, extra):
        shutil.copy(ROOT / 'lean-toolchain', folder)
    (project / 'lakefile.toml').write_text(
        'name="root"\n[[lean_lib]]\nname="A"\n[[lean_lib]]\nname="Sample"\n'
        '[[require]]\nname="extra"\npath="extra"\n')
    (extra / 'lakefile.toml').write_text('name="extra"\n[[lean_lib]]\nname="Dimensions"\n')
    (project / 'A.lean').write_text('def aa := 3\n')
    (extra / 'Dimensions.lean').write_text('def height : Nat := 5\n')
    sample = project / 'Sample.lean'
    sample.write_text('import A\n' + PROJECT)
    lake = stage / 'bin/lake'
    exact(run(project, lake, 'build', 'Sample'), 5)
    artifact = Path('.lake/build/lib/lean/Dimensions.olean')
    for duplicate in (False, True):
        if duplicate:
            source = project / 'Dimensions.lean'
            source.write_text('def height : Nat := 4\n')
            run(project, tc / 'bin/lean', '-o', project / artifact, source)
            source.unlink()
        setup = json.loads(run(project, tc / 'bin/lake', '--no-build', 'setup-file', sample))
        assert Path(setup['importArts']['Dimensions'][0][0]).samefile(extra / artifact), setup
        for mode in ('embedded', 'supervised'):
            text = run(project, terminal / 'ideil-engine', '--engine', mode,
                       '--timeout', '60000', '--diags', sample)
            exact(text, 5)
    exact(run(project, lake, 'build', 'Sample'), 5)
    print('PASS an import reads the file that Lake names, not another one of that module name',
          flush=True)


def settings_streams(work, stage, tc):
    """Strict job failures must retain their status without replaying a measurement."""
    lake = stage / "bin/lake"
    project = work / 'strict-settings'
    project.mkdir()
    shutil.copy(ROOT / 'lean-toolchain', project)
    (project / 'lakefile.toml').write_text(
        'name="strict"\n[[lean_lib]]\nname="Design"\n[[lean_lib]]\nname="Plain"\n')
    (project / 'Design.lean').write_text(DOC + 'def ignoreArg (x : Nat) := 1\n')
    (project / 'Check.lean').write_text('import Design\n')
    (project / 'Plain.lean').write_text('def answer := 42\n')
    (project / 'Ordinary.lean').write_text('import Plain\n')
    exact(run(project, lake, 'build', 'Design', 'Plain'))
    for flags in ([], ['--verbose']):
        argv = ['--no-build', *flags, 'setup-file', 'Ordinary.lean']
        stock = capture(project, tc / 'bin/lake', *argv)
        private = capture(project, lake, *argv)
        assert json.loads(stock.stdout) == json.loads(private.stdout), (stock, private)
    for env in ({'IDEIL_CAD_STOCK': '1'}, {}):
        if not env:
            shadow_cad(stage, project / '.lake/build/lib/lean')
        for flag in ('--iofail', '--wfail', '--fail-level=info', '--verbose'):
            status = 0 if flag == '--verbose' else 1
            result = capture(project, lake, '--no-build', flag, 'setup-file', 'Check.lean',
                             status=status, env=env)
            for stream in (result.stdout, result.stderr):
                assert 'volume' not in stream and 'area' not in stream, stream
            if status:
                assert 'failure level' in result.stderr and not result.stdout, result
            else:
                assert 'Design' in json.loads(result.stdout)['importArts']
    print('PASS strict no-build setup failures preserve status and withhold diagnostics', flush=True)


def nested_tools(work, stage, tc):
    """A delegated command by name uses the verified entry. Absolute paths stay explicit."""
    project = work / 'nested-cad'
    project.mkdir()
    shutil.copy(ROOT / 'lean-toolchain', project)
    (project / 'Sample.lean').write_text(DOC)
    (project / 'lakefile.toml').write_text('name="nested"\n[[lean_lib]]\nname="Sample"\n')
    lake = stage / 'bin/lake'
    live = run(project, lake, 'build', 'Sample')
    exact(live)
    compilation(live)
    assert 'Built Sample' in live, live
    assert 'at compilation' not in run(project, lake, 'env', 'lean', 'Sample.lean')
    target = ['--old', '--no-build', 'build', 'Sample']
    replay = run(project, lake, *target)
    assert 'Replayed Sample' in replay, replay
    exact(replay)
    compilation(replay)
    modules = project / '.lake/build/lib/lean'
    shadow_cad(stage, modules)
    shadow_cad(stage, modules, "leancad", "LeanKernel")
    evidence = [modules / f'Sample.{ext}' for ext in ('olean', 'trace')]
    before = [p.stat().st_mtime_ns for p in evidence]
    for route in ([], ['env', 'lake']):
        out = run(project, lake, *route, *target, status=3)
        assert 'volume' not in out and 'area' not in out, out
    stock = tc / 'bin/lake'
    direct = capture(project, stock, *target)
    nested = capture(project, lake, 'env', stock, *target, status=direct.returncode)
    for channel in ('stdout', 'stderr'):
        assert getattr(direct, channel) == getattr(nested, channel), (direct, nested)
    # Explicit stock --old requests its timestamp-based replay of historical output.
    assert 'Replayed Sample' in direct.stdout and not direct.stderr, direct
    exact(direct.stdout)
    compilation(direct.stdout)
    for prefix in ([stock], [lake, 'env', stock]):
        stale = run(project, *prefix, '--no-build', 'build', 'Sample', status=3)
        assert 'volume' not in stale and 'area' not in stale, stale
    assert before == [p.stat().st_mtime_ns for p in evidence]
    rebuilt = run(project, stock, 'build', 'Sample')
    approx(rebuilt)
    assert 'Built Sample' in rebuilt and 'warning:' in rebuilt, rebuilt
    assert before != [p.stat().st_mtime_ns for p in evidence]
    nested = work / 'private-by-name'
    nested.mkdir()
    for name in ('Sample.lean', 'lakefile.toml', 'lean-toolchain'):
        shutil.copy(project / name, nested)
    command = [lake, 'env', 'lake']
    live = run(nested, *command, 'build', 'Sample')
    exact(live)
    compilation(live)
    warm = run(nested, *command, *target)
    assert 'Replayed Sample' in warm, warm
    exact(warm)
    compilation(warm)
    modules = nested / '.lake/build/lib/lean'
    shadow_cad(stage, modules)
    stale = run(nested, *command, *target, status=3)
    assert 'volume' not in stale and 'area' not in stale, stale
    changed = run(nested, *command, 'build', 'Sample')
    approx(changed)
    compilation(changed)
    (modules / "CadView").rename(nested / "old-view")
    (modules / "CadView.olean").rename(nested / "old-view.olean")
    current = run(nested, *command, 'build', 'Sample')
    exact(current)
    compilation(current)
    print('PASS nested private Lake and explicit stock boundary', flush=True)


def clean_startups(stage):
    """Lake can exit directly on an out-of-date no-build job."""
    cache = stage / 'cad-compiler'
    assert not list(cache.glob('active-*')) and not list(cache.glob('claim-*')), list(cache.iterdir())


def cross_project(work, terminal):
    """A new workspace gets its own settings before the second document opens."""
    loose = work / "fresh-loose"
    loose.mkdir()
    first = loose / "First.lean"
    first.write_text('#check Nat\n')
    other = work / "other-settings"
    other.mkdir()
    enabled = other / "Enabled.lean"
    enabled.write_text(DOC)
    project = work / "next-settings"
    project.mkdir()
    for root in (other, project):
        shutil.copy(ROOT / "lean-toolchain", root)
    (other / 'lakefile.toml').write_text('name="other"\n[leanOptions]\nweak.cad.evaluate=true\n')
    config = project / "lakefile.toml"
    design = project / "Design.lean"
    design.write_text(DOC)
    for opt, expected in (("evaluate=false", ""), ("evaluate=true", "exact"),
                          ("scanBudget=0", "0 constants"), ("bad = [", "not applied")):
        config.write_text(f'name="next"\n[leanOptions]\nweak.cad.{opt}\n')
        invalid = expected == "not applied"
        for mode in ("embedded", "supervised"):
            for prior in (first, enabled):
                out = run(loose, terminal / "ideil-engine", "--engine", mode, "--timeout", "60000",
                          "--diags", prior, "--then", design, status=3 if invalid else 0)
                if expected == 'exact':
                    exact(out)
                else:
                    assert expected in out and "volume" not in out and "area" not in out, out
                    if not expected:
                        assert not out.strip(), out
    print('PASS project settings across loose and workspace tab switches', flush=True)


def waiting_command(text, ready, release, before=''):
    """Hold an ordinary elaboration at a marker after its imports have finished."""
    return text.replace('#cad', f'run_cmd do\n{before}  IO.FS.writeFile "{ready}" ""\n'
                       '  for _ in [0:3000] do\n'
                       f'    if ← (System.FilePath.mk "{release}").pathExists then break\n'
                       '    IO.sleep 10\n#cad')


def loose_changes(work, terminal):
    """A loose file can acquire a workspace after the import but before publication."""
    for mode in ('embedded', 'supervised'):
        for index, setting in enumerate((None, 'evaluate=false', 'evaluate=true', 'bad=[')):
            project = work / f'loose-change-{mode}-{index}'
            project.mkdir()
            shutil.copy(ROOT / 'lean-toolchain', project)
            config = project / 'lakefile.toml'
            design = project / 'Design.lean'
            ready, release = project / 'ready', project / 'release'
            design.write_text(waiting_command(DOC, ready, release))
            args = [terminal / 'ideil-engine', '--engine', mode, '--timeout', '60000', '--diags', design]
            with subprocess.Popen(args, cwd=project, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE) as child:
                end = time.monotonic() + 60
                while not ready.exists() and child.poll() is None and time.monotonic() < end:
                    time.sleep(0.02)
                if setting:
                    config.write_text(f'name="created"\n[leanOptions]\nweak.cad.{setting}\n')
                release.touch()
                out, err = child.communicate(timeout=60)
                assert ready.exists(), (out, err)
                if not setting:
                    assert child.returncode == 0 and not err and 'at compilation' not in out, (out, err)
                    exact(out)
                    continue
                assert child.returncode == 3 and not out and 'changed during the check' in err, (out, err)
                assert 'volume' not in err and 'area' not in err, err
            text = run(project, *args, status=3 if setting == 'bad=[' else 0)
            if setting == 'evaluate=true':
                exact(text)
                assert 'at compilation' not in text, text
            elif setting == 'evaluate=false':
                assert not text.strip(), text
            else:
                assert 'not applied' in text and 'volume' not in text and 'area' not in text, text
    print('PASS unchanged loose file and new project during a check', flush=True)


def pending_edit(project, session, build):
    """One elaboration and one worker through a pending edit, and a new worker after an import change."""
    for changed in (False, True):
        build(4)
        ready, release = project / 'edit-ready', project / 'edit-release'
        meter = project / 'elaborations'
        for path in (ready, release, meter):
            path.unlink(missing_ok=True)
        edited = project / 'Next.lean'
        edited.write_text(waiting_command(PROJECT, ready, release,
                          f'  IO.FS.withFile "{meter}" .append fun h => h.putStrLn "edit"\n'))
        args = [*session, 'list', 'pid', f'edit:{edited}', f'wait-file:{ready}:30000', 'list',
                'starts', 'scene:0', 'pid', 'starts']
        with subprocess.Popen(args, cwd=project, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            lines = []
            for line in child.stdout:
                lines.append(line)
                if line.startswith('file '):
                    break
            try:
                assert ready.exists() and 'file true\n' in lines, lines
                if changed:
                    build(5)
                else:
                    # Hold the worker busy after the new request has been queued.
                    time.sleep(0.5)
            finally:
                release.touch()
            out, err = child.communicate(timeout=60)
            out = ''.join(lines) + out
            assert child.returncode == 0 and 'solids v=0 n=1' in out, (out, err)
            assert 'edit v=1' in out and 'solids v=1 n=1' in out, out
            height, workers = (5, 2) if changed else (4, 1)
            assert re.search(rf'^scene v=1 .*\.\.2\.0+,3\.0+,{height}\.0+ .* current=true ', out, re.M), out
            # (the first count is that of the answer to `list`: a new worker's after a changed import)
            assert re.findall(r'^starts=(\d+) ', out, re.M) == [str(workers)] * 2, out
            assert meter.read_text().splitlines() == ['edit'] * workers, out
            pids = re.findall(r'worker pid=(\d+)', out)
            assert len(pids) == 2 and int(pids[0]) > 1 and len(set(pids)) == workers, out
    print('PASS one elaboration while the next list waits, and the new scene after a changed import', flush=True)


def delayed_dependency(project, design, terminal, session, lake):
    """The actual module can change after import without any change to Lake's settings."""
    source = project / "Dimensions.lean"
    artifact = project / 'out/lib/lean/Dimensions.olean'
    config = project / "lakefile.toml"
    config.write_text(config.read_text() + '\n[[lean_lib]]\nname = "Dimensions"\n')
    stamp = config.stat().st_mtime_ns

    def build(height):
        """Rebuild only the imported module, keeping the configuration timestamp fixed."""
        source.write_text(f'def height : Nat := {height}\n')
        run(project, lake, "build", "Dimensions")
        assert config.stat().st_mtime_ns == stamp

    ready = project / "imported"
    finish = project / "release"
    design.write_text(waiting_command(PROJECT, ready, finish))
    for mode in ('embedded', 'supervised'):
        for extra in ([], ['--inputs', design]):
            for changed in (True, False):
                build(4)
                for marker in (ready, finish):
                    marker.unlink(missing_ok=True)
                args = [terminal / "ideil-engine", '--engine', mode, '--timeout', '60000',
                        '--diags', design, *extra]
                with subprocess.Popen(args, cwd=project, text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE) as child:
                    end = time.monotonic() + 60
                    while not ready.exists() and child.poll() is None and time.monotonic() < end:
                        time.sleep(0.02)
                    if changed:
                        build(5)
                    else:
                        artifact.rename(project / 'held.olean')
                    finish.touch()
                    out, err = child.communicate(timeout=60)
                    assert ready.exists() and child.returncode == 3 and not out, (out, err)
                    assert 'Dimensions' in err and 'volume' not in err and 'area' not in err, err
                if not changed:
                    (project / 'held.olean').rename(artifact)
                    build(5)
                exact(run(project, *args), 5)
    if len(sys.argv) == 1:
        design.write_text(PROJECT)
        pending_edit(project, session, build)
        for changed in (True, False):
            build(4)
            finish.unlink(missing_ok=True)
            steps = ['list', 'scene:0', f'wait-file:{finish}:30000', 'current', 'list', 'starts']
            with subprocess.Popen([*session, *steps], cwd=project, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE) as child:
                for line in child.stdout:
                    if line.startswith('scene v=0'):
                        break
                if changed:
                    build(5)
                else:
                    artifact.rename(project / 'held.olean')
                finish.touch()
                out, err = child.communicate(timeout=90)
                assert child.returncode == 0 and 'current=false' in out, (out, err)
                assert 'starts=2 ' in out or 'worker did not start' in out, out
                assert 'scene v=0' not in out, out
            if not changed:
                (project / 'held.olean').rename(artifact)
                build(5)
            assert 'scene v=0' in run(project, *session, 'list', 'scene:0')
    print('PASS rebuilt and missing import after elaboration starts and after a held scene', flush=True)


def large_configuration(work, stage, tc):
    """Ordinary and CAD lookups on both sides of 256 KiB, retaining real options."""
    project = work / "large-configuration"
    project.mkdir()
    shutil.copy(ROOT / "lean-toolchain", project)
    config = project / 'lakefile.toml'
    (project / 'A.lean').write_text('def a := 1\n')
    (project / 'Design.lean').write_text(DOC)
    (project / 'Wrapped.lean').write_text('import Design\n')
    (project / 'Check.lean').write_text('import A\n')
    (project / 'Client.lean').write_text('import Wrapped\n')
    lake = stage / 'bin/lake'
    stock = tc / 'bin/lake'
    for size in (255, 257, 1025):
        config.write_text('name="large"\n[leanOptions]\nautoImplicit=false\n'
                          '[[lean_lib]]\nname="A"\n[[lean_lib]]\nname="Design"\n'
                          '[[lean_lib]]\nname="Wrapped"\n#' + 'x' * (size * 1024) + '\n')
        run(project, stock, 'build', 'A')
        exact(run(project, lake, 'build', 'Wrapped'))
        for tool in (stock, lake):
            text = run(project, tool, '--no-build', 'setup-file', 'Check.lean')
            assert json.loads(text)['options']['autoImplicit'] is False
        run(project, stock, '--no-build', 'setup-file', 'Client.lean', status=3)
        if size > 1024:
            cp = capture(project, lake, '--no-build', 'setup-file', 'Client.lean', status=3)
            assert 'cannot confirm private CAD input' in cp.stderr and '1 MiB' in cp.stderr, cp
            assert 'volume' not in cp.stdout + cp.stderr and 'area' not in cp.stdout + cp.stderr, cp
            continue
        text = run(project, lake, '--no-build', 'setup-file', 'Client.lean')
        assert json.loads(text)['options']['autoImplicit'] is False
    print("PASS large valid project configurations and ordinary settings", flush=True)


def project_settings(work, stage, terminal, build):
    """Read real settings. Never substitute a successful measurement for a failed lookup."""
    project = work / "settings"
    project.mkdir()
    shutil.copy(ROOT / "lean-toolchain", project)
    lake = stage / "bin/lake"
    config = project / "lakefile.toml"
    module = project / "A.lean"
    design = project / "Design.lean"
    check = project / "Check.lean"
    module.write_text("def dimA := 3\n")
    design.write_text("import A\n" + DOC)
    check.write_text("import A\ntheorem check (x : α) : x = x := rfl\n")
    session = [build / "MacOS/ideil-engine-hooks", "--cad-session", design]

    def configure(option):
        """Apply one real option without changing the custom output directory."""
        config.write_text('name = "settings"\nbuildDir = "out"\n[leanOptions]\nautoImplicit = false\n'
                          f'weak.cad.{option}\n[[lean_lib]]\nname = "A"\n[[lean_lib]]\nname = "Design"\n')

    def diagnostics(expected, stale=False, ordinary=False):
        """Check success, refusal, stale, and invalid setup in actual editor engines."""
        for mode in ("embedded", "supervised"):
            out = run(project, terminal / "ideil-engine", "--engine", mode, "--timeout", "60000",
                      "--diags", check if ordinary else design, status=3 if stale else 0)
            if expected == "exact":
                exact(out)
            else:
                assert not any(s in out for s in ("volume 24", "area 52", "exact, not proved",
                                                  ", approximate", " ± ")), out
                assert expected in out, out
            if stale:
                assert "project:" in out and "not applied" in out, out
            else:
                assert "project:" not in out, out
                if not expected:
                    assert not out.strip(), out

    for option, expected in (("evaluate = false", ""), ("evaluate = true", "exact"),
                             ("boundsDepth = 17", "cad.boundsDepth is 17"),
                             ("scanBudget = 0", "0 constants")):
        configure(option)
        run(project, lake, "build", "A")
        diagnostics(expected)
        if len(sys.argv) == 1:
            out = run(project, *session, "list", "scene:0")
            if "scanBudget" in option:
                assert "scene v=0" not in out and "0 constants" in out, out
            else:
                assert "scene v=0" in out and "result=false" in out, out
        module.write_text(module.read_text() + "-- new dependency\n")
        diagnostics("confirmed Lake settings", stale=True)
        if len(sys.argv) == 1:
            out = run(project, *session, "list")
            assert "confirmed Lake settings" in out and "solids v=" not in out, out
        run(project, lake, "build", "A")
        diagnostics(expected)
    configure("evaluate = false")
    run(project, lake, "build", "Design")
    diagnostics("")
    config.write_text("invalid configuration\n")
    diagnostics("confirmed Lake settings", stale=True)
    diagnostics("", stale=True, ordinary=True)
    configure("evaluate = true")
    run(project, lake, "build", "A")
    diagnostics("exact")
    check_implicit(project, terminal, check)
    for mode in ("embedded", "supervised"):
        exact(run(project, terminal / "ideil-engine", "--engine", mode, "--timeout", "60000",
                  "--diags", check, "--then", design))
    late_settings(project, design, terminal, session, configure)
    configure("evaluate = true")
    delayed_dependency(project, design, terminal, session, lake)
    configure("evaluate = true")
    design.write_text("import A\n" + DOC)
    # Losing an unbuilt path dependency leaves the rest of the package intact.
    # Keep both the workspace manifest and every build product where Lake wrote them.
    extra = project / "extra"
    extra.mkdir()
    (extra / "lakefile.toml").write_text('name = "extra"\n')
    config.write_text(config.read_text() + '[[require]]\nname = "extra"\npath = "extra"\n')
    run(project, lake, "update", "extra")
    run(project, lake, "build", "A")
    diagnostics("exact")
    assert not list(extra.rglob("*.olean"))
    absent = project / "absent"
    extra.rename(absent)
    try:
        diagnostics("confirmed Lake settings", stale=True)
        if len(sys.argv) == 1:
            out = run(project, *session, "list", "starts")
            assert "confirmed Lake settings" in out and "(extra)" in out, out
            assert "solids v=" not in out and "starts=1 " in out, out
    finally:
        absent.rename(extra)
    diagnostics("exact")
    print("PASS CAD options and recovery after stale imports, invalid configuration and late changes", flush=True)


def late_settings(project, design, terminal, session, configure):
    """Change settings after elaboration starts or a scene is held in a real session."""
    ready = project / "started"
    finish = project / "continue"
    for mode in ("embedded", "supervised"):
        configure("evaluate = true")
        ready.unlink(missing_ok=True)
        finish.unlink(missing_ok=True)
        design.write_text("import A\n" + BASE +
                          f'run_cmd do\n  IO.FS.writeFile "{ready}" ""\n'
                          '  for _ in [0:1000] do\n'
                          f'    if ← (System.FilePath.mk "{finish}").pathExists then break\n'
                          '    IO.sleep 10\n' + BLOCK.format(4))
        cmd = [terminal / "ideil-engine", "--engine", mode, "--timeout", "60000", "--diags", design]
        with subprocess.Popen(cmd, cwd=project, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            until = time.monotonic() + 60
            while not ready.exists() and child.poll() is None and time.monotonic() < until:
                time.sleep(0.02)
            configure("evaluate = false")
            finish.touch()
            out, err = child.communicate(timeout=60)
            assert ready.exists() and child.returncode == 3 and not out, (out, err)
            assert "settings changed" in err, err
    if len(sys.argv) > 1:
        return
    design.write_text("import A\n" + DOC)
    configure("evaluate = true")
    finish.unlink()
    steps = ["list", "scene:0", f"wait-file:{finish}:30000", "current", "list", "starts"]
    with subprocess.Popen([*session, *steps], cwd=project, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as child:
        prefix = []
        for line in child.stdout:
            prefix.append(line)
            if line.startswith("scene v=0"):
                break
        configure("scanBudget = 0")
        finish.touch()
        out, err = child.communicate(timeout=90)
        assert child.returncode == 0 and "current=false" in out, (prefix, out, err)
        assert "starts=2 " in out or "worker did not start" in out, out
        assert "scene v=0" not in out, out


def dynamic_configuration(work, stage):
    """Do not reuse traces from a configuration whose path has to be computed."""
    project = work / "dynamic"
    project.mkdir()
    shutil.copy(ROOT / "lean-toolchain", project)
    (project / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage dynamic\nlean_lib Sample\n")
    (project / "Sample.lean").write_text("def width := 3\n")
    lake = stage / "bin/lake"
    run(project, lake, "build", "Sample")
    run(project, lake, "--no-build", "build", "Sample")
    (project / "Sample.lean").write_text(DOC)
    for _ in range(2):
        out = run(project, stage / "bin/lake", "build", "Sample", "--old")
        assert "Built Sample" in out, out
        exact(out)
        run(project, lake, "--no-build", "build", "Sample", status=3)
    print("PASS dynamic Lake replay until a CAD command uses the host", flush=True)


def compiler(work, stage, tc, terminal):
    """Check stock and private entry points, a real setup, replay and invalidation."""
    lean, lake = stage / "bin/lean", stage / "bin/lake"
    stock = tc / "bin/lean"
    path = f"{stage}/lean-libs/cadview:{stage}/lean-libs/leancad"
    suite = ROOT / "tests/fixtures/cad/MeasureImports.lean"
    plain = work / "Plain.lean"
    plain.write_text('#eval 5 + 7\n')
    for args in (["--version"], ["--json", plain]):
        assert run(work, lean, *args) == run(work, stock, *args)
    plain.write_text(DOC)
    exact(run(work, lean, plain))
    approx(run(work, lean, plain, env={"IDEIL_CAD_STOCK": "1"}))
    approx(run(work, stock, plain, env={"LEAN_PATH": path}))
    run(work, lean, "--run", suite, "managed")
    run(work, stock, "--run", suite, env={"LEAN_PATH": path})
    for fixture, result in (("MeasureCache", "cache"), ("MeasureControls", "measurement"),
                            ("ScanRules", "scan"), ("MemoKeys", "memo key"),
                            ("NumberForms", "number"),
                            ("SceneKept", "kept boundary")):
        file = suite.with_name(fixture + ".lean")
        label = f"CAD {result} controls passed"
        assert label in run(work, lean, file)
        assert label in run(work, stock, file, env={"LEAN_PATH": path})
    plain.write_text(BASE + "set_option cad.boundsDepth 17 in\n" + BLOCK.format(4))
    refused = run(work, lean, plain, status=1)
    assert "depth of at most 16" in refused and "No value of this solid" in refused and ": exact" not in refused, refused
    print("PASS startup, unrelated CLI, stock, repeated imports, cache, angles, refusals", flush=True)
    shutil.copy(ROOT / "lean-toolchain", work)
    (work / "lakefile.toml").write_text('name = "solid"\n[[lean_lib]]\nname = "Dimensions"\n'
                                       'precompileModules = true\n[[lean_lib]]\nname = "Sample"\n')
    dim = work / "Dimensions.lean"
    dim.write_text("def height : Nat := 4\n")
    (work / "Sample.lean").write_text(PROJECT)
    run(work, lake, "build", "Dimensions")
    setup = run(work, lake, "setup-file", "Sample.lean")
    (work / "setup.json").write_text(setup)
    plugin = work / ".lake/build/lib/libsolid_Dimensions.dylib"
    assert any(Path(p["path"]) == plugin for p in json.loads(setup)["plugins"]), setup
    for option in ("--plugin", "--load-dynlib"):
        exact(run(work, lean, option, plugin, "Sample.lean",
                  env={"LEAN_PATH": str(work / ".lake/build/lib/lean")}))
    exact(run(work, lean, "--setup=setup.json", "Sample.lean"))
    alternate = work / "another"
    shutil.copytree(stage / "lean-libs/cadview", alternate)
    options = json.loads(setup)
    options["importArts"]["CadView"] = [[str(alternate / "CadView.olean")]]
    (work / "alternate.json").write_text(json.dumps(options))
    approx(run(work, lean, "--setup", "alternate.json", "Sample.lean"))
    plain.write_text(DOC)
    approx(run(work, lean, plain, env={"LEAN_PATH": str(alternate)}))
    exact(run(work, lean, "--setup", "setup.json", "Sample.lean"))
    exact(run(work, lake, "env", "lean", "Sample.lean"))
    exact(run(work, lake, "-d", ".", "env", "lean", "--json", "Sample.lean"))
    lake_options(work, stage, tc)
    fresh = run(work, lake, "build", "Sample")
    replay = run(work, lake, "build", "Sample")
    assert "Built Sample" in fresh and "Replayed Sample" in replay, (fresh, replay)
    exact(fresh)
    exact(replay)
    lake_replay(work, stage)
    query_replay(work, stage)
    dynamic_configuration(work, stage)
    dim.write_text("def height : Nat := 5\n")
    changed = run(work, lake, "build", "Sample")
    assert "Built Sample" in changed, changed
    exact(changed, 5)
    helper = stage / "bin/cad-measure"
    helper.rename(stage / "held")
    approx(run(work, lake, "build", "Sample"))
    (stage / "held").rename(helper)
    exact(run(work, lake, "build", "Sample"), 5)
    assert not list((stage / "cad-compiler/launch").iterdir())
    print("PASS native dependency, setup, Lake env, build, replay, edit and missing helper", flush=True)
    profiles(work, stage)
    lake_programs(work, stage, tc, terminal)
    return plugin


def wrap_imports(work, stage, tc, build):
    """Compose the same authentic command through two layers of a project library."""
    project = work / "wrappers"
    project.mkdir()
    shutil.copy(ROOT / "lean-toolchain", project)
    (project / "lakefile.toml").write_text('name = "wrappers"\n[leanOptions]\nautoImplicit = false\n'
                                          '[[lean_lib]]\nname = "Wrap"\n'
                                          '[[lean_lib]]\nname = "Nested"\n'
                                          '[[lean_lib]]\nname = "Plain"\n'
                                          '[[lean_lib]]\nname = "Use"\n')
    (project / "Wrap.lean").write_text("import CadView\nopen LeanKernel Solid\n")
    (project / "Nested.lean").write_text("import Wrap\n")
    (project / "Plain.lean").write_text("def plain := 1\n")
    run(project, stage / "bin/lake", "build", "Nested", "Plain")
    client = project / "Use.lean"
    client.write_text("import Nested\nopen LeanKernel Solid\n" + BLOCK.format(6))
    # The trace of a module that leads to the installed library holds the identity of that library, which only the
    # private Lake knows. The stock Lake takes Wrap for out of date and gives no settings. An editor then asks the
    # program of its installation. The stock Lake accepts a module that leads to no bundled module.
    refused = capture(project, tc / "bin/lake", "--no-build", "setup-file", client, status=3)
    assert not refused.stdout and "target is out-of-date" in refused.stderr, refused
    assert refused.stderr.endswith("Some required targets logged failures:\n- Wrap\n"), refused
    plain = project / "Other.lean"
    plain.write_text("import Plain\n")
    for answer in (run(project, stage / "bin/lake", "--no-build", "setup-file", client),
                   capture(project, build / "MacOS/cad-entry", "--settings", tc, client).stdout,
                   run(project, tc / "bin/lake", "--no-build", "setup-file", plain)):
        assert json.loads(answer)["options"]["autoImplicit"] is False, answer
    exact(run(project, stage / "bin/lake", "build", "Use"), 6)
    setup = json.loads(run(project, stage / "bin/lake", "--no-build", "setup-file", client))
    assert setup["options"]["autoImplicit"] is False, setup
    for engine, rt in (("embedded", "builtin"), ("supervised", "builtin"), ("supervised", "shared")):
        out = run(project, build / "MacOS/ideil-engine", "--engine", engine, "--timeout", "150000",
                  "--loaded-libs", "--diags", client, env={"IDEIL_WORKER_RUNTIME": rt})
        exact(out, 6)
        assert "project:" not in out and "could not confirm" not in out, out
        assert ("libcadview_CadView.dylib" in out) == (rt == "shared"), out
    # The project's option reaches a file of the editor that no target names.
    probe = project / "Probe.lean"
    probe.write_text("import Nested\ntheorem probe (x : α) : x = x := rfl\n")
    for engine in ("embedded", "supervised"):
        out = run(project, build / "MacOS/ideil-engine", "--engine", engine, "--timeout", "150000", "--diags", probe)
        assert "project:" not in out and "Unknown identifier" in out and "autoImplicit" in out, out
    # Leave only compiled imports for the worker.
    for mod in ("Wrap", "Nested"):
        (project / f"{mod}.lean").rename(project / f"{mod}.saved")
    for shared in (False, True):
        for first, measure in (("import Wrap\n", False), ("import Nested\n", True),
                               ("import CadView\n", False), ("import CadView\n", True)):
            worker(build, project, tc, shared, None, first=first, measure=measure)
    print("PASS repeated direct and nested project imports without source in both runtimes", flush=True)


def native(build):
    """The two libraries that a worker loads, in the order of their use."""
    return [build / f"Frameworks/lib{name}.dylib" for name in ("leancad_LeanKernel", "cadview_CadView")]


def serving(build, tc, shared):
    """The command of a worker, with the library as an editor of this installation gives it."""
    modules = build / "Resources/lean-libs"
    kernel, view = native(build)
    argv = [build / "MacOS/ideil-engine"]
    if shared:
        argv = [build / "MacOS/ideil-engine-rt", tc / "lib/lean", build / "Frameworks/libideil_engine.dylib"]
    return argv + ["--serve", "--search-path", modules / "leancad", "--search-path", modules / "cadview",
                   "--rooted-plugin", "LeanKernel,CadView", kernel, "--rooted-plugin", "CadView", view]


def worker(build, work, tc, shared, plugin, dynamic=False, cad=False, project_first=False,
           first=None, measure=False):
    """Use the worker protocol to edit, supersede and reopen documents in one process."""
    kernel, view = native(build)
    argv = serving(build, tc, shared)
    if plugin:
        argv += ["--search-path", work / ".lake/build/lib/lean", "--plugin", tc / "lib/lean/libLake_shared.dylib",
                 "--dynlib" if dynamic else "--plugin", plugin]
    if first:
        argv += ["--search-path", work / ".lake/build/lib/lean"]
    if cad:
        argv += ["--cad"]
    with subprocess.Popen(argv, cwd=work, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        deadline = threading.Timer(180, child.kill)
        deadline.start()
        try:
            last = {}
            serial = 0

            def ask(req):
                """Read pushes until this request's own response arrives."""
                nonlocal serial
                serial += 1
                print(json.dumps(dict(id=serial, req=req)), file=child.stdin, flush=True)
                for line in child.stdout:
                    msg = json.loads(line)
                    if "notify" in msg:
                        last.update(msg["notify"])
                    else:
                        assert msg["id"] == serial and "error" not in msg["resp"], msg
                        return msg["resp"]
                raise RuntimeError(f"worker stopped during {req}: {last}")

            def idle(seq):
                """Wait for final diagnostics and insist they belong to the last mutation."""
                assert ask(dict(waitIdle=dict(timeoutMs=90000))) == {"bool": {"b": True}}, last
                ds = last["diagnostics"]
                assert ds["seq"] == seq and last["hello"]["pid"] == child.pid, last
                return "\n".join(d["message"] for d in ds["ds"])

            path = str(work / "Sample.lean")
            if first:
                expected = [str(kernel), str(view)] if shared else []
                start = first + ("open LeanKernel Solid\n" + BLOCK.format(5) if measure else "")
                ask(dict(openDoc=dict(path=path, text=start)))
                out = idle(1)
                if measure:
                    exact(out, 5)
                    assert "could not confirm" not in out and "volume about" not in out, out
                else:
                    assert out == "", last
                assert ask("loadedLibs")["libs"]["paths"] == expected, last
                other = "import Nested\n" if first == "import CadView\n" else "import CadView\n"
                headers = (other, first, "import CadView\nimport Wrap\n", "import Nested\n", other)
                for i, header in enumerate(headers):
                    src = header + "open LeanKernel Solid\n"
                    ask(dict(openDoc=dict(path=str(work / f"Check{i}.lean"), text=src + BLOCK.format(6))))
                    for j, height in enumerate((6, 7)):
                        if j:
                            ask(dict(update=dict(version=1, text=src + BLOCK.format(height))))
                        out = idle(2 + i * 2 + j)
                        exact(out, height)
                        assert "could not confirm" not in out and "volume about" not in out and "area about" not in out, out
                        assert ask("loadedLibs")["libs"]["paths"] == expected, last
                ask("shutdown")
                assert child.wait(timeout=15) == 0
                return
            text = PROJECT if plugin else DOC
            offset = 0
            if project_first:
                extras = [str(tc / "lib/lean/libLake_shared.dylib"), str(plugin)]
                ask(dict(openDoc=dict(path=path, text="import Dimensions\n")))
                assert idle(1) == "" and ask("loadedLibs")["libs"]["paths"] == extras
                other = str(work / "Other.lean")
                ask(dict(openDoc=dict(path=other, text=text)))
                for seq in (2, 3, 4):
                    out = idle(seq)
                    approx(out)
                    assert "volume about 30.000000, approximate" in out and "area about 62.000000, approximate" in out, out
                    assert ask("loadedLibs")["libs"]["paths"] == extras + [str(kernel), str(view)]
                    if seq == 2:
                        ask(dict(update=dict(version=1, text=text + "\n")))
                    elif seq == 3:
                        ask(dict(openDoc=dict(path=path, text=text)))
                ask("shutdown")
                assert child.wait(timeout=15) == 0
                print("PASS project-first load retires authorization across edits and documents", flush=True)
                return
            if cad:
                ask(dict(openDoc=dict(path=path, text="import LeanKernel\n")))
                assert idle(1) == ""
                ask(dict(openDoc=dict(path=path, text=text)))
                assert "volume" not in idle(2)
                text = text.replace("#cad", "set_option cad.evaluate true in\n#cad")
                offset = 2
            ask(dict(openDoc=dict(path=path, text=text)))
            exact(idle(1 + offset), 5 if plugin else 4)
            libs = ask("loadedLibs")["libs"]["paths"]
            extras = [str(tc / "lib/lean/libLake_shared.dylib"), str(plugin)] if plugin else []
            if dynamic:
                extras.reverse()
            assert libs == ([str(kernel), str(view)] + extras if shared else []), libs
            base = BASE + ("set_option cad.evaluate true in\n" if cad else "")
            ask(dict(update=dict(version=1, text=base + BLOCK.format(7))))
            ask(dict(update=dict(version=2, text=base + BLOCK.format(6))))
            output = idle(3 + offset)
            exact(output, 6)
            assert "volume 42" not in output, output
            ask(dict(openDoc=dict(path=str(work / "Other.lean"), text="import LeanKernel\n")))
            assert idle(4 + offset) == "", last
            ask(dict(openDoc=dict(path=path, text=text)))
            exact(idle(5 + offset), 5 if plugin else 4)
            ask("shutdown")
            assert child.wait(timeout=15) == 0
        finally:
            deadline.cancel()
            if child.poll() is None:
                child.kill()
    print(f"PASS reused worker shared={shared} project plugin={bool(plugin)} dynamic={dynamic} cad={cad}", flush=True)


def editor(build, terminal, work):
    """Run both engine routes and the CAD session, including edit and live trust withdrawal."""
    sample = work / "Loose.lean"
    sample.write_text(DOC)
    enumeration = work / "Shade.lean"
    enumeration.write_text(ENUM)
    for engine, rt in (("embedded", "builtin"), ("supervised", "builtin"), ("supervised", "shared")):
        out = run(work, terminal / "ideil-engine", "--engine", engine, "--timeout", "150000", "--loaded-libs", "--diags",
                  sample, env={"IDEIL_WORKER_RUNTIME": rt})
        exact(out)
        assert ("libcadview_CadView.dylib" in out) == (rt == "shared"), out
        exact(run(work, terminal / "ideil-engine", "--engine", engine, "--timeout", "150000", "--diags",
                  enumeration, env={"IDEIL_WORKER_RUNTIME": rt}), 8)
    if len(sys.argv) > 1:
        print("PASS installed engine and both worker routes", flush=True)
        return
    hooks = build / "MacOS/ideil-engine-hooks"
    trust = work / "folder.trust"
    for mode, rt in (("embedded", "builtin"), ("supervised", "builtin"), ("supervised", "shared")):
        for state in ("cached", "editing"):
            trust.write_text(str(work) + "\n")
            out = run(work, hooks, "--cad-permit", mode, sample, state,
                      env={"IDEIL_TRUST": str(trust), "IDEIL_WORKER_RUNTIME": rt})
            assert "retired permit" in out, out
    print("PASS cached and pending diagnostics retired after permission loss in all three engines", flush=True)
    sample = work / "PlateWithHoles.lean"
    shutil.copy(ROOT / "samples/PlateWithHoles.lean", sample)
    session = [hooks, "--cad-session", sample]
    out = run(work, *session, "list", "scene:0", "picture:0:1,-2,1:64", "current", f"edit:{sample}",
              "current", "starts")
    for phrase in ("result=false", "edgeLabels=approximate:16,exact:0", "png=64x64", "current=true",
                   "current=false", "starts=1 "):
        assert phrase in out, out
    trust.write_text(str(work) + "\n")
    out = run(work, *session, "list", "pid", f"revoke:{work}", "gone:2000", "list", "pid",
              env={"IDEIL_TRUST": str(trust)})
    for phrase in ("solids v=0 n=1", "revoked=true closed=1", "gone=true", "worker none"):
        assert phrase in out, out
    print("PASS embedded, supervised, forced built-in, CAD session, edit and trust revocation", flush=True)


class Checks:
    """The expectations of one group. A failed one is printed, and the group fails at its end."""

    def __init__(self, group):
        """Name the group in every line."""
        self.group, self.failed, self.count = group, [], 0

    def __call__(self, name, ok, detail=""):
        """Record one expectation without stopping the group."""
        self.count += 1
        if not ok:
            self.failed.append(name)
            print(f"FAIL {self.group}: {name}: {detail}", flush=True)

    def done(self, summary):
        """Fail the group when any expectation failed."""
        if self.failed:
            raise AssertionError(f"{self.group}: {len(self.failed)} of {self.count} expectations failed")
        print(f"PASS {summary} ({self.count} expectations)", flush=True)


def said(result):
    """The status and the telling lines of a command, for the line of a failed expectation."""
    lines = [line.strip() for line in (result.stdout + result.stderr).replace("\u23ce", "\n").splitlines()
             if re.search("volume|area|untracked|error|project:|timeout|Replayed|Built|Unknown", line)]
    return f"exit {result.returncode}: " + " | ".join(lines)[:420]


def measured(text):
    """Every volume and area that a text reports, with its number and label."""
    rows = re.findall(r"\b(volume|area)(?: about)? ([0-9]+(?:\.[0-9]+)?), (exact, not proved|approximate)", text)
    return sorted((part, float(number), label) for part, number, label in rows)


def reports(text, height):
    """Exactly one exact volume and one exact area, both for this height."""
    return measured(text) == [("area", 12 + 10 * height, "exact, not proved"),
                              ("volume", 6 * height, "exact, not proved")]


def numbers(text, height):
    """Exactly one volume and one area, both for this height, whatever their labels."""
    return [row[:2] for row in measured(text)] == [("area", 12 + 10 * height), ("volume", 6 * height)]


def silent(text):
    """No volume and no area."""
    return "volume" not in text and "area" not in text


def withheld(text, name):
    """No number, the untracked import named, and what to do about it."""
    return silent(text) and f"untracked import {name}" in text and "rebuild" in text


def libraries(*names, head='name = "computed"\n'):
    """A Lake configuration with one library for each name."""
    return head + "".join(f'[[lean_lib]]\nname = "{name}"\n' for name in names)


def lake_project(project, files):
    """A new folder with the pinned toolchain and the given files."""
    project.mkdir()
    shutil.copy(ROOT / "lean-toolchain", project)
    for name, text in files.items():
        (project / name).write_text(text)
    return project


def compile_module(project, tc, name, text, folder=None, path=()):
    """Write one compiled module with the stock compiler, outside every Lake job."""
    lib = folder or project / ".lake/build/lib/lean"
    dest = lib / (name.replace(".", "/") + ".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    source = project / f"{name}.lean"
    assert not source.exists(), source
    source.write_text(text)
    run(project, tc / "bin/lean", "-o", dest, source, env={"LEAN_PATH": ":".join(map(str, (lib, *path)))})
    source.unlink()


def compile_height(project, tc, name, height, folder=None):
    """The same for a module that only defines a height."""
    compile_module(project, tc, name, f"def height : Nat := {height}\n", folder)


def settings_entry(terminal):
    """The program of an editor's settings lookup, beside the engine of the application."""
    return (terminal / "ideil-engine").resolve().parent / "cad-entry"


def editor_check(project, terminal, mode, *files):
    """One command-line run of an editor engine. With two files the second is opened after the first."""
    later = ["--then", files[1]] if len(files) > 1 else []
    return attempt(project, terminal / "ideil-engine", "--engine", mode, "--timeout", "150000",
                   "--diags", files[0], *later)


def one_check(build, file, engine, rt):
    """One command-line run of an engine of the installation `build`, on the runtime `rt` for its worker."""
    return attempt(file.parent, build / "MacOS/ideil-engine", "--engine", engine, "--timeout", "150000",
                   "--diags", file, env={"IDEIL_WORKER_RUNTIME": rt})


def generated_wrapper(work, stage, tc, terminal):
    """A command made by a macro must not measure a wrapper built from an old untracked import.

    Every route runs on a project built at height 4 and then given height 5, and on a project that
    only ever had 5.
    """
    checks = Checks("generated-wrapper")
    lake = stage / "bin/lake"
    files = {
        "lakefile.toml": libraries("Wrapper", "Alias", "Inside", "Other"),
        "Wrapper.lean": WRAPPER.format("Dimensions"),
        "Alias.lean": ALIAS,
        "Inside.lean": USE,
        "Outside.lean": USE,
        "Other.lean": "def other := 1\n",
        "Direct.lean": "import Wrapper\nimport Alias\nopen LeanKernel Solid\n"
                       + BLOCK.format("(Surd.ofRat (builtHeight : Rat))"),
        "Values.lean": "import Wrapper\n#eval height\n#eval builtHeight\n",
    }
    ages = ("changed", "clean")
    projects = {age: work / f"generated-{age}" for age in ages}
    saved = work / "generated-saved"

    def values(project):
        """The height that Dimensions holds and the literal that Wrapper holds."""
        return run(project, lake, "env", "lean", "Values.lean").split()

    def receipts():
        """The private Lake's records of compiler startups, which decide what it may replay."""
        return list((stage / "cad-compiler").glob("replay-*"))

    def keep(age, state):
        """Save a project together with those records."""
        shutil.copytree(projects[age], saved / age / state / "project", symlinks=True)
        (saved / age / state / "receipts").mkdir()
        for file in receipts():
            shutil.copy2(file, saved / age / state / "receipts" / file.name)

    def create(age, *through):
        """A new project, built and checked through the private Lake, or through a Lake that it starts."""
        project, height = projects[age], 4 if age == "changed" else 5
        if project.exists():
            shutil.rmtree(project)
        lake_project(project, files)
        compile_height(project, tc, "Dimensions", height)
        run(project, lake, *through, "build", "Wrapper", "Alias", "Other")
        exact(run(project, lake, *through, "lean", "Outside.lean"), height)

    def restore(age, state):
        """Return to a saved state. Only the changed project then receives the new height."""
        project = projects[age]
        shutil.rmtree(project)
        shutil.copytree(saved / age / state / "project", project, symlinks=True)
        for file in receipts():
            file.unlink()
        for file in (saved / age / state / "receipts").iterdir():
            shutil.copy2(file, stage / "cad-compiler" / file.name)
        if age == "changed":
            compile_height(project, tc, "Dimensions", 5)
        return project

    for age, project in projects.items():
        for state, through in (("built", ()), ("nested", ("env", "lake"))):
            create(age, *through)
            if state == "built":
                keep(age, "checked")
            run(project, lake, *through, "build", "Inside")
            keep(age, state)

    def written(project):
        """The times of the two outputs whose rewriting matters."""
        return [(project / f".lake/build/lib/lean/{name}.olean").stat().st_mtime_ns for name in ("Wrapper", "Other")]

    assert values(restore("changed", "built")) == ["5", "4"]
    assert values(restore("clean", "built")) == ["5", "5"]

    def route(name, args, state, kind):
        """Run one command in both projects, check each result and compare the two."""
        seen = {}
        for age in ages:
            project = restore(age, state)
            before = written(project)
            result = attempt(project, lake, *args)
            text = result.stdout + result.stderr
            after = written(project)
            label = f"{name} [{age}]"
            seen[age] = (result.returncode, measured(text), "untracked import Dimensions" in text)
            checks(f"{label}: an unrelated module is not rebuilt", before[1] == after[1])
            if kind == "no-build":
                checks(f"{label}: exit 3", result.returncode == 3, said(result))
                checks(f"{label}: no number, Dimensions named with a remedy", withheld(text, "Dimensions"), said(result))
                checks(f"{label}: nothing is rebuilt", before == after)
                continue
            checks(f"{label}: exit 0", result.returncode == 0, said(result))
            if kind == "setup":
                arts = json.loads(result.stdout or "{}").get("importArts", {})
                checks(f"{label}: setup names the wrapper and holds no number",
                       "Wrapper" in arts and silent(text), said(result))
            else:
                checks(f"{label}: volume 30 and area 62", numbers(text, 5), said(result))
                if kind == "external":
                    checks(f"{label}: the external file keeps its exact label", reports(text, 5), said(result))
            now = values(project)
            checks(f"{label}: the wrapper now holds the new height", now == ["5", "5"], f"Values reads {now}")
        checks(f"{name}: the changed project answers as the clean one", seen["changed"] == seen["clean"],
               f"changed {seen['changed']} clean {seen['clean']}")

    outside, inside = ("lean", "Outside.lean"), ("lean", "Inside.lean")
    setup, direct = ("setup-file", "Outside.lean"), ("lean", "Direct.lean")
    for name, args, state in (
        ("--no-build lean, external file", outside, "built"),
        ("--no-build lean, declared file", inside, "built"),
        ("--no-build build, saved result", ("build", "Inside"), "built"),
        ("--no-build build, target not built", ("build", "Inside"), "checked"),
        ("--no-build build, wrapper named first", ("build", "Wrapper", "Inside"), "built"),
        ("--no-build build, target named first", ("build", "Inside", "Wrapper"), "built"),
        ("--no-build setup-file", setup, "built"),
        ("--no-build lean, direct command", direct, "built"),
    ):
        route(name, ("--no-build", *args), state, "no-build")
    route("nested --no-build lean", ("env", "lake", "--no-build", *outside), "nested", "no-build")
    route("nested --no-build build, saved result", ("env", "lake", "--no-build", "build", "Inside"), "nested",
          "no-build")
    route("lean, external file", outside, "built", "external")
    route("nested lean, external file", ("env", "lake", *outside), "nested", "external")
    route("nested build, declared target", ("env", "lake", "build", "Inside"), "nested", "allowed")
    route("lean, declared file", inside, "built", "allowed")
    route("lean, direct command", direct, "built", "external")
    route("setup-file", setup, "built", "setup")
    for state, note in (("checked", "not built before"), ("built", "built before")):
        route(f"build, one target {note}", ("build", "Inside"), state, "allowed")
        route(f"build, target named first, {note}", ("build", "Inside", "Wrapper"), state, "allowed")
        route(f"build, wrapper named first, {note}", ("build", "Wrapper", "Inside"), state, "allowed")

    seen = {}
    for age in ages:
        project = restore(age, "built")
        before = written(project)
        for file in ("Outside.lean", "Inside.lean"):
            for mode in ("embedded", "supervised"):
                result = editor_check(project, terminal, mode, project / file)
                text = result.stdout + result.stderr
                label = f"{mode} engine, {file} [{age}]"
                seen[age, file, mode] = (result.returncode, measured(text), "untracked import Dimensions" in text)
                checks(f"{label}: no number, Dimensions named with a remedy",
                       result.returncode in (0, 3) and withheld(text, "Dimensions"), said(result))
        checks(f"engines [{age}]: nothing is rebuilt", before == written(project))
    for age, file, mode in list(seen):
        if age == "changed":
            checks(f"{mode} engine, {file}: the changed project answers as the clean one",
                   seen[age, file, mode] == seen["clean", file, mode])
    checks.done("generated commands over a wrapper of an untracked import, changed and clean")


def toolchain_import(work, stage, tc, terminal):
    """A library of the toolchain is no missing declaration. A project module of its name still is one."""
    checks = Checks("toolchain-import")
    lake = stage / "bin/lake"

    def create(name, client, options=""):
        """A project with one library and a downstream file that no target holds."""
        return lake_project(work / name, {
            "lakefile.toml": libraries("Client", head=f'name = "tool"\n{options}'), "Client.lean": client,
            "Printable.lean": "import Client\ntheorem ok (x : α) : x = x := rfl\n"})

    for module in ("Lean", "Lake"):
        project = create(f"toolchain-{module}", f"import {module}\n" + DOC, "[leanOptions]\nautoImplicit = false\n")
        name = f"import {module}"
        result = attempt(project, lake, "build", "Client")
        checks(f"{name}: fresh build", result.returncode == 0 and reports(result.stdout + result.stderr, 4),
               said(result))
        for label, args in (("unchanged --no-build replay", ("--no-build", "build", "Client")),
                            ("unchanged build replays", ("build", "Client"))):
            result = attempt(project, lake, *args)
            text = result.stdout + result.stderr
            checks(f"{name}: {label}", result.returncode == 0 and "Replayed Client" in text and reports(text, 4),
                   said(result))
        result = attempt(project, lake, "--no-build", "setup-file", "Printable.lean")
        setup = json.loads(result.stdout) if result.returncode == 0 else {}
        checks(f"{name}: --no-build setup of a downstream file",
               setup.get("options", {}).get("autoImplicit") is False and "Client" in setup.get("importArts", {})
               and silent(result.stdout + result.stderr), said(result))
        for mode in ("embedded", "supervised"):
            result = editor_check(project, terminal, mode, project / "Printable.lean")
            text = result.stdout + result.stderr
            checks(f"{name}: {mode} engine reports the undeclared variable",
                   result.returncode == 0 and "project:" not in text
                   and all(s in text for s in ("Unknown identifier", "α", "autoImplicit")), said(result))

    # The same name as a toolchain library, compiled into the project's own folder, which comes first
    # in the search path. No Lake job builds it.
    project = create("toolchain-shadow", "import Lake\n" + BASE + HEIGHT)
    compile_height(project, tc, "Lake", 4)
    for height in (4, 5):
        if height == 5:
            compile_height(project, tc, "Lake", 5)
        result = attempt(project, lake, "build", "Client")
        checks(f"project module Lake at {height}: a build measures the project's module",
               result.returncode == 0 and reports(result.stdout + result.stderr, height), said(result))
        for label, args in (("build", ("build", "Client")), ("setup-file", ("setup-file", "Printable.lean"))):
            result = attempt(project, lake, "--no-build", *args)
            checks(f"project module Lake at {height}: --no-build {label} refuses it",
                   result.returncode == 3 and withheld(result.stdout + result.stderr, "Lake"), said(result))
        for mode in ("embedded", "supervised"):
            result = editor_check(project, terminal, mode, project / "Client.lean")
            checks(f"project module Lake at {height}: {mode} engine withholds the number",
                   result.returncode in (0, 3) and withheld(result.stdout + result.stderr, "Lake"), said(result))
    checks.done("a toolchain library by its place, and a project module of the same name")


def answers(checks, label, result, accept, status=0):
    """Record that a command ended with this status and that its text is accepted."""
    checks(label, result.returncode == status and accept(result.stdout + result.stderr), said(result))


def toolchain_names(work, stage, tc, terminal):
    """A project module with a toolchain library's name, or with a name below it, is the project's."""
    checks = Checks("toolchain-names")
    lake = stage / "bin/lake"
    for module in ("Lake.Heights", "LeanChecker", "LeanIR.Heights"):
        source = f"import {module}\n" + BASE + HEIGHT
        project = lake_project(work / f"named-{module}", {
            "lakefile.toml": libraries("Client"), "Client.lean": source, "Outside.lean": source,
            "Wide.lean": "import Lean\n" + DOC})
        compile_height(project, tc, module, 4)
        answers(checks, f"{module} at 4: build", attempt(project, lake, "build", "Client"),
                lambda text: reports(text, 4))
        compile_height(project, tc, module, 5)
        for args in (("build", "Client"), ("lean", "Outside.lean")):
            answers(checks, f"{module} at 5: --no-build {args[0]} names it", attempt(project, lake, "--no-build", *args),
                    lambda text: withheld(text, module), 3)
        answers(checks, f"{module} at 5: lean", attempt(project, lake, "lean", "Outside.lean"),
                lambda text: reports(text, 5))
    # The toolchain's own modules do not read the project's file, so they stay the toolchain's.
    answers(checks, "import Lean beside a project module", attempt(project, lake, "--no-build", "lean", "Wide.lean"),
            lambda text: reports(text, 4))
    project = lake_project(work / "named-declared", {
        "lakefile.toml": libraries("Lake", "Client"), "Client.lean": "import Lake\n" + BASE + HEIGHT})
    for height, *flags in ((4,), (5,), (5, "--no-build")):
        (project / "Lake.lean").write_text(f"def height : Nat := {height}\n")
        answers(checks, f"declared module Lake at {height}: {' '.join((*flags, 'build'))}",
                attempt(project, lake, *flags, "build", "Client"), lambda text: reports(text, height))
    checks.done("project modules in the names of toolchain libraries")


def untracked_chains(work, stage, tc, terminal):
    """An untracked module compiled against another project module is refused, since no job can renew it."""
    checks = Checks("untracked-chains")
    lake = stage / "bin/lake"
    use = USE.replace("Wrapper", "Middle")
    project = lake_project(work / "chain", {
        "lakefile.toml": libraries("Alias", "Inside", "Base"), "Alias.lean": ALIAS,
        "Base.lean": "def height : Nat := 5\n", "Inside.lean": use, "Outside.lean": use,
        "Plain.lean": "import Middle\n#eval builtHeight\n",
        "Through.lean": "import Middle\nimport Shape\n#part builtHeight\n"})

    def refused(state, below, *routes):
        """Without a build Middle is named, and with one the module below it too."""
        for args in routes:
            answers(checks, f"{state}: --no-build {args[0]}", attempt(project, lake, "--no-build", *args),
                    lambda text: withheld(text, "Middle"), 3)
            answers(checks, f"{state}: {args[0]}", attempt(project, lake, *args),
                    lambda text: withheld(text, "Middle") and f"compiled against {below}" in text, 1)

    outside = ("lean", "Outside.lean")
    compile_height(project, tc, "Dimensions", 4)
    compile_module(project, tc, "Middle", WRAPPER.format("Dimensions"))
    refused("unchanged", "Dimensions", outside)
    compile_height(project, tc, "Dimensions", 5)
    refused("changed", "Dimensions", outside, ("build", "Inside"), ("setup-file", "Outside.lean"))
    for mode in ("embedded", "supervised"):
        result = editor_check(project, terminal, mode, project / "Outside.lean")
        checks(f"changed: {mode} engine", result.returncode in (0, 3)
               and withheld(result.stdout + result.stderr, "Middle"), said(result))
    result = attempt(project, lake, "lean", "Plain.lean")
    checks("a file without the command is ordinary", (result.returncode, result.stdout) == (0, "4\n"), said(result))
    run(project, lake, "build", "Base")
    compile_module(project, tc, "Middle", WRAPPER.format("Base"))
    refused("over a declared module", "Base", outside)
    # With a job for every module the same file is measured, and measured again after an edit.
    (project / "Middle.lean").write_text(WRAPPER.format("Base"))
    (project / "lakefile.toml").write_text(libraries("Alias", "Inside", "Base", "Middle"))
    for height in (4, 5):
        (project / "Base.lean").write_text(f"def height : Nat := {height}\n")
        for flags in ((), ("--no-build",)):
            answers(checks, f"declared at {height}: {' '.join((*flags, 'lean'))}",
                    attempt(project, lake, *flags, *outside), lambda text: reports(text, height))
    # The command itself can come through an untracked module.
    compile_module(project, tc, "Shape", ALIAS, path=[stage / "lean-libs" / name for name in ("cadview", "leancad")])
    answers(checks, "command through an untracked module: --no-build lean",
            attempt(project, lake, "--no-build", "lean", "Through.lean"), lambda text: withheld(text, "Shape"), 3)
    answers(checks, "command through an untracked module: lean",
            attempt(project, lake, "lean", "Through.lean"),
            lambda text: withheld(text, "Shape") and "compiled against CadView" in text, 1)
    checks.done("untracked modules over other modules, and the same modules once declared")


def outer_path(work, stage, tc, terminal):
    """Untracked modules in the folder of a dependency and on the caller's LEAN_PATH are followed too."""
    checks = Checks("outer-path")
    lake = stage / "bin/lake"
    project = lake_project(work / "outer", {
        "lakefile.toml": libraries("Alias", "Inside") + '[[require]]\nname = "extra"\npath = "extra"\n',
        "Alias.lean": ALIAS, "Inside.lean": USE, "Outside.lean": USE,
        "Far.lean": "import Heights\nimport Alias\n#part height\n"})
    extra = lake_project(project / "extra", {
        "lakefile.toml": libraries("Wrapper", head='name = "extra"\n'), "Wrapper.lean": WRAPPER.format("Dimensions")})
    folder = work / "outer-heights"
    for height in (4, 5):
        compile_height(project, tc, "Dimensions", height, extra / ".lake/build/lib/lean")
        compile_height(project, tc, "Heights", height, folder)
        for place, name, args, env in (
            ("dependency", "Dimensions", ("lean", "Outside.lean"), None),
            ("dependency", "Dimensions", ("build", "Inside"), None),
            ("LEAN_PATH", "Heights", ("lean", "Far.lean"), {"LEAN_PATH": str(folder)}),
        ):
            if height == 5:
                answers(checks, f"{place}: --no-build {args[0]} over the old result",
                        attempt(project, lake, "--no-build", *args, env=env), lambda text: withheld(text, name), 3)
            answers(checks, f"{place} at {height}: {args[0]}", attempt(project, lake, *args, env=env),
                    lambda text: numbers(text, height))
    checks.done("untracked modules of a dependency and of LEAN_PATH")


def left_by_lake(work, stage, tc, terminal):
    """A compiled file that Lake built and that no job checks is refused, also where a build is allowed."""
    checks = Checks("left-by-lake")
    lake = stage / "bin/lake"
    use = "import {}\nimport Alias\n#part height\n"
    value = "def height : Nat := {}\n"

    def refused(project, state, name, remedy, *routes, env=None):
        """Status 3 without a build and 1 with one, the import and its remedy named, and no number."""
        for args in routes:
            for flags, status in ((("--no-build",), 3), ((), 1)):
                answers(checks, f"{state}: {' '.join((*flags, *args))}",
                        attempt(project, lake, *flags, *args, env=env),
                        lambda text: withheld(text, name) and remedy in text, status)

    def measured_at_five(project, state, env=None):
        """With a job for the import the project is measured, and the new height is read."""
        answers(checks, f"{state}: build", attempt(project, lake, "build", "Inside", env=env),
                lambda text: numbers(text, 5))
        for flags in ((), ("--no-build",)):
            answers(checks, f"{state}: {' '.join((*flags, 'lean'))}",
                    attempt(project, lake, *flags, "lean", "Outside.lean", env=env), lambda text: reports(text, 5))

    # The root of an executable: Lake builds it for the program, never for an import.
    program = '[[lean_exe]]\nname = "show"\nroot = "Show"\n'
    project = lake_project(work / "root", {
        "lakefile.toml": libraries("Alias", "Inside", "Middle", "Plain") + program, "Alias.lean": ALIAS,
        "Show.lean": value.format(4) + "def main : IO Unit := pure ()\n",
        "Inside.lean": use.format("Show"), "Outside.lean": use.format("Show"),
        "Middle.lean": "import Show\ndef middle : Nat := height\n",
        "Through.lean": "import Middle\nimport Alias\n#part middle\n",
        "Plain.lean": "import Show\n#eval height\n"})
    run(project, lake, "build", "+Show")
    for height in (4, 5):
        (project / "Show.lean").write_text(value.format(height) + "def main : IO Unit := pure ()\n")
        refused(project, f"executable root at {height}", "Show", "root of an executable",
                ("lean", "Outside.lean"), ("build", "Inside"), ("setup-file", "Outside.lean"), ("lean", "Through.lean"))
    for mode in ("embedded", "supervised"):
        result = editor_check(project, terminal, mode, project / "Outside.lean")
        checks(f"executable root: {mode} engine", result.returncode in (0, 3)
               and withheld(result.stdout + result.stderr, "Show"), said(result))
    result = attempt(project, lake, "lean", "Plain.lean")
    checks("a file without the command reads the executable's root as before",
           (result.returncode, result.stdout) == (0, "4\n"), said(result))
    answers(checks, "a library without the command builds over the executable's root",
            attempt(project, lake, "build", "Plain"), lambda text: "untracked" not in text)
    (project / "lakefile.toml").write_text(libraries("Alias", "Inside", "Middle", "Plain", "Show") + program)
    measured_at_five(project, "the executable's root in a library")

    # An import whose letters differ in case from the module of the library.
    project = lake_project(work / "case", {
        "lakefile.toml": libraries("Alias", "Dimensions", "Inside"), "Alias.lean": ALIAS,
        "Dimensions.lean": value.format(4),
        "Inside.lean": use.format("dimensions"), "Outside.lean": use.format("dimensions")})
    run(project, lake, "build", "Dimensions")
    for height in (4, 5):
        (project / "Dimensions.lean").write_text(value.format(height))
        refused(project, f"other case at {height}", "dimensions", "`import Dimensions`",
                ("lean", "Outside.lean"), ("build", "Inside"), ("setup-file", "Outside.lean"))
    for name in ("Inside.lean", "Outside.lean"):
        (project / name).write_text(use.format("Dimensions"))
    measured_at_five(project, "the declared spelling")

    # The file system also takes an accented name in the other Unicode form for the module's file.
    composed, decomposed = "Gr\u00f6\u00dfe", "Gro\u0308\u00dfe"
    project = lake_project(work / "accent", {
        "lakefile.toml": libraries(composed, "Alias", "Inside"), "Alias.lean": ALIAS,
        f"{composed}.lean": value.format(4),
        "Inside.lean": use.format(f"\u00ab{decomposed}\u00bb"),
        "Outside.lean": use.format(f"\u00ab{decomposed}\u00bb")})
    run(project, lake, "build", composed)
    for height in (4, 5):
        (project / f"{composed}.lean").write_text(value.format(height))
        refused(project, f"other accent form at {height}", f"\u00ab{decomposed}\u00bb", f"`import {composed}`",
                ("lean", "Outside.lean"), ("build", "Inside"))
    for name in ("Inside.lean", "Outside.lean"):
        (project / name).write_text(use.format(composed))
    measured_at_five(project, "the declared accent form")

    # Globs that no longer cover a module of the library.
    globs = '[[lean_lib]]\nname = "Parts"\nglobs = ["{}"]\n'
    project = lake_project(work / "globs", {
        "lakefile.toml": libraries("Alias", "Inside") + globs.format("Parts.+"), "Alias.lean": ALIAS,
        "Inside.lean": use.format("Parts.Client"), "Outside.lean": use.format("Parts.Client")})
    (project / "Parts").mkdir()
    (project / "Parts/Size.lean").write_text(value.format(4))
    (project / "Parts/Client.lean").write_text("import Parts.Size\n")
    run(project, lake, "build", "Parts")
    (project / "lakefile.toml").write_text(libraries("Alias", "Inside") + globs.format("Parts.Client"))
    for height in (4, 5):
        (project / "Parts/Size.lean").write_text(value.format(height))
        refused(project, f"module outside the globs at {height}", "Parts.Size", "a build of Lake left",
                ("lean", "Outside.lean"), ("build", "Inside"))
    (project / "lakefile.toml").write_text(libraries("Alias", "Inside") + globs.format("Parts.+"))
    measured_at_five(project, "the globs widened again")

    # A file target writes the compiled file of a module and names its trace after the whole file.
    target = """import Lake
open Lake DSL
package computed
target dims pkg : System.FilePath := do
  let src \u2190 inputTextFile (pkg.dir / "gen" / "Dimensions.lean")
  let out := pkg.buildDir / "lib" / "lean" / "Dimensions.olean"
  buildFileAfterDep out src fun f => do
    createParentDirs out
    proc { cmd := (\u2190 getLean).toString, args := #["-o", out.toString, f.toString] }
lean_lib Alias
lean_lib Inside
"""
    project = lake_project(work / "target", {
        "lakefile.lean": target, "Alias.lean": ALIAS,
        "Inside.lean": use.format("Dimensions"), "Outside.lean": use.format("Dimensions")})
    (project / "gen").mkdir()
    (project / "gen/Dimensions.lean").write_text(value.format(4))
    run(project, lake, "build", "dims")
    for height in (4, 5):
        (project / "gen/Dimensions.lean").write_text(value.format(height))
        refused(project, f"file target at {height}", "Dimensions", "Dimensions.olean.trace",
                ("lean", "Outside.lean"), ("build", "Inside"))

    # A library taken off the lakefile leaves its compiled file, and so does another project's build
    # on the caller's LEAN_PATH.
    project = lake_project(work / "removed", {
        "lakefile.toml": libraries("Alias", "Dimensions", "Inside"), "Alias.lean": ALIAS,
        "Dimensions.lean": value.format(4), "Far.lean": use.format("Heights"), "Linked.lean": use.format("Heights"),
        "Inside.lean": use.format("Dimensions"), "Outside.lean": use.format("Dimensions")})
    other = lake_project(work / "other", {"lakefile.toml": libraries("Heights"), "Heights.lean": value.format(4)})
    run(project, lake, "build", "Dimensions")
    run(other, lake, "build", "Heights")
    (project / "lakefile.toml").write_text(libraries("Alias", "Inside", "Linked"))
    path = {"LEAN_PATH": str(other / ".lake/build/lib/lean")}
    for height in (4, 5):
        (project / "Dimensions.lean").write_text(value.format(height))
        (other / "Heights.lean").write_text(value.format(height))
        refused(project, f"removed library at {height}", "Dimensions", "a build of Lake left",
                ("lean", "Outside.lean"), ("build", "Inside"), ("setup-file", "Outside.lean"))
        refused(project, f"another project's build at {height}", "Heights", "a build of Lake left",
                ("lean", "Far.lean"), env=path)
    # A link in the project's build folder to that file: the trace lies beside the file itself.
    link = project / ".lake/build/lib/lean/Heights.olean"
    link.symlink_to(other / ".lake/build/lib/lean/Heights.olean")
    refused(project, "a link to another project's build", "Heights", "a build of Lake left",
            ("lean", "Far.lean"), ("build", "Linked"))
    link.unlink()

    # The remedy by removal: the file and the trace that the refusal names. A file compiled by hand
    # in its place is supplied, so a build measures with it and a run that may not build refuses.
    left = project / ".lake/build/lib/lean/Dimensions.olean"
    named = attempt(project, lake, "lean", "Outside.lean")
    checks("the refusal names the trace", str(left.with_suffix(".trace").resolve()) in named.stderr, said(named))
    left.unlink()
    left.with_suffix(".trace").unlink()
    compile_height(other, tc, "Dimensions", 5, left.parent)
    answers(checks, "compiled by hand: build", attempt(project, lake, "build", "Inside"),
            lambda text: numbers(text, 5))
    answers(checks, "compiled by hand: --no-build lean", attempt(project, lake, "--no-build", "lean", "Outside.lean"),
            lambda text: withheld(text, "Dimensions") and "Declare it in Lake" in text, 3)
    (project / "lakefile.toml").write_text(libraries("Alias", "Dimensions", "Inside"))
    measured_at_five(project, "the library declared again")
    checks.done("compiled files that Lake built and no job checks")


def library_change(work, stage, tc, terminal):
    """A module compiled without this installation's library is repeated by a build and refused without one.

    The recorded value is that of this installation's identity, which the list of its files gives,
    so that other files give another one. The stock Lake stands in for another installation: over a
    copy of the bundled files in the project's build folder it compiles the module, and records
    nothing of the installation.
    """
    checks = Checks("library-change")
    lake = stage / "bin/lake"
    client = "import Parts\n" + BASE + BLOCK.format("(Surd.ofRat (wall : Rat))")
    project = lake_project(work / "library", {
        "lakefile.toml": libraries("Parts", "Alias", "Inside", "Client", "Plain"),
        "Parts.lean": "import CadView\ndef wall : Nat := 5\n", "Alias.lean": ALIAS,
        "Inside.lean": "import Parts\nimport Alias\n#part wall\n", "Client.lean": client, "Outside.lean": client,
        "Plain.lean": "def plain : Nat := 1\n"})

    def inputs(module):
        """The labels of the inputs in the trace of a module."""
        trace = json.loads((project / f".lake/build/lib/lean/{module}.trace").read_text())
        return [row[0] for row in trace["inputs"]]

    answers(checks, "fresh build", attempt(project, lake, "build", "Client", "Inside", "Plain"),
            lambda text: "Built Parts" in text)
    for module in ("Parts", "Alias", "Inside", "Client"):
        checks(f"{module} records the library", "installed CAD library" in inputs(module), str(inputs(module)))
    listed = capture(ROOT, tc / "bin/lake", "env", tc / "bin/lean", "--run", "scripts/CadInventory.lean")
    identity = hashlib.sha256(listed.stdout.splitlines()[1].encode()).hexdigest()
    (work / "Hashed.lean").write_text(
        "import Lake.Build.Trace\nimport Lean.Data.Json\ndef main (args : List String) : IO Unit :=\n"
        "  IO.println (Lean.toJson (Lake.pureHash args.head!)).compress\n")
    expected = json.loads(capture(work, tc / "bin/lean", "--run", "Hashed.lean", identity).stdout)
    trace = json.loads((project / ".lake/build/lib/lean/Parts.trace").read_text())
    recorded = dict(row[:2] for row in trace["inputs"]).get("installed CAD library")
    checks("the record is that of this installation's identity", recorded == expected,
           f"recorded {recorded}, {expected} for {identity}")
    checks("a module over no bundled module records none", "installed CAD library" not in inputs("Plain"),
           str(inputs("Plain")))
    modules = project / ".lake/build/lib/lean"
    copies = []
    for folder in ("cadview", "leancad"):
        for entry in (stage / "lean-libs" / folder).iterdir():
            copies.append(modules / entry.name)
            run(project, "cp", "-cR", entry, copies[-1])
    run(project, tc / "bin/lake", "build", "Parts", "Alias")
    for copy in copies:
        shutil.rmtree(copy) if copy.is_dir() else copy.unlink()
    checks("the stock Lake records none", "installed CAD library" not in inputs("Parts"), str(inputs("Parts")))
    for args in (("build", "Parts"), ("build", "Client"), ("build", "Inside"), ("lean", "Outside.lean"),
                 ("setup-file", "Outside.lean")):
        answers(checks, f"--no-build {' '.join(args)} over the other build",
                attempt(project, lake, "--no-build", *args), silent, 3)
    answers(checks, "a module over no bundled module is up to date",
            attempt(project, lake, "--no-build", "build", "Plain"), silent)
    for file in ("Client", "Inside"):
        answers(checks, f"build {file} repeats the modules below it", attempt(project, lake, "build", file),
                lambda text: numbers(text, 5))
    checks("the library is recorded again", "installed CAD library" in inputs("Parts"), str(inputs("Parts")))
    answers(checks, "--no-build lean after the build",
            attempt(project, lake, "--no-build", "lean", "Outside.lean"), lambda text: reports(text, 5))
    checks.done("modules compiled without the installed library's identity")


def meta_closure(work, stage, tc, terminal):
    """Code that runs while a module is compiled is part of its trace below a measurement.

    Lake's own trace of a module of the module system can leave such code out, so that an old height
    would stay. `Wrapper` states a `meta import all` itself. `Chain` reaches one through a plain
    `import all`, in a fetched package. A fetched package without the statement keeps its traces. In
    the last project compilation runs after elaboration, where an `import all` alone leaves code out.
    """
    checks = Checks("meta-closure")
    lake, stock = stage / "bin/lake", tc / "bin/lake"
    wrapper = ("module\npublic meta import Lean\n{}def pick : Nat := by\n  first\n"
               "  | run_tac guard ({} == 4)\n    exact 4\n  | exact 5\n"
               "public def builtHeight : Nat := pick\n")
    client = "import {}\n" + BASE + BLOCK.format("(Surd.ofRat (builtHeight : Rat))")
    base = "module\npublic def baseHeight : Nat := {}\n"
    height = "module\npublic def height : Nat := {}\n"

    def package(name, files, *libs):
        """A package that the project fetches with git."""
        folder = lake_project(work / name, {"lakefile.toml": libraries(*libs, head=f'name = "{name}"\n')})
        for file, text in files.items():
            (folder / file).parent.mkdir(exist_ok=True)
            (folder / file).write_text(text)
        run(folder, "git", "init", "-q", "-b", "main")
        run(folder, "git", "add", "-A")
        run(folder, "git", "-c", "user.name=test", "-c", "user.email=test@example.invalid", "commit", "-qm", name)
        return f'[[require]]\nname = "{name}"\ngit = "{folder}"\nrev = "main"\n'

    requires = package("loud", {
        "Base0.lean": base.format(4),
        "D.lean": "module\nimport Base0\npublic def dHeight : Nat := baseHeight\n",
        "P.lean": "module\nmeta import all D\nmeta def pHeight : Nat := dHeight\n"}, "Base0", "D", "P")
    requires += package("quiet", {
        "Still/Base.lean": "module\npublic def stillBase : Nat := 1\n",
        "Still.lean": "module\nimport all Still.Base\npublic def still : Nat := 1\n"}, "Still")
    project = lake_project(work / "meta", {
        "lakefile.toml": libraries("Dimensions", "Parts", "Wrapper", "Chain", "Client", "Other") + requires,
        "Dimensions.lean": height.format(4),
        "Parts.lean": "module\nimport Dimensions\npublic def partHeight : Nat := height\n",
        "Wrapper.lean": wrapper.format("meta import all Parts\n", "partHeight"),
        "Chain.lean": wrapper.format("import all P\nimport Still\n", "pHeight"),
        "Client.lean": client.format("Wrapper"), "Outside.lean": client.format("Wrapper"),
        "Other.lean": client.format("Chain"), "Beyond.lean": client.format("Chain")})
    fetched = project / ".lake/packages"
    pairs = (("the statement in the header", "Client", "Outside.lean", "Wrapper"),
             ("the statement below, in a fetched package", "Other", "Beyond.lean", "P"))

    def complete(path):
        """Whether the trace of a module holds the compiled code of its imports."""
        trace = json.loads(path.with_suffix(".trace").read_text())
        return "imports with their compiled code" in [row[0] for row in trace["inputs"]]

    run(project, stock, "build", "Wrapper", "Chain")
    quiet = snapshot(fetched / "quiet/.lake/build")
    for state, module, outside, _ in pairs:
        answers(checks, f"{state}: build", attempt(project, lake, "build", module),
                lambda text: numbers(text, 4))
        answers(checks, f"{state}: lean", attempt(project, lake, "lean", outside),
                lambda text: reports(text, 4))
    checks("a fetched package without the statement is not compiled again",
           snapshot(fetched / "quiet/.lake/build") == quiet)
    built = project / ".lake/build/lib/lean"
    for module in (built / "Wrapper", built / "Chain", fetched / "loud/.lake/build/lib/lean/P"):
        checks(f"{module.name} records the compiled code", complete(module))
    for module in (built / "Parts", fetched / "quiet/.lake/build/lib/lean/Still"):
        checks(f"{module.name} keeps the trace of Lake", not complete(module))

    (project / "Dimensions.lean").write_text(height.format(5))
    (fetched / "loud/Base0.lean").write_text(base.format(5))
    run(project, stock, "build", "Parts", "+P")
    for state, module, outside, stale in pairs:
        result = attempt(project, lake, "--no-build", "setup-file", outside)
        named = [line for line in result.stderr.splitlines() if line.startswith("\u2716 [")]
        checks(f"{state}: --no-build setup-file names the stale module",
               any(line.endswith(f"Building {stale}") for line in named), said(result))
        for args in (("build", module), ("lean", outside), ("setup-file", outside)):
            answers(checks, f"{state}: --no-build {' '.join(args)} after the change",
                    attempt(project, lake, "--no-build", *args), silent, 3)
        for mode in ("embedded", "supervised"):
            result = editor_check(project, terminal, mode, project / outside)
            checks(f"{state}: {mode} engine after the change",
                   result.returncode in (0, 3) and silent(result.stdout + result.stderr), said(result))
    for state, module, outside, _ in pairs:
        answers(checks, f"{state}: build after the change", attempt(project, lake, "build", module),
                lambda text: numbers(text, 5))
        answers(checks, f"{state}: --no-build lean after the build",
                attempt(project, lake, "--no-build", "lean", outside), lambda text: reports(text, 5))
    checks("a fetched package without the statement is still not compiled again",
           snapshot(fetched / "quiet/.lake/build") == quiet)

    # A build that measures nothing keeps the trace of Lake, also over changed code. A file outside
    # the targets that measures is still refused without a build.
    run(project, lake, "build", "Wrapper", "Chain")
    (project / "Dimensions.lean").write_text(height.format(4))
    (fetched / "loud/Base0.lean").write_text(base.format(4))
    run(project, lake, "build", "Wrapper", "Chain")
    for state, module, outside, _ in pairs:
        answers(checks, f"{state}: --no-build lean after builds of the wrappers alone",
                attempt(project, lake, "--no-build", "lean", outside), silent, 3)
        result = attempt(project, lake, "--no-build", "setup-file", outside)
        given = [line.partition(": ")[2] for line in result.stderr.splitlines()
                 if line.startswith("To rebuild what this file imports: ")]
        checks(f"{state}: --no-build setup-file gives one command", len(given) == 1, said(result))
        # The options that chose what Lake loaded are in the command: here another configuration
        # file, a setting of it and a file of package overrides.
        shutil.copy(project / "lakefile.toml", project / "renamed.toml")
        (project / "overrides.json").write_text('{"version": "1.1.0", "packages": []}\n')
        chosen = attempt(project, lake, "-f", "renamed.toml", "-K", "mark=1", "--packages", "overrides.json",
                         "--no-build", "setup-file", outside)
        kept = [line.partition(": ")[2] for line in chosen.stderr.splitlines()
                if line.startswith("To rebuild what this file imports: ")]
        words = f"-f 'renamed.toml' -K 'mark=1' --packages '{(project / 'overrides.json').resolve()}' lean"
        checks(f"{state}: the command keeps the options of the run",
               len(kept) == 1 and words in kept[0], said(chosen))
        # An editor's settings lookup names the pinned toolchain, whose `lake` cannot build over CadView.
        lookup = attempt(project, settings_entry(terminal), "--settings", tc, outside)
        checks(f"{state}: the editor's lookup names the module and gives no command",
               lookup.returncode == 3 and "\u2716 [" in lookup.stderr and "To rebuild" not in lookup.stderr,
               said(lookup))
        if given:
            answers(checks, f"{state}: the command reads the changed code",
                    attempt(work, "/bin/sh", "-c", given[0]), lambda text: reports(text, 4))
        if kept:
            answers(checks, f"{state}: the command with the options runs and reads the changed code",
                    attempt(work, "/bin/sh", "-c", kept[0]), lambda text: reports(text, 4))
        # The private Lake of an editor's command keeps the folder it is run in and Lake's status.
        inside = attempt(project, settings_entry(terminal), "--lake", tc, "env", "/bin/sh", "-c", "pwd -P; exit 7")
        checks(f"{state}: --lake runs in the folder of the call and ends as Lake does",
               inside.returncode == 7 and inside.stdout.split() == [str(project.resolve())], said(inside))

    head = 'name = "computed"\nleanOptions = {compiler.postponeCompile = true}\n'
    inline = "module\n@[inline] public def height : Nat := {}\n"
    project = lake_project(work / "postponed", {
        "lakefile.toml": libraries("Dimensions", "Parts", "Wrapper", "Pick", "Client", head=head),
        "Dimensions.lean": inline.format(4),
        "Parts.lean": "module\nimport Dimensions\npublic def partHeight : Nat := 1\n",
        "Wrapper.lean": "module\nimport all Parts\npublic def wrapperHeight : Nat := height\n",
        "Pick.lean": wrapper.format("meta import Wrapper\n", "wrapperHeight"),
        "Client.lean": client.format("Pick"), "Outside.lean": client.format("Pick")})
    state = "compilation after elaboration"
    answers(checks, f"{state}: build", attempt(project, lake, "build", "Client"), lambda text: numbers(text, 4))
    (project / "Dimensions.lean").write_text(inline.format(5))
    answers(checks, f"{state}: build after the change", attempt(project, lake, "build", "Client"),
            lambda text: numbers(text, 5))
    answers(checks, f"{state}: --no-build lean after the build",
            attempt(project, lake, "--no-build", "lean", "Outside.lean"), lambda text: reports(text, 5))
    checks.done("compiled code that runs at compilation in the trace")


def running_engine(work, stage, tc, terminal):
    """An engine that runs on asks the application's Lake about the next file, whatever else changed.

    `Wrapper` ran the code of `Dimensions` while it was compiled. The stock Lake keeps it after a change
    there, and only the application's Lake knows that it is old. A folder with the name of the library
    and a module in it is enough for a copy of the project's own. The engine that runs still has the
    library of the application then, and the stock Lake must not answer for it.
    """
    checks = Checks("running-engine")
    lake, stock = stage / "bin/lake", tc / "bin/lake"
    height = "module\npublic def height : Nat := {}\n"
    for mode in ("embedded", "supervised"):
        for state, own in (("no copy in the project", False), ("a copy in the project", True)):
            label = f"{mode}, {state}"
            project = lake_project(work / f"running-{mode}-{own}", {
                "lakefile.toml": libraries("Dimensions", "Parts", "Wrapper"),
                "Dimensions.lean": height.format(4),
                "Parts.lean": "module\nimport Dimensions\npublic def partHeight : Nat := height\n",
                "Wrapper.lean": "module\npublic meta import Lean\nmeta import all Parts\n"
                                "def pick : Nat := by\n  first\n  | run_tac guard (partHeight == 4)\n    exact 4\n"
                                "  | exact 5\npublic def builtHeight : Nat := pick\n",
                "Outside.lean": "import Wrapper\n" + BASE + BLOCK.format("(Surd.ofRat (builtHeight : Rat))")})
            ready, release = project / "ready", project / "release"
            first, outside = project / "First.lean", project / "Outside.lean"
            first.write_text(waiting_command(DOC, ready, release))
            answers(checks, f"{label}: the application's Lake", attempt(project, lake, "lean", outside),
                    lambda text: reports(text, 4))
            answers(checks, f"{label}: a new engine after it", editor_check(project, terminal, mode, outside),
                    lambda text: reports(text, 4))
            run(project, stock, "build", "Wrapper")
            args = [terminal / "ideil-engine", "--engine", mode, "--timeout", "60000", "--diags", first,
                    "--then", outside]
            with subprocess.Popen(args, cwd=project, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE) as child:
                end = time.monotonic() + 60
                while not ready.exists() and child.poll() is None and time.monotonic() < end:
                    time.sleep(0.02)
                (project / "Dimensions.lean").write_text(height.format(5))
                run(project, stock, "build", "Wrapper")
                if own:
                    (project / "cadview").mkdir()
                    (project / "cadview/Basic.lean").write_text("")
                release.touch()
                out, err = child.communicate(timeout=120)
            result = subprocess.CompletedProcess(args, child.returncode, out, err)
            reason = "this project has its own CadView" if own else "Wrapper"
            checks(f"{label}: no number over the old module, and the reason",
                   ready.exists() and silent(out + err) and reason in out + err, said(result))
    checks.done("a running engine and the next file, over a module that only the application's Lake knows as old")


def setup_header(work, stage, tc, terminal):
    """The header that a caller gives setup-file decides what is checked, not the file on disk."""
    checks = Checks("setup-header")
    lake, stock = stage / "bin/lake", tc / "bin/lake"
    project = lake_project(work / "header", {
        "lakefile.toml": libraries("Wrapper", "Alias", "Inside"), "Wrapper.lean": WRAPPER.format("Dimensions"),
        "Alias.lean": ALIAS, "Inside.lean": USE, "Bare.lean": "import Wrapper\n",
        "Values.lean": "import Wrapper\n#eval height\n#eval builtHeight\n"})

    def header(*modules):
        """The JSON form of a header."""
        return json.dumps({"isModule": False, "imports": [
            {"module": name, "importAll": False, "isExported": True, "isMeta": False} for name in ("Init", *modules)]})

    full = header("Wrapper", "Alias")
    compile_height(project, tc, "Dimensions", 4)
    run(project, lake, "build", "Wrapper", "Alias")
    for height, label, args, stdin in (
        (5, "header as an argument", ("Bare.lean", full), None),
        (4, "header on standard input", ("Bare.lean", "-"), full + "\n"),
        (5, "header of a file that is not saved yet", ("New.lean", full), None),
    ):
        compile_height(project, tc, "Dimensions", height)
        answers(checks, f"{label}: --no-build", attempt(project, lake, "--no-build", "setup-file", *args, stdin=stdin),
                lambda text: withheld(text, "Dimensions"), 3)
        answers(checks, f"{label}: the editor's lookup",
                attempt(project, settings_entry(terminal), "--settings", tc, *args, stdin=stdin),
                lambda text: withheld(text, "Dimensions"), 3)
        result = attempt(project, lake, "setup-file", *args, stdin=stdin)
        arts = json.loads(result.stdout or "{}").get("importArts", {})
        answers(checks, f"{label}: setup names the wrapper", result, lambda text: "Wrapper" in arts and silent(text))
        now = run(project, lake, "env", "lean", "Values.lean").split()
        checks(f"{label}: the wrapper now holds the new height", now == [str(height)] * 2, f"Values reads {now}")
    run(project, stock, "build", "Wrapper")
    for label, args in (("a header without the command", ("Inside.lean", header("Wrapper"))),
                        ("a file without the command", ("Bare.lean",))):
        ours, theirs = (attempt(project, tool, "--no-build", "setup-file", *args) for tool in (lake, stock))
        checks(f"{label}: as the stock Lake", ours.returncode == theirs.returncode == 0
               and json.loads(ours.stdout) == json.loads(theirs.stdout), f"{said(ours)}; stock {said(theirs)}")
    checks.done("headers given to setup-file")


def advised(text):
    """The command that an editor's warning gives for a shell, or nothing."""
    found = re.search(r"run in a terminal: (cd .* lean '.*?\.lean')", text)
    return found.group(1) if found else None


def stale_advice(checks, work, project, terminal, file, module, height):
    """Both editors withhold the number, name the module and give a command that brings it back.

    The command is run as a user pastes it, from another folder.
    """
    command = None
    for mode in ("embedded", "supervised"):
        result = editor_check(project, terminal, mode, project / file)
        out = result.stdout + result.stderr
        command = advised(out)
        checks(f"{mode} {file}: names {module} and the private Lake",
               silent(out) and f"imports not built: {module}; run in a terminal: " in out and command is not None,
               said(result))
    if command is None:
        return
    pasted = attempt(work, "/bin/sh", "-c", command)
    checks(f"the advised command for {file} succeeds", pasted.returncode == 0, f"{command}: {said(pasted)}")
    for mode in ("embedded", "supervised"):
        answers(checks, f"{mode} {file}: the number after the command",
                editor_check(project, terminal, mode, project / file), lambda text: reports(text, height))


def stale_names(work, stage, tc, terminal):
    """An editor names the import that is out of date, not the app's library, and advises what works.

    The stock Lake is enough for a module that leads to no bundled module. The private one is needed
    for a module over the bundled CadView, also when the module that is out of date is below it, and
    for a wrapper whose trace holds the compiled code of its imports. Build (F7) is the advice for a
    module over CadView among the default targets, since Build runs the private Lake for it. That build
    leaves the wrapper as it is, so the advice for the wrapper stays the command.
    """
    checks = Checks("stale-names")
    names = ("Dimensions", "Below", "Parts", "Base", "Mid", "Wrapper", "Client", "Outside", "Chained")
    lake = stage / "bin/lake"
    wrapper = ("module\npublic meta import Lean\nmeta import all Mid\ndef pick : Nat := by\n  first\n"
               "  | run_tac guard (midHeight == 4)\n    exact 4\n  | exact 5\n"
               "public def builtHeight : Nat := pick\n")
    project = lake_project(work / "it's a $stale one", {
        "lakefile.toml": libraries(*names),
        "Dimensions.lean": "def height : Nat := 4\n", "Below.lean": "def below : Nat := 4\n",
        "Parts.lean": "import CadView\nimport Below\ndef wall : Nat := below\n",
        "Base.lean": "module\npublic def baseHeight : Nat := 4\n",
        "Mid.lean": "module\nimport Base\npublic def midHeight : Nat := baseHeight\n",
        "Wrapper.lean": wrapper,
        "Chained.lean": "import CadView\nimport Wrapper\nopen LeanKernel Solid\n"
                        + BLOCK.format("(Surd.ofRat (builtHeight : Rat))"),
        "Client.lean": "import CadView\nimport Dimensions\nopen LeanKernel Solid\n"
                       + BLOCK.format("(Surd.ofRat (height : Rat))"),
        "Outside.lean": "import CadView\nimport Parts\nopen LeanKernel Solid\n"
                        + BLOCK.format("(Surd.ofRat (wall : Rat))")})
    run(project, lake, "build", "Dimensions", "Parts", "Chained")
    (project / "Dimensions.lean").write_text("def height : Nat := 5\n")
    for mode in ("embedded", "supervised"):
        result = editor_check(project, terminal, mode, project / "Client.lean")
        out = result.stdout + result.stderr
        checks(f"{mode} Client.lean: names Dimensions and the stock Lake",
               silent(out) and "imports not built: Dimensions" in out and "lake build Dimensions" in out
               and advised(out) is None, said(result))
    run(project, tc / "bin/lake", "build", "Dimensions")
    for mode in ("embedded", "supervised"):
        answers(checks, f"{mode} Client.lean: the number after the stock Lake's build",
                editor_check(project, terminal, mode, project / "Client.lean"), lambda text: reports(text, 5))
    (project / "Below.lean").write_text("def below : Nat := 5\n")
    stale_advice(checks, work, project, terminal, "Outside.lean", "Below", 5)
    (project / "Parts.lean").write_text("import CadView\nimport Below\ndef wall : Nat := below - 1\n")
    stale_advice(checks, work, project, terminal, "Outside.lean", "Parts", 4)
    (project / "lakefile.toml").write_text(
        libraries(*names, head='name = "computed"\ndefaultTargets = ["Parts", "Wrapper"]\n'))
    (project / "Parts.lean").write_text("import CadView\nimport Below\ndef wall : Nat := below + 1\n")
    for mode in ("embedded", "supervised"):
        result = editor_check(project, terminal, mode, project / "Outside.lean")
        out = result.stdout + result.stderr
        checks(f"{mode} Outside.lean: names Parts and Build",
               silent(out) and "imports not built: Parts; run build (F7)" in out and advised(out) is None,
               said(result))
    build = ((terminal / "ideil-engine").resolve().parent / "cad-entry", "--lake", tc, "build", "--no-ansi")
    run(project, *build)
    for mode in ("embedded", "supervised"):
        answers(checks, f"{mode} Outside.lean: the number after the private Lake's build",
                editor_check(project, terminal, mode, project / "Outside.lean"), lambda text: reports(text, 6))
    # Both builds of the default targets leave the wrapper as it was built, over the changed code.
    (project / "Base.lean").write_text("module\npublic def baseHeight : Nat := 5\n")
    run(project, tc / "bin/lake", "build", "Wrapper")
    run(project, *build)
    stale_advice(checks, work, project, terminal, "Chained.lean", "Wrapper", 5)
    checks.done("out-of-date imports named, with advice that works")


def other_installation(work, stage, tc, terminal):
    """An editor measures nothing over a module of another installation of the library.

    The other installation's CadView has one definition more, and a module picks its number by it,
    as it would after an update of the installed library. The stock Lake builds that module over a
    copy of the other installation's files, and records nothing of this installation.
    """
    checks = Checks("other-installation")
    lake = stage / "bin/lake"
    wall = ("import CadView\ndef wall : Nat := by\n  first\n  | guard_expr CadView.sampleWall =~ 5\n"
            "    exact 5\n  | exact 4\n")
    project = lake_project(work / "installations", {
        "lakefile.toml": libraries("Parts", "Client"), "Parts.lean": wall,
        "Client.lean": "import Parts\n" + BASE + BLOCK.format("(Surd.ofRat (wall : Rat))"),
        "Values.lean": "import Parts\n#eval wall\n"})

    def values():
        """The number that the compiled module holds."""
        return run(project, lake, "env", "lean", "Values.lean").split()

    run(project, lake, "build", "Parts")
    checks("this installation picks 4", values() == ["4"], str(values()))
    modules = project / ".lake/build/lib/lean"
    shutil.rmtree(modules)
    modules.mkdir()
    copies = []
    for folder in ("cadview", "leancad"):
        for entry in (stage / "lean-libs" / folder).iterdir():
            copies.append(modules / entry.name)
            run(project, "cp", "-cR", entry, copies[-1])
    (modules / "CadView.olean").unlink()
    compile_module(project, tc, "CadView",
                   (ROOT / "cadview/CadView.lean").read_text() + "def CadView.sampleWall : Nat := 5\n")
    run(project, tc / "bin/lake", "build", "Parts")
    for copy in copies:
        shutil.rmtree(copy) if copy.is_dir() else copy.unlink()
    checks("the other installation picked 5", values() == ["5"], str(values()))
    stale_advice(checks, work, project, terminal, "Client.lean", "Parts", 4)
    checks.done("modules of another installation refused by both editors")


def own_leancad(work, stage, tc, terminal):
    """In a project with its own leancad a file imports LeanKernel beside CadView, or nothing is measured."""
    checks = Checks("own-leancad")
    lake = stage / "bin/lake"
    project = lake_project(work / "own", {
        "lakefile.toml": libraries("Client", "Beside") + '[[require]]\nname = "leancad"\npath = "leancad"\n',
        "Client.lean": DOC, "Beside.lean": "import LeanKernel\n" + DOC})
    (project / "leancad").mkdir()
    for name in ("LeanKernel", "LeanKernel.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", ".lake"):
        run(project, "cp", "-cR", ROOT / ".lake/packages/leancad" / name, project / "leancad")

    def named(text):
        """No number, and the import that the file lacks."""
        return silent(text) and "LeanKernel" in text and "Import it beside CadView and rebuild." in text

    def approximate(text):
        """The right numbers with the weaker label, since this leancad is not the installation's."""
        return numbers(text, 4) and "exact, not proved" not in text

    for args in (("lean", "Client.lean"), ("build", "Client")):
        answers(checks, f"--no-build {args[0]} names LeanKernel", attempt(project, lake, "--no-build", *args), named, 3)
        answers(checks, f"{args[0]} names LeanKernel", attempt(project, lake, *args), named, 1)
    for flags in ((), ("--no-build",)):
        answers(checks, f"{' '.join((*flags, 'lean'))} with both imports",
                attempt(project, lake, *flags, "lean", "Beside.lean"), approximate)
    checks.done("a project with its own leancad")


def document_spellings(work, stage, tc, terminal):
    """Every spelling of one file has the settings of its own project, and of no other."""
    checks = Checks("document-spellings")
    lake = stage / "bin/lake"
    base = work / "spelled"
    loose = base / "loose"
    loose.mkdir(parents=True)
    free = DOC + "theorem ok (x : α) : x = x := rfl\n"
    (loose / "Free.lean").write_text(free)

    def configure(project, implicit):
        """The one Lake option that decides whether the theorem elaborates."""
        (project / "lakefile.toml").write_text(
            libraries("Size", "Client", "Free",
                      head=f'name = "spelled"\n[leanOptions]\nautoImplicit = {str(implicit).lower()}\n'))

    one, two = base / "one", base / "two"
    for project, implicit in ((one, False), (two, True)):
        project.mkdir()
        shutil.copy(ROOT / "lean-toolchain", project)
        configure(project, implicit)
        (project / "Size.lean").write_text("def size := 1\n")
        (project / "Client.lean").write_text("import Size\n" + free)
        (project / "Free.lean").write_text(free)
        run(project, lake, "build", "Size")

    def short(path):
        """The spelling of a file under /tmp that does not name /private."""
        text = str(path)
        assert text.startswith("/private/tmp/") and os.path.samefile(text.removeprefix("/private"), path), text
        return text.removeprefix("/private")

    spellings = (("physical path", str(one / "Client.lean")), ("Client.lean", "Client.lean"),
                 ("./Client.lean", "./Client.lean"), ("/tmp path", short(one / "Client.lean")))

    def accepted(result, implicit):
        """The exact report, under the project's own implicit-variable setting."""
        text = result.stdout + result.stderr
        setting = "Unknown identifier" not in text if implicit else "Unknown identifier" in text and "α" in text
        return result.returncode == 0 and reports(text, 4) and setting and "project:" not in text

    def every_spelling(mode, stage_name, implicit):
        """One project state under all four spellings, compared with the physical path."""
        first = None
        for name, file in spellings:
            result = editor_check(one, terminal, mode, file)
            checks(f"{mode}, {stage_name}, {name}: report and settings", accepted(result, implicit), said(result))
            first = result.stdout if first is None else first
            checks(f"{mode}, {stage_name}, {name}: the same text as the physical path", result.stdout == first,
                   said(result))

    for mode in ("embedded", "supervised"):
        every_spelling(mode, "autoImplicit off", False)
        for name, cwd, prior, later, implicit in (
            ("one then two, physical paths", one, one / "Client.lean", two / "Client.lean", True),
            ("two then one, physical paths", one, two / "Client.lean", one / "Client.lean", False),
            ("one then two, /tmp path", one, "Client.lean", short(two / "Client.lean"), True),
            ("two then one, ./ path", one, short(two / "Client.lean"), "./Client.lean", False),
        ):
            result = editor_check(cwd, terminal, mode, prior, later)
            checks(f"{mode}, {name}: the second file has its own project's settings", accepted(result, implicit),
                   said(result))
        result = editor_check(loose, terminal, mode, one / "Free.lean", "Free.lean")
        checks(f"{mode}, an equal loose file after a project file: no project settings",
               accepted(result, True), said(result))
    configure(one, True)
    run(one, lake, "build", "Size")
    for mode in ("embedded", "supervised"):
        every_spelling(mode, "autoImplicit turned on", True)
    (one / "Size.lean").write_text("def size := 2\n")
    for mode in ("embedded", "supervised"):
        for name, file in spellings:
            result = editor_check(one, terminal, mode, file)
            text = result.stdout + result.stderr
            checks(f"{mode}, stale import, {name}: refused with its reason",
                   result.returncode == 3 and "not applied" in text and "imports not built" in text and silent(text),
                   said(result))
    checks.done("one identity and one project's settings for every spelling of a file")


def plain_project(work, stage, tc, terminal):
    """Without CAD the private Lake builds, replays, configures and exits as the pinned stock Lake does.

    The engine is stricter than Lake in one place. `Dimensions` has a compiled file and no source, so
    Lake says nothing about it, and a file whose source was taken away looks the same. The file over it
    is checked, and the check is not confirmed as current."""
    checks = Checks("plain-project")
    stock, private = tc / "bin/lake", stage / "bin/lake"
    project = work / "plain-control"
    files = {
        "lakefile.toml": libraries("Plain", "Wrapper", "Alias", "Inside", "Tool",
                                   head='name = "control"\n[leanOptions]\nautoImplicit = false\n'),
        "Plain.lean": "def plain := 1\n",
        "Wrapper.lean": WRAPPER.format("Dimensions"),
        "Alias.lean": 'macro "#part" h:term : command => `(#eval ($h : Nat))\n',
        "Inside.lean": USE,
        "Outside.lean": USE,
        "Tool.lean": "import Lake\nimport Lean\ndef tool := 1\n",
        "Check.lean": "import Plain\ntheorem check (x : α) : x = x := rfl\n",
    }
    targets = ("build", "Plain", "Inside", "Tool")

    def outputs(value):
        """Every compiled module and trace of the project, mapped by the function given."""
        return {str(p.relative_to(project)): value(p) for p in (project / ".lake/build").rglob("*")
                if p.suffix in (".olean", ".trace")}

    def content(path):
        """What a build made: the bytes of a module, and the input hash of a trace."""
        if path.suffix == ".olean":
            return hashlib.sha256(path.read_bytes()).hexdigest()
        return json.loads(path.read_text()).get("depHash")

    def steady(text):
        """Lines without job counters and durations, in an order that parallel jobs do not change."""
        return sorted(re.sub(r"\[\d+/\d+\] |\(\d+(\.\d+)?m?s\)", "", line) for line in text.splitlines())

    histories, made = {}, {}
    for name, tool, other in (("stock", stock, private), ("private", private, stock)):
        if project.exists():
            shutil.rmtree(project)
        lake_project(project, files)
        compile_height(project, tc, "Dimensions", 4)
        history = histories[name] = []

        def step(label, *args, lake=tool):
            """Record the status, both streams and the outputs that one command rewrote."""
            before = outputs(lambda p: p.stat().st_mtime_ns)
            result = attempt(project, lake, *args)
            after = outputs(lambda p: p.stat().st_mtime_ns)
            history.append((label, result.returncode, steady(result.stdout), steady(result.stderr),
                            sorted(k for k, t in after.items() if before.get(k) != t)))

        step("fresh build", *targets)
        made[name, "fresh"] = outputs(content)
        step("replay", *targets)
        step("--no-build replay", "--no-build", *targets)
        step("the other Lake replays without building", "--no-build", *targets, lake=other)
        for file in ("Outside.lean", "Inside.lean"):
            step(f"lean {file}", "lean", file)
            step(f"--no-build lean {file}", "--no-build", "lean", file)
        step("setup-file", "setup-file", "Outside.lean")
        step("--no-build setup-file", "--no-build", "setup-file", "Check.lean")
        step("the project option applies", "--no-build", "lean", "Check.lean")
        compile_height(project, tc, "Dimensions", 5)
        step("--no-build after an untracked change", "--no-build", "build", "Inside")
        step("build after an untracked change", "build", "Inside")
        step("lean after an untracked change", "lean", "Outside.lean")
        step("nested replay", "env", "lake", "--no-build", "build", "Inside")
        (project / "Plain.lean").write_text("def plain := 2\n")
        step("--no-build after a source change", "--no-build", "build", "Plain")
        step("build after a source change", "build", "Plain")
        made[name, "last"] = outputs(content)

    status = {row[0]: row[1] for row in histories["stock"]}
    assert status["fresh build"] == 0 and status["the project option applies"] == 1, status
    assert status["--no-build after a source change"] == 3, status
    assert len(histories["stock"]) == len(histories["private"])
    for expected, got in zip(histories["stock"], histories["private"]):
        differs = [f"{field} stock={a} private={b}" for field, a, b in
                   zip(("status", "stdout", "stderr", "rewritten"), expected[1:], got[1:]) if a != b]
        checks(f"{expected[0]}: as the stock Lake", not differs, "; ".join(differs)[:600])
    for when in ("fresh", "last"):
        differs = sorted(k for k in set(made["stock", when]) | set(made["private", when])
                         if made["stock", when].get(k) != made["private", when].get(k))
        checks(f"{when} modules and trace inputs: as the stock Lake", not differs, differs)
    for mode in ("embedded", "supervised"):
        result = editor_check(project, terminal, mode, project / "Check.lean")
        text = result.stdout + result.stderr
        checks(f"{mode} engine applies the project option",
               result.returncode == 0 and "project:" not in text
               and all(s in text for s in ("Unknown identifier", "α", "autoImplicit")), said(result))
        result = editor_check(project, terminal, mode, project / "Inside.lean")
        text = result.stdout + result.stderr
        checks(f"{mode} engine does not confirm a file over an import without a source",
               result.returncode == 3 and "untracked" not in text and "error:" not in text
               and "no folder of the project holds the source of Dimensions" in text, said(result))
    checks.done("a project without CAD behaves as under the pinned stock Lake")


def prepared_lakes(work, stage, tc, terminal):
    """A new private Lake takes the place of those that no installation uses, and of nothing else.

    The other folders are stand-ins of a few small files, and none of them is run.
    """
    checks = Checks("prepared-lakes")
    driver = (terminal / "ideil-engine").resolve().parent / "cad-entry"
    cache = work / "prepared-home/cad-lake"
    env = {"IDEIL_HOME": str(cache.parent)}
    project = lake_project(work / "prepared", {"lakefile.toml": libraries("Plain"), "Plain.lean": ""})
    earlier = hashlib.sha256(b"an earlier program").hexdigest()

    def lake(letter, origin):
        """A folder in the form of a private Lake that an earlier program at the path `origin` made."""
        root = cache / f"{letter * 16}-{letter * 16}"
        (root / "bin").mkdir(parents=True)
        (root / "bin/lake").write_text("not a program\n")
        (root / "launcher.sha256").write_text(earlier)
        (root / "launcher.path").write_text(str(origin))
        return root

    other, outside, notes = work / "other-app", work / "outside", cache / "notes"
    for folder in (other, outside):
        folder.mkdir()
    (other / "cad-entry").write_bytes(b"an earlier program")
    (outside / "launcher.sha256").write_text(earlier)
    updated, removed = lake("a", driver), lake("b", work / "no-app/cad-entry")
    in_use, installed = lake("c", driver), lake("d", other / "cad-entry")
    notes.mkdir()
    link = cache / f"{'e' * 16}-{'e' * 16}"
    link.symlink_to(outside)
    held = os.open(in_use, os.O_RDONLY)
    try:
        fcntl.flock(held, fcntl.LOCK_SH)
        first = run(project, driver, "--lake", tc, "--version", env=env)
    finally:
        os.close(held)
    checks("the private Lakes of an updated app and of a removed one are gone, and the run says so",
           not updated.exists() and not removed.exists()
           and all(f"Removed {folder}," in first for folder in (updated, removed)), first)
    left = {p.name for p in cache.iterdir()}
    kept = {in_use.name, installed.name, link.name, notes.name}
    made = left - kept
    checks("one in use, that of another installed app, a link and a folder of the user stay",
           kept < left and len(made) == 1 and (outside / "launcher.sha256").exists(), str(sorted(left)))
    checks("the new one names the program that made it",
           [(cache / name / "launcher.path").read_text() for name in made] == [str(driver)], str(made))
    second = run(project, driver, "--lake", tc, "--version", env=env)
    checks("a later run prepares and removes nothing",
           "Preparing" in first and "Preparing" not in second
           and {p.name for p in cache.iterdir()} == left, second)
    checks.done("private Lakes that no installation uses removed")


def own_memory(build, tc, project, cad):
    """What a worker says about a volume of 24, and the memory that is its own then, in MB.

    The number is the footprint of the process, as the system counts it. The files of compiled
    modules that a worker maps are not in it. They are in its resident size.
    """
    text = DOC.replace("#cad", "set_option cad.evaluate true in\n#cad")
    argv = serving(build, tc, True) + (["--cad"] if cad else [])
    with subprocess.Popen(argv, cwd=project, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        deadline = threading.Timer(180, child.kill)
        deadline.start()
        try:
            for i, req in enumerate((dict(openDoc=dict(path=str(project / "Memory.lean"), text=text)),
                                     dict(waitIdle=dict(timeoutMs=90000)))):
                print(json.dumps(dict(id=i, req=req)), file=child.stdin, flush=True)
            said, reply = [], {}
            while reply.get("id") != 1:
                reply = json.loads(child.stdout.readline())
                said = reply.get("notify", {}).get("diagnostics", {}).get("ds", said)
            counted = capture(project, "/usr/bin/footprint", "-p", str(child.pid)).stdout
            print(json.dumps(dict(id=2, req="shutdown")), file=child.stdin, flush=True)
            child.communicate(timeout=30)
        finally:
            deadline.cancel()
            if child.poll() is None:
                child.kill()
    return "\n".join(d["message"] for d in said), float(re.search(r"phys_footprint: ([\d.]+) MB", counted)[1])


def confirmed(text, height=4):
    """The exact numbers of a verified start, once each, and no warning about the command's origin."""
    return reports(text, height) and "could not confirm" not in text


def start_memory(work, stage, tc, terminal):
    """A worker imports one small module of the library for its start.

    It keeps that import, and the import of the file then gets a copy of the same modules. With the
    module of the command this is Lean's elaborator and all of the library, about 1.8 GB.
    """
    checks = Checks("start-memory")
    build = (terminal / "ideil-engine").resolve().parents[1]
    project = work / "start-memory"
    project.mkdir()
    for cad in (False, True):
        kind = "the CAD view's worker" if cad else "the worker of a file"
        text, size = own_memory(build, tc, project, cad)
        checks(f"{kind} measures", confirmed(text), text)
        checks(f"{kind} has less than 800 MB of its own", size < 800, f"{size} MB")
        print(f"     {kind}: {size:.0f} MB of its own after a volume", flush=True)
    checks.done("the memory of both workers after a start and a file over the library")


def start_order(work, stage, tc, terminal):
    """The command starts before the compiled code of a project is loaded, and nobody else can start it.

    `Early` counts the commands that it finds when its code is loaded. An engine that loaded this
    code first would leave it the choice of the command. `Claim` offers a function of its own in the
    place from which an engine takes the start.
    """
    checks = Checks("start-order")
    lake = stage / "bin/lake"
    build = (terminal / "ideil-engine").resolve().parents[1]
    compiled = "".join(libraries(name, head="") + "precompileModules = true\n" for name in ("Early", "Claim"))
    project = lake_project(work / "start-order", {
        "lakefile.toml": libraries("Client", "Claimed") + compiled,
        "Early.lean": "import Lean\nopen Lean Elab Command\ninitialize found : Nat ←\n"
                      "  return ((← commandElabAttribute.tableRef.get).findD `CadView.Cad.cad []).length\n",
        "Claim.lean": "import CadView.Cad.Start\ninitialize CadView.Cad.offer fun _ => pure ()\n",
        "Client.lean": "import CadView\nimport Early\nopen LeanKernel Solid\n"
                       '#eval s!"at the load of the project: {found}"\nopen Lean Elab Command in\n'
                       "#eval show CommandElabM String from\n"
                       '  return s!"in the file: {(commandElabAttribute.getEntries (← getEnv) `CadView.Cad.cad).length}"\n'
                       + BLOCK.format(4),
        "Claimed.lean": "import Claim\n" + DOC})

    def first(text):
        """One command, there before the project's code, and it measured the solid."""
        return "at the load of the project: 1" in text and "in the file: 1" in text and confirmed(text)

    def refused(text):
        """The import fails with the reason, and nothing is measured."""
        return "the CAD library is offered twice" in text and silent(text)

    run(project, lake, "build", "Early", "Claim")
    answers(checks, "the private compiler, over a compiled module", attempt(project, lake, "build", "Client"), first)
    answers(checks, "the private compiler, a project that offers a start", attempt(project, lake, "build", "Claimed"),
            refused, 1)
    for engine, rt in ENGINES:
        for file, accept in (("Client", first), ("Claimed", refused)):
            result = one_check(build, project / f"{file}.lean", engine, rt)
            checks(f"{engine}, {rt}: {file}", accept(result.stdout + result.stderr), said(result))
    checks.done("one command, there before the compiled code of a project, and no start by a project")


def start_files(work, stage, tc, terminal):
    """An installation with the small module's file of another build measures with the weaker label.

    The source of that build differs in one docstring. So the file works, and nothing but its
    recorded hash tells it apart. The file compiled again from the same source is the installed one.
    """
    checks = Checks("start-files")
    build = (terminal / "ideil-engine").resolve().parents[1]
    installed = "Resources/lean-libs/cadview/CadView/Cad/Start.olean"
    source = (ROOT / "cadview/CadView/Cad/Start.lean").read_text()
    other = source.replace("/-- Offers the function", "/-- In another build: offers the function")
    assert other != source
    base = work / "start-files"
    base.mkdir()
    (base / "Loose.lean").write_text(DOC)
    (base / "setup.json").write_text(json.dumps(dict(
        name="CadView.Cad.Start", package="cadview", isModule=False, plugins=[], dynlibs=[], importArts={},
        options=dict(autoImplicit=False, relaxedAutoImplicit=False))))

    def weaker(text):
        """The right numbers with the weaker label and the reason."""
        return numbers(text, 4) and "exact, not proved" not in text and "could not confirm the origin" in text

    for name, text, accept in (("same", source, confirmed), ("other", other, weaker)):
        contents = base / name / "Contents"
        contents.parent.mkdir()
        run(base, "cp", "-cR", build, contents)
        (contents / installed).unlink()
        (base / "Start.lean").write_text(text)
        run(base, tc / "bin/lean", "--setup", "setup.json", "-o", contents / installed, "Start.lean")
        same = (contents / installed).read_bytes() == (build / installed).read_bytes()
        checks(f"{name} source: the file is that of the installation", same == (name == "same"), str(same))
        for engine, rt in ENGINES:
            answers(checks, f"{name} source: {engine}, {rt}",
                    one_check(contents, base / "Loose.lean", engine, rt), accept)
    checks.done("no verified start with the small module of another build")


INPUT_GROUPS = {
    "generated-wrapper": generated_wrapper,
    "toolchain-import": toolchain_import,
    "toolchain-names": toolchain_names,
    "untracked-chains": untracked_chains,
    "outer-path": outer_path,
    "left-by-lake": left_by_lake,
    "library-change": library_change,
    "meta-closure": meta_closure,
    "running-engine": running_engine,
    "setup-header": setup_header,
    "own-leancad": own_leancad,
    "document-spellings": document_spellings,
    "plain-project": plain_project,
    "stale-names": stale_names,
    "other-installation": other_installation,
    "prepared-lakes": prepared_lakes,
    "start-memory": start_memory,
    "start-order": start_order,
    "start-files": start_files,
}


def stage_terminal(terminal, build):
    """Mirror the delivery links with the actual test builds."""
    terminal.mkdir()
    for name in ("ideil-engine", "ideil-engine-rt", "ideil-engine-hooks"):
        shutil.copy(BUILD / "bin" / name, build / "MacOS")
    shutil.copy(BUILD / "lib/libideil_engine.dylib", build / "Frameworks")
    for name in ("MacOS/ideil-engine", "MacOS/ideil-engine-rt", "Frameworks/libideil_engine.dylib",
                 "Resources/lean-libs"):
        (terminal / Path(name).name).symlink_to(os.path.relpath(build / name, terminal))


def main():
    """Build a fresh private prefix and dispose of it after all children have exited."""
    only = None
    if "--only" in sys.argv:
        at = sys.argv.index("--only")
        only = "".join(sys.argv[at + 1:at + 2])
        del sys.argv[at:at + 2]
        if only not in INPUT_GROUPS:
            raise SystemExit("--only takes one of: " + ", ".join(INPUT_GROUPS))
    crashpad_off.detach()
    home_isolate.isolate()
    os.environ.update(GIT_ALLOW_PROTOCOL="file", LEAN_NUM_THREADS="4")
    tc = Path(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"])
    with tempfile.TemporaryDirectory(prefix="ideil-cad-hosts.", dir="/tmp") as base:
        root = Path(base).resolve()
        os.environ.update(IDEIL_HOME=str(root / "home"), IDEIL_CONFIG=str(root / "config"))
        stage, project, loose = root / "dist", root / "project", root / "loose"
        project.mkdir()
        loose.mkdir()
        if len(sys.argv) == 1:
            source = root / "installation"
            run(ROOT, "bash", "scripts/cad-distribution.sh", stage, source)
            build = source / "Contents"
            terminal = root / "terminal"
            stage_terminal(terminal, build)
            assert not list(build.rglob("*.lean"))
            prepare(project, build, tc)
            before = snapshot(build)
        elif len(sys.argv) == 4 and sys.argv[1] == "--installed":
            build = Path(sys.argv[2]).resolve() / "Contents"
            terminal = Path(sys.argv[3]).resolve().parent
            before = snapshot(build)
            run(project, build / "MacOS/cad-entry", "--prepare", stage, tc)
        else:
            raise SystemExit("usage: cad_hosts.py [--only NAME] [--installed APP TERMINAL_EXECUTABLE]")
        assert not list(stage.rglob("*.lean"))
        check_copy(build, stage, tc)
        if only:
            INPUT_GROUPS[only](root, stage, tc, terminal)
            clean_startups(stage)
            assert snapshot(build) == before
            return
        owner_loss(project, stage)
        aliases(project, stage, tc)
        lifetime(project, stage)
        plugin = compiler(project, stage, tc, terminal)
        for ext in ("toml", "lean"):
            selective_build(project, stage, tc, terminal, ext)
        fallback_import(project, stage, tc)
        computed_wrapper(project, stage, tc, terminal)
        effective_path(project, stage, tc, terminal)
        settings_streams(project, stage, tc)
        large_configuration(project, stage, tc)
        cross_project(root, terminal)
        loose_changes(root, terminal)
        nested_tools(project, stage, tc)
        project_settings(project, stage, terminal, build)
        clean_startups(stage)
        wrap_imports(project, stage, tc, build)
        for shared in (True, False):
            worker(build, project, tc, shared, plugin)
            worker(build, loose, tc, shared, None, cad=True)
        worker(build, project, tc, True, plugin, dynamic=True)
        worker(build, project, tc, True, plugin, project_first=True)
        editor(build, terminal, loose)
        for group in INPUT_GROUPS.values():
            group(root, stage, tc, terminal)
        clean_startups(stage)
        assert snapshot(build) == before
        print("PASS unchanged installation through source-free launch and terminal links", flush=True)


if __name__ == "__main__":
    main()
