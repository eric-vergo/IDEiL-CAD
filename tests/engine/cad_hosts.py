#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
"""Exercise the private compiler, Lake and both worker programs on an ordinary local project.

Run with python3 -I tests/engine/cad_hosts.py from a build of the engine, hooks, shared engine,
runtime launcher and cad-entry. No package download, installation or change to a toolchain.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import home_isolate
import crashpad_off

BUILD = ROOT / ".lake/build"
BASE = "import CadView\nopen LeanKernel Solid\n"
BLOCK = "#cad block (vec 0 0 0) (vec 2 3 {})\n"
DOC = BASE + BLOCK.format(4)
PROJECT = BASE.replace("open", "import Dimensions\nopen") + BLOCK.format("(Surd.ofRat (height : Rat))")


def run(cwd, *args, env=None, status=0):
    """Collect diagnostic text and require the original exit status."""
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            env=dict(os.environ, **(env or {})), timeout=180)
    if result.returncode != status:
        raise RuntimeError(f"{args}: exit {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result.stdout if "setup-file" in args else result.stdout + result.stderr


def exact(text, height=4):
    """Require both exact numbers, once each, with the edited dimensions."""
    for part, number in (("volume", 6 * height), ("area", 12 + 10 * height)):
        if text.count(f"{part} {number}: exact, not proved") != 1:
            raise AssertionError(text)


def approx(text):
    """An ordinary result needs both the weaker mark and the reason."""
    if "could not confirm the origin" not in text or ": approximate" not in text or "exact, not proved" in text:
        raise AssertionError(text)


def compiler(work, stage, tc):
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
    approx(run(work, stock, plain, env={"LEAN_PATH": path}))
    run(work, lean, "--run", suite, "managed")
    run(work, stock, "--run", suite, env={"LEAN_PATH": path})
    for fixture, result in (("MeasureCache", "cache"), ("MeasureControls", "measurement")):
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
    exact(run(work, lake, "env", "lean", "Sample.lean"))
    exact(run(work, lake, "-d", ".", "env", "lean", "--json", "Sample.lean"))
    fresh = run(work, lake, "build", "Sample")
    replay = run(work, lake, "build", "Sample")
    assert "Built Sample" in fresh and "Replayed Sample" in replay, (fresh, replay)
    exact(fresh)
    exact(replay)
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
    return plugin


def worker(build, work, tc, shared, plugin, dynamic=False, cad=False):
    """Use the worker protocol to edit, supersede and reopen documents in one process."""
    modules = build / "lean-libs"
    kernel = build / "lib/libleancad_LeanKernel.dylib"
    view = build / "lib/libcadview_CadView.dylib"
    argv = [build / "bin/ideil-engine"]
    if shared:
        argv = [build / "bin/ideil-engine-rt", tc / "lib/lean", build / "lib/libideil_engine.dylib"]
    argv += ["--serve", "--search-path", modules / "leancad", "--search-path", modules / "cadview",
             "--rooted-plugin", "LeanKernel,CadView", kernel, "--rooted-plugin", "CadView", view]
    if plugin:
        argv += ["--search-path", work / ".lake/build/lib/lean", "--plugin", tc / "lib/lean/libLake_shared.dylib",
                 "--dynlib" if dynamic else "--plugin", plugin]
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
            text = PROJECT if plugin else DOC
            offset = 0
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
            assert "volume 42:" not in output, output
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


def editor(build, work):
    """Run both engine routes and the CAD session, including edit and live trust withdrawal."""
    sample = work / "Loose.lean"
    sample.write_text(DOC)
    for engine, rt in (("embedded", "builtin"), ("supervised", "builtin"), ("supervised", "shared")):
        out = run(work, build / "bin/ideil-engine", "--engine", engine, "--timeout", "150000", "--loaded-libs", "--diags",
                  sample, env={"IDEIL_WORKER_RUNTIME": rt})
        exact(out)
        assert ("libcadview_CadView.dylib" in out) == (rt == "shared"), out
    hooks = build / "bin/ideil-engine-hooks"
    sample = work / "PlateWithHoles.lean"
    shutil.copy(ROOT / "samples/PlateWithHoles.lean", sample)
    session = [hooks, "--cad-session", sample]
    out = run(work, *session, "list", "scene:0", "picture:0:1,-2,1:64", "current", f"edit:{sample}",
              "current", "starts")
    for phrase in ("result=false", "edgeLabels=approximate:16,exact:0", "png=64x64", "current=true",
                   "current=false", "starts=1 "):
        assert phrase in out, out
    trust = work / "folder.trust"
    trust.write_text(str(work) + "\n")
    out = run(work, *session, "list", "pid", f"revoke:{work}", "gone:2000", "list", "pid",
              env={"IDEIL_TRUST": str(trust)})
    for phrase in ("solids v=0 n=1", "revoked=true closed=1", "gone=true", "worker none"):
        assert phrase in out, out
    print("PASS embedded, supervised, forced built-in, CAD session, edit and trust revocation", flush=True)


def main():
    """Build a fresh private prefix and dispose of it after all children have exited."""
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
        run(ROOT, "bash", "scripts/cad-distribution.sh", stage)
        plugin = compiler(project, stage, tc)
        build = root / "engine"
        (build / "bin").mkdir(parents=True)
        shutil.copytree(stage / "plugins", build / "lib")
        shutil.copytree(stage / "lean-libs", build / "lean-libs")
        for name in ("ideil-engine", "ideil-engine-rt", "ideil-engine-hooks", "cad-measure"):
            shutil.copy(BUILD / "bin" / name, build / "bin")
        shutil.copy(BUILD / "lib/libideil_engine.dylib", build / "lib")
        for shared in (True, False):
            worker(build, project, tc, shared, plugin)
            worker(build, loose, tc, shared, None, cad=True)
        worker(build, project, tc, True, plugin, dynamic=True)
        editor(build, loose)


if __name__ == "__main__":
    main()
