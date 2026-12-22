# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Terminal test of the blueprint commands (build, cancel, serve, open, stop) against a fake
toolchain.

The project comes from tests/fixtures/blueprint/mkproj.sh: a Lake project whose `lean-toolchain`
resolves, through ELAN_HOME, to a fake `lake` that prints progress and an error line, sleeps on the
first build and writes a site. Build and Serve serves the site inside the app (no server process);
Blueprint: Open falls back to the browser because the harness sets IDEIL_VIEWER=off. The embedded
engine checks A.lean with the project's paths and file settings.

    python3 -m unittest discover -s tests/pty -p test_blueprint_commands.py -v

Python because it drives the real `ideil` binary through a pseudo-terminal (pexpect, pyte) from
outside the process under test; that stack has no Lean equivalent in this repository.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import re
import time
import unittest
import urllib.request
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, BIN, ROOT  # noqa: E402

MKPROJ = os.path.join(ROOT, "tests", "fixtures", "blueprint", "mkproj.sh")


def orphans(tag):
    """PIDs (as strings) of the processes whose command line contains `tag`; none should outlive the
    app.
    """
    r = subprocess.run(["pgrep", "-f", tag], capture_output=True, text=True)
    return r.stdout.split()


def ps(pids):
    """A `ps` listing (pid, ppid, state, command) of `pids`, for assertion messages; empty for no
    pids.
    """
    if not pids:
        return ""
    return subprocess.run(["ps", "-o", "pid,ppid,stat,command", "-p", ",".join(pids)], capture_output=True, text=True).stdout


class B1BlueprintTest(unittest.TestCase):
    def setUp(self):
        """Create a temporary fake blueprint project and a unique process tag for this test."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-fakebp-"))
        subprocess.run(["bash", MKPROJ, self.tmp], check=True, capture_output=True)
        self.proj = os.path.join(self.tmp, "proj")
        self.tag = "ideil-fakebp-" + os.path.basename(self.tmp)
        self.apps = []

    def tearDown(self):
        """Close every app, kill any process still carrying the tag and remove the temporary
        directory.
        """
        for a in self.apps:
            a.close()
        for p in orphans(self.tag):
            subprocess.run(["kill", "-9", p])
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_project_lookup(self):
        """The worker prepares a missing manifest once and refuses a failed preparation."""
        project = Path(self.proj)
        source = project / "A.lean"
        manifest = project / "lake-manifest.json"
        expected = manifest.read_bytes()
        data = json.loads(expected)
        self.assertEqual((data["name"], data["packages"]), ("bpproj", []))
        manifest.unlink()
        elan = Path(self.tmp) / "elan"
        (tc,) = (elan / "toolchains").iterdir()
        log = Path(self.tmp) / "lake.log"
        env = dict(os.environ, ELAN_HOME=str(elan), LEAN_SYSROOT=str(tc), IDEIL_FAKE_LAKE_LOG=str(log))
        worker = [Path(BIN).with_name("ideil-engine"), "--check", source]
        for fresh in (True, False):
            with self.subTest(fresh=fresh):
                # a failed run before this one leaves its calls out of this count
                log.unlink(missing_ok=True)
                result = subprocess.run(worker, cwd=project, env=env, timeout=30, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("con-leche: accepted", result.stdout)
                self.assertEqual(manifest.read_bytes(), expected)
                calls = log.read_text().splitlines()
                if fresh:
                    self.assertEqual(calls.pop(0), "lake env printenv")
                self.assertCountEqual(calls, ["lake env printenv", f"lake --no-build setup-file {source}"])
        # the stand-in answers for the file asked about, by its module's name, and for no other file
        for file, name in ((source, "A"), ("A.lean", "A"), (project / "blueprint" / "Chapter.lean", "Chapter"),
                           (project / "Missing.lean", None), (Path(self.tmp) / "Outside.lean", None)):
            with self.subTest(file=file):
                if file == Path(self.tmp) / "Outside.lean":
                    file.touch()
                r = subprocess.run([tc / "bin/lake", "--no-build", "setup-file", file], cwd=project,
                                   timeout=30, capture_output=True, text=True)
                self.assertEqual(r.returncode == 0, name is not None, r.stderr)
                if name is None:
                    self.assertEqual((r.stdout, r.stderr), ("", "no such module file\n"))
                else:
                    self.assertEqual(json.loads(r.stdout)["name"], name)
        paths = subprocess.run([tc / "bin/lake", "env", "printenv"], cwd=project,
                               timeout=30, capture_output=True, text=True, check=True)
        self.assertIn(f"LEAN_PATH={project}/.lake/build/lib/lean:{tc}/lib/lean", paths.stdout.splitlines())
        self.assertIn(f"LEAN_SRC_PATH={project}:{project}/blueprint:{tc}/src/lean/lake", paths.stdout.splitlines())
        manifest.unlink()
        (project / "lakefile.toml").write_text("name = [")
        log.unlink(missing_ok=True)
        result = subprocess.run(worker, cwd=project, env=env, timeout=30, capture_output=True, text=True)
        self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
        self.assertIn("lake env failed (1): unsupported blueprint project", result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("con-leche: accepted", result.stderr)
        self.assertFalse(manifest.exists())
        self.assertEqual(log.read_text().splitlines(), ["lake env printenv"])

    def open(self, cols=160, rows=40):
        """Start the app on the project's A.lean at `cols` x `rows` cells, with the fake toolchain
        first on PATH, and wait for the editor.
        """
        prefix = os.environ.get("IDEIL_SUITE_TOOLCHAIN_DIR", "")  # the pinned toolchain (home_isolate)
        env = {"IDEIL_ENGINE": "embedded", "ELAN_HOME": os.path.join(self.tmp, "elan"),
               "IDEIL_OPEN_URL": os.path.join(self.tmp, "open.sh"), "IDEIL_FAKE_SERVER_TAG": self.tag}
        if prefix:
            env["PATH"] = os.path.join(prefix, "bin") + os.pathsep + os.environ.get("PATH", "")
        a = App(os.path.join(self.proj, "A.lean"), cols, rows, env=env)  # 160 cols: the check label leaves room for `| blueprint :8123`
        self.apps.append(a)
        a.wait_start(r"Ln 1, Col 1")
        return a

    def palette(self, a, title):
        """Run the command-palette entry `title`: open the palette (F1), type the title, wait for it
        to show and press Enter on `a`.
        """
        a.send_keys("<F1>")
        a.wait_for(r"IDEiL commands")
        a.send_keys(title)
        a.wait_for(title.replace("(", r"\(").replace(")", r"\)"))
        time.sleep(0.15)
        a.send_keys("<Enter>")

    def test_build_cancel_serve_open_stop(self):
        """Build, cancel, Build and Serve, Open in Browser, Open, Stop Server and a quit each behave
        as the status bar, panel and processes show; no process outlives the app.
        """
        a = self.open()
        # the workspace has a blueprint: the plain status bar says so
        a.wait_for(r"\| blueprint", timeout=15)
        # 1. Build: the Build tab shows `vbp build: running`, the progress and the error line
        self.palette(a, "Blueprint: Build")
        a.wait_for(r"vbp build: running")
        # the spawned build's first lines: with three suites running they came after 10 s
        a.wait_for(r"Blueprint: starting html-multi build", timeout=30)
        a.wait_for(r"error: blueprint/Chapter\.lean:3:1")
        self.assertIn("[Cancel]", a.text())
        # the fake build sleeps (`.slow` removed by it): cancel ends it with exit 130 and `cancelled`
        a.wait_until(lambda x: not os.path.exists(os.path.join(self.proj, ".slow")), ".slow consumed")
        self.palette(a, "Build: Cancel")
        a.wait_for(r"cancelled", timeout=15)
        a.wait_for(r"vbp build: exit 130")
        self.assertNotIn("[Cancel]", a.text())
        a.wait_until(lambda x: not orphans(self.tag), "the cancelled build's grandchild gone", timeout=5)
        self.assertFalse(os.path.exists(os.path.join(self.proj, "_out")))
        # 2. Build and Serve: the build, then the site served in process; the URL lands in the
        # status bar; no server process
        self.palette(a, "Blueprint: Build and Serve")
        a.wait_for(r"\| blueprint :\d+", timeout=20)
        self.assertEqual(orphans(self.tag), [], ps(orphans(self.tag)))
        port = re.search(r"\| blueprint :(\d+)", a.text()).group(1)
        # 3. Open in Browser goes to IDEIL_OPEN_URL
        self.palette(a, "Blueprint: Open in Browser")
        # the message names the site's page by its path, as a web tab's toolbar does; the browser gets
        # the site's URL with the server's path token (Ideil/Project/Serve.lean)
        a.wait_for(r"Opening / in the browser")
        self.assertNotRegex(a.text(), r"[0-9a-f]{32}")
        opened = os.path.join(self.tmp, "opened.txt")
        site = r"http://127\.0\.0\.1:%s/[0-9a-f]{32}/" % port
        a.wait_until(lambda x: os.path.exists(opened) and re.search(site, open(opened).read()),
                     "opened.txt")
        url = re.search(site, open(opened).read()).group(0)
        # the in-process server answers
        body = urllib.request.urlopen(url, timeout=5).read().decode()
        self.assertIn("fake blueprint", body)
        # 4. Open: the viewer (off here: no window server) → the browser
        self.palette(a, "Blueprint: Open")
        a.wait_for(r"Viewer disabled \(IDEIL_VIEWER=off\); opening in the browser")
        # 5. Stop Server: the item loses its port, the server stops answering
        self.palette(a, "Blueprint: Stop Server")
        a.wait_for_not(r"\| blueprint :%s" % port, timeout=15)
        a.wait_for(r"\| blueprint ")
        time.sleep(0.5)
        with self.assertRaises(Exception):
            urllib.request.urlopen(url, timeout=2).read()
        # 6. Build: Cancel with nothing running
        self.palette(a, "Build: Cancel")
        a.wait_for(r"No build running")
        # 7. quit: no descendant survives
        a.send_keys("<C-q>")
        a.wait_exit(15)
        self.assertEqual(orphans(self.tag), [], ps(orphans(self.tag)))

    def test_open_builds_first_and_quit_kills_server(self):
        """Blueprint: Open with no site builds first, then serves and falls back to the browser;
        quitting with the server up leaves no orphan.
        """
        a = self.open()
        a.wait_for(r"\| blueprint", timeout=15)
        os.remove(os.path.join(self.proj, ".slow"))  # a fast build this time
        # Open with no site: the build runs first, then the site is served in process and the viewer
        # (off here) falls back to the browser
        self.palette(a, "Blueprint: Open")
        a.wait_for(r"vbp build")
        a.wait_for(r"Viewer disabled \(IDEIL_VIEWER=off\); opening in the browser", timeout=20)
        self.assertTrue(os.path.exists(os.path.join(self.proj, "_out", "site", "html-multi", "index.html")))
        opened = os.path.join(self.tmp, "opened.txt")
        a.wait_until(lambda x: os.path.exists(opened) and "http://127.0.0.1:" in open(opened).read(), "opened.txt")
        # quit with the server up: no orphan
        a.wait_for(r"\| blueprint :\d+", timeout=15)
        a.send_keys("<C-q>")
        a.wait_exit(15)
        deadline = time.time() + 5
        while orphans(self.tag) and time.time() < deadline:
            time.sleep(0.1)
        self.assertEqual(orphans(self.tag), [], ps(orphans(self.tag)))


if __name__ == "__main__":
    unittest.main()
