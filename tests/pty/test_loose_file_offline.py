# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Terminal tests for offline toolchain selection in a loose file and a project.

A loose file is checked without asking elan: with a slow stand-in `lean` and `elan` first on PATH,
each engine still reports within seconds. (The stand-ins sleep for a minute and ELAN_TOOLCHAIN is
unset; IDEiL's own toolchain is found in elan's directory.) With no such directory either (an empty ELAN_HOME), the status line
says within seconds that the toolchain was not found instead of a spinner.

    python3 -m unittest discover -s tests/pty -p test_loose_file_offline.py -v

Python because the tests drive the real `ideil` binary through a pseudo-terminal from outside the
process under test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in this
repository.
"""

import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, BIN  # noqa: E402

COLS, ROWS = 100, 24


class LooseOfflineTest(unittest.TestCase):
    def setUp(self):
        """A loose file with a type error, and a bin directory of slow fakes for lean and elan."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-f6off-")
        self.fake = os.path.join(self.tmp, "fakebin")
        os.makedirs(self.fake)
        for name in ("lean", "elan", "lake"):
            p = os.path.join(self.fake, name)
            with open(p, "w") as f:
                f.write("#!/bin/sh\nsleep 60\n")
            os.chmod(p, os.stat(p).st_mode | stat.S_IEXEC)
        self.path = os.path.join(self.tmp, "Loose.lean")
        with open(self.path, "w") as f:
            f.write('def x : Nat := "not a number"\n')
        self.apps = []

    def tearDown(self):
        """Close every app and remove the temporary directory."""
        for a in self.apps:
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def open(self, engine, cols=COLS, **env):
        """Start the app on the loose file with `engine`, the slow fakes first on PATH and no
        ELAN_TOOLCHAIN pin, plus `env`; wait for the title bar."""
        e = {"IDEIL_ENGINE": engine, "IDEIL_DEBOUNCE_MS": "0", "IDEIL_EVAL_GUARD": "off",
             "ELAN_TOOLCHAIN": None, "LEAN_SYSROOT": None,
             "PATH": self.fake + os.pathsep + os.environ.get("PATH", "")}
        e.update(env)
        a = App(self.path, cols, ROWS, env=e)
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        return a

    def check_elaborates(self, engine):
        """The type error's marker shows within 30 s although `lean` on PATH never answers."""
        a = self.open(engine)
        t0 = time.time()
        a.wait_until(lambda x: x.cell(0, 5).data == "E", "%s: the error marker" % engine, 30)
        sys.stderr.write("    [%s: loose file diagnosed in %.1f s]\n" % (engine, time.time() - t0))

    def test_embedded_loose_file_offline(self):
        """The embedded engine on a loose file, elan unreachable."""
        self.check_elaborates("embedded")

    def test_supervised_loose_file_offline(self):
        """The supervised engine (its worker) on a loose file, elan unreachable."""
        self.check_elaborates("supervised")

    def test_external_loose_file_offline(self):
        """The external engine runs IDEiL's own toolchain's lean, not elan's proxy."""
        self.check_elaborates("external")

    def test_missing_lean_edit_restore_save(self):
        """Without a working Lean, recover an unsaved edit and save it without calling elan."""
        home = os.path.join(self.tmp, "settings")
        elan = os.path.join(self.tmp, "elan")
        launcher = os.path.join(elan, "bin", "lean")
        log = os.path.join(self.tmp, "proxy.log")
        os.makedirs(os.path.dirname(launcher))
        with open(launcher, "w") as f:
            f.write('#!/bin/sh\necho called >> "$ELAN_HOME/../proxy.log"\nexit 1\n')
        os.chmod(launcher, 0o755)
        env = dict(cols=180, IDEIL_HOME=home, IDEIL_RECOVERY="on", ELAN_HOME=elan,
                   PATH=os.path.dirname(launcher) + ":/usr/bin:/bin")
        a = self.open("supervised", **env)
        a.wait_for("elan launcher present")
        a.send_keys("-- restored ")
        a.wait_for(r"Loose\.lean\*")
        a.send_keys("<C-q>")
        self.assertEqual(a.wait_exit(), 0)
        b = self.open("supervised", **env)
        b.wait_for("-- restored def x")
        b.wait_for("no toolchain")
        self.assertNotIn("✓", b.text())
        b.send_keys("<C-s>")
        b.wait_until(lambda x: "Loose.lean*" not in x.text(), "save completed", 10)
        with open(self.path) as f:
            self.assertEqual(f.read(), '-- restored def x : Nat := "not a number"\n')
        self.assertFalse(os.path.exists(log))

    def test_explicit_root_and_direct_installation(self):
        """Honor a direct installation with spaces. Reject an incomplete or mismatched override
        even in a project that names the installed release."""
        root = os.path.join(self.tmp, "Lean with spaces")
        tc = os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"]
        os.symlink(tc, root)
        empty = os.path.join(self.tmp, "empty")
        os.mkdir(empty)
        for override in (None, root):
            a = self.open("embedded", LEAN_SYSROOT=override, ELAN_HOME=empty,
                          PATH=os.path.join(root, "bin") + ":/usr/bin:/bin")
            a.wait_until(lambda x: x.cell(0, 5).data == "E", "error in direct installation", 30)
            a.close()
        with open(os.path.join(self.tmp, "lean-toolchain"), "w") as f:
            f.write(os.environ["ELAN_TOOLCHAIN"] + "\n")
        with open(os.path.join(self.tmp, "lakefile.toml"), "w") as f:
            f.write('name = "Probe"\n')
        wrong = os.path.join(self.tmp, "wrong version")
        os.makedirs(os.path.join(wrong, "lib", "lean"))
        os.symlink(os.path.join(tc, "bin"), os.path.join(wrong, "bin"))
        with open(os.path.join(wrong, "lib", "lean", "Init.olean"), "wb") as f:
            f.write(b"olean\x02\x014.35.0" + bytes(80))
        for bad, reason in ((empty, "missing bin/lean"), (wrong, "is not for Lean")):
            a = self.open("supervised", cols=180, LEAN_SYSROOT=bad)
            a.wait_for(reason)
            self.assertNotIn("✓", a.text())
            a.close()

    def fresh_project(self, base=None):
        """A local project, without a manifest, and the worker that checks it."""
        base = base or Path(self.tmp)
        (base / "lakefile.toml").write_text('name = "Offline"\n')
        (base / "lean-toolchain").write_text(os.environ["ELAN_TOOLCHAIN"] + "\n")
        source = base / "Loose.lean"
        source.write_text("theorem checked : True := trivial\n")
        return [Path(BIN).with_name("ideil-engine"), "--check", str(source)]

    def hold_first_write(self):
        """A local toolchain that holds the first command until the test releases it."""
        base = Path(self.tmp)
        tc = Path(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"])
        root = base / "toolchain"
        (root / "bin").mkdir(parents=True)
        (root / "lib").symlink_to(tc / "lib")
        for name in ("lean", "con-leche", "leanexport"):
            (root / "bin" / name).symlink_to(tc / "bin" / name)
        # Hold the gap between creation and the first byte. Let the actual Lake create
        # the manifest and supply every reply. A second start in the gap is a failure.
        lake = root / "bin/lake"
        lake.write_text("""#!/bin/sh
echo "$1" >> starts
if mkdir writer 2>/dev/null; then
    : > lake-manifest.json
    touch writing
    i=0
    while [ ! -f finish ]; do
        i=$((i+1))
        [ "$i" -lt 600 ] || exit 18
        sleep 0.05
    done
    rm lake-manifest.json
elif [ ! -s lake-manifest.json ]; then
    echo "$1" >> overlap
fi
export LEAN_SYSROOT="$IDEIL_SUITE_TOOLCHAIN_DIR"
exec "$LEAN_SYSROOT/bin/lake" "$@"
""")
        lake.chmod(0o755)
        return dict(LEAN_SYSROOT=str(root), GIT_ALLOW_PROTOCOL="file",
                    ELAN_HOME=str(base / "manager"))

    def held_lookup(self, base):
        """A project target holds setup or the default build after Lake reads its options."""
        worker = self.fresh_project(base)
        (base / "lakefile.toml").unlink()
        lakefile = base / "lakefile.lean"
        lakefile.write_text("""import Lake
open Lake DSL

package Offline where
  leanOptions := #[⟨`autoImplicit, true⟩]

target hold : Unit := Job.async do
  IO.FS.writeFile "holding" ""
  for _ in [0:600] do
    if ← System.FilePath.pathExists "release" then return
    IO.sleep 20

@[default_target]
lean_lib Loose where
  extraDepTargets := #[`hold]
""")
        return lakefile, worker[0]

    def test_option_changes_during_lookup(self):
        """The selected options change while setup is still preparing the file."""
        for engine, mode in (("embedded", "--check"), ("supervised", "--check"),
                             ("embedded", "--export")):
            with self.subTest(engine=engine, mode=mode):
                # Each request gets a fresh project, including its own configuration cache.
                base = Path(self.tmp) / (engine + mode)
                base.mkdir()
                lakefile, worker = self.held_lookup(base)
                source = base / "Loose.lean"
                source.write_text("theorem checked (x : α) : x = x := rfl\n")
                old = lakefile.read_text()
                cmd = [worker, "--engine", engine, mode, source]
                with subprocess.Popen(cmd, cwd=base, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, text=True) as proc:
                    try:
                        deadline = time.monotonic() + 10
                        while not (base / "holding").exists() and proc.poll() is None:
                            self.assertLess(time.monotonic(), deadline)
                            time.sleep(0.02)
                        if not (base / "holding").exists():
                            self.fail(proc.communicate()[1])
                        lakefile.write_text(old.replace("true", "false"))
                    finally:
                        (base / "release").touch()
                    out, err = proc.communicate(timeout=30)
                self.assertEqual(proc.returncode, 3 if mode == "--check" else 2, err + out[:100])
                self.assertEqual(out, "")
                self.assertIn("settings changed", err)

    def test_first_manifest_replaced(self):
        """A first open cannot attribute a pending check or export to a second manifest."""
        for engine, mode in (("embedded", "--check"), ("supervised", "--check"),
                             ("embedded", "--export")):
            for valid in (False, True):
                with self.subTest(engine=engine, mode=mode, valid=valid):
                    base = Path(self.tmp) / (engine + mode + str(valid))
                    base.mkdir()
                    _, worker = self.held_lookup(base)
                    manifest = base / "lake-manifest.json"
                    cmd = [worker, "--engine", engine, mode, base / "Loose.lean"]
                    with subprocess.Popen(cmd, cwd=base, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, text=True) as proc:
                        try:
                            deadline = time.monotonic() + 10
                            while not (base / "holding").exists() and proc.poll() is None:
                                self.assertLess(time.monotonic(), deadline)
                                time.sleep(0.02)
                            self.assertTrue((base / "holding").exists())
                            original = manifest.read_bytes()
                            self.assertEqual(json.loads(original)["name"], "Offline")
                            stamp = manifest.stat()
                            if valid:
                                # Change the dependency directory, keeping size and mtime.
                                updated = original.replace(b".lake/packages", b".lake/archives")
                                self.assertNotEqual(updated, original)
                                manifest.write_bytes(updated)
                                os.utime(manifest, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                                self.assertEqual(manifest.stat().st_size, stamp.st_size)
                            else:
                                manifest.write_text("{}")
                        finally:
                            (base / "release").touch()
                        out, err = proc.communicate(timeout=30)
                    self.assertEqual(proc.returncode, 3 if mode == "--check" else 2, err)
                    self.assertEqual(out, "")
                    self.assertIn("settings changed", err)
                    fresh = subprocess.run(cmd, cwd=base, capture_output=True, text=True, timeout=30)
                    if valid:
                        self.assertEqual(fresh.returncode, 0, fresh.stderr)
                        self.assertTrue(fresh.stdout)
                    else:
                        self.assertEqual(fresh.returncode, proc.returncode)
                        self.assertEqual(fresh.stdout, "")
                        self.assertIn("schemaVersion", fresh.stderr)

    def test_project_lock_survives_save(self):
        """A fresh F7 keeps the same lock across a save or a change of listing permission."""
        base = Path(self.tmp)
        lakefile, worker = self.held_lookup(base)
        first = self.open("off", cols=180)
        second = self.open("off", cols=180)
        manifest = base / "lake-manifest.json"
        for change in ("save", "permissions", "unchanged", "prefix", "newline"):
            with self.subTest(change=change):
                try:
                    manifest.unlink(missing_ok=True)
                    (base / "holding").unlink(missing_ok=True)
                    (base / "release").unlink(missing_ok=True)
                    base.chmod(0o300)
                    first.send_keys("<F7>")
                    first.wait_until(lambda _: (base / "holding").exists(), "F7 target", 10)
                    # Model the interval before the first write finishes, while F7 owns the lock.
                    published = manifest.read_bytes()
                    length = {"prefix": 12, "newline": len(published) - 1}.get(change, 0)
                    manifest.write_bytes(published[:length])
                    if change == "save":
                        new = base / "new.lean"
                        new.write_bytes(lakefile.read_bytes())
                        new.replace(lakefile)
                    if change == "permissions":
                        base.chmod(0o700)
                    with subprocess.Popen([worker, "--check", self.path], cwd=base,
                                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                          text=True) as proc:
                        try:
                            second.send_keys("<F7>")
                            second.wait_for("Build: running|Build: exit")
                            try:
                                proc.wait(timeout=0.5)
                            except subprocess.TimeoutExpired:
                                pass
                            early = proc.poll() is not None or "invalid JSON" in second.text()
                        finally:
                            manifest.write_bytes(published)
                            (base / "release").touch()
                        out, _ = proc.communicate(timeout=30)
                        first.wait_for("Build: exit 0 ", 30)
                        self.assertFalse(early, out + second.text())
                        self.assertEqual(proc.returncode, 0, out)
                        self.assertIn("con-leche: accepted", out)
                    second.wait_for("Build: exit 0 ", 30)
                finally:
                    base.chmod(0o700)
                    (base / "release").touch()

    def delayed_elaboration(self, change_pin):
        """Change one setting while a real Lean command is running, then allow it to finish."""
        worker = self.fresh_project()
        base = Path(self.tmp)
        pin = base / "lean-toolchain"
        active = base / "elaborating"
        finish = base / "finish"
        Path(self.path).write_text(f"""#eval do
  IO.FS.writeFile {json.dumps(str(active), ensure_ascii=False)} ""
  for _ in [0:500] do
    if ← System.FilePath.pathExists {json.dumps(str(finish), ensure_ascii=False)} then break
    IO.sleep 20

theorem checked (x : α) : x = x := rfl
""")
        lakefile = base / "lakefile.toml"
        old = 'name = "Offline"\n[leanOptions]\nautoImplicit = true \n[[lean_lib]]\nname = "Loose"\n'
        for engine, mode in (("embedded", "--check"), ("supervised", "--check"),
                             ("embedded", "--export")):
            with self.subTest(engine=engine, mode=mode):
                pin.write_text(os.environ["ELAN_TOOLCHAIN"] + "\n")
                lakefile.write_text(old)
                cmd = [worker[0], "--engine", engine, mode, self.path]
                with subprocess.Popen(cmd, cwd=base, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, text=True) as proc:
                    try:
                        deadline = time.monotonic() + 10
                        while not active.exists() and proc.poll() is None:
                            self.assertLess(time.monotonic(), deadline)
                            time.sleep(0.02)
                        self.assertTrue(active.exists())
                        if change_pin:
                            pin.write_text("leanprover/lean4:v4.35.0\n")
                        else:
                            # Keep size and modification time. Only the option text differs.
                            stamp = lakefile.stat()
                            lakefile.write_text(old.replace("true ", "false"))
                            os.utime(lakefile, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                            self.assertEqual(stamp.st_size, lakefile.stat().st_size)
                    finally:
                        finish.touch()
                    out, err = proc.communicate(timeout=30)
                    self.assertEqual(proc.returncode, 3 if mode == "--check" else 2, err + out[:100])
                    self.assertIn("v4.35.0" if change_pin else "settings changed", err)
                    self.assertEqual(out, "")
                    self.assertNotIn("con-leche: accepted", err)
                finish.unlink()
                active.unlink()

    def test_pin_changes_during_elaboration(self):
        """A file still elaborating when the pin changes cannot get a stale verdict."""
        self.delayed_elaboration(True)

    def test_option_changes_during_elaboration(self):
        """Disabling implicit variables invalidates pending checks and exports."""
        self.delayed_elaboration(False)

    def test_pin_changes_during_build(self):
        """A changed toolchain invalidates a running F7 and queued check and build."""
        worker = self.fresh_project()
        base = Path(self.tmp)
        env = self.hold_first_write()
        first = self.open("off", cols=180, **env)
        second = self.open("off", cols=180, **env)
        first.send_keys("<F7>")
        first.wait_until(lambda _: (base / "writing").exists(), "F7 first write", 10)
        with subprocess.Popen(worker, cwd=base, env=dict(os.environ, **env),
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as proc:
            try:
                second.send_keys("<F7>")
                second.wait_for("Build: running")
                with self.assertRaises(subprocess.TimeoutExpired):
                    proc.wait(timeout=0.5)
                self.assertEqual((base / "starts").read_text(), "build\n")
                (base / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            finally:
                (base / "finish").touch()
            output, _ = proc.communicate(timeout=30)
            self.assertEqual(proc.returncode, 3, output)
            self.assertIn("v4.35.0", output)
            self.assertNotIn("con-leche: accepted", output)
        for app in (first, second):
            app.wait_for("Build: exit 1 ", 30)
            app.wait_for("not installed")
        self.assertEqual((base / "starts").read_text(), "build\n")
        (base / "lean-toolchain").write_text(os.environ["ELAN_TOOLCHAIN"] + "\n")
        second.send_keys("<F7>")
        second.wait_for("Build: exit 0 ", 30)
        self.assertEqual((base / "starts").read_text(), "build\nbuild\n")

    def test_manifest_creation(self):
        """Two workers and F7 must not start Lake inside another request's first write."""
        worker = self.fresh_project()
        base = Path(self.tmp)
        env = self.hold_first_write()
        app = self.open("off", cols=160, **env)
        child = dict(os.environ, **env)
        with subprocess.Popen(worker, cwd=base, env=child, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True) as first:
            try:
                app.wait_until(lambda _: (base / "writing").exists(), "first write", 10)
                with subprocess.Popen(worker, cwd=base, env=child, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True) as second:
                    try:
                        app.send_keys("<F7>")
                        app.wait_for("Build: running")
                        self.assertEqual(len((base / "starts").read_text().splitlines()), 1)
                        app.send_keys("<F1>Build: Cancel<Enter>")
                        app.wait_for("Build: exit 130 ")
                        app.send_keys("<F7>")
                        app.wait_for("Build: running")
                        self.assertEqual(len((base / "starts").read_text().splitlines()), 1)
                    finally:
                        (base / "finish").touch()
                    for proc in (first, second):
                        output, _ = proc.communicate(timeout=30)
                        self.assertEqual(proc.returncode, 0, output)
                        self.assertIn("con-leche: accepted", output)
            finally:
                (base / "finish").touch()
        app.wait_for("Build: exit 0 ", 30)
        self.assertFalse((base / "overlap").exists())
        calls = (base / "starts").read_text().splitlines()
        self.assertEqual(calls[0], "env")  # One writer prepares the manifest for both workers.
        self.assertCountEqual(calls[1:], ["--no-build", "env"] * 2 + ["build"])
        self.assertEqual(json.loads((base / "lake-manifest.json").read_text())["name"], "Offline")

    def test_manifest_open_counts(self):
        """Exactly one creation run, then a pair per uncached file, also on a warm open."""
        worker = self.fresh_project()
        base = Path(self.tmp)
        env = dict(os.environ, **self.hold_first_write())
        (base / "finish").touch()
        calls = base / "starts"
        self.assertFalse((base / "lake-manifest.json").exists())
        for fresh in (True, False):
            with self.subTest(fresh=fresh):
                # a failed run before this one leaves its launches out of this count
                calls.unlink(missing_ok=True)
                result = subprocess.run(worker, cwd=base, env=env, capture_output=True,
                                        text=True, timeout=30)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("con-leche: accepted", result.stdout)
                started = calls.read_text().splitlines()
                if fresh:
                    self.assertEqual(started.pop(0), "env")
                self.assertCountEqual(started, ["--no-build", "env"])

    def external_project(self):
        """Use a project option with a visible error that loose-file setup would miss."""
        worker = self.fresh_project()
        base = Path(self.tmp)
        (base / "lakefile.toml").write_text(
            'name = "Offline"\n[leanOptions]\nautoImplicit = false\n'
            '[[lean_lib]]\nname = "Loose"\n')
        Path(self.path).write_text("theorem projectOptions (x : α) : x = x := rfl\n")
        return [worker[0], "--engine", "external", "--verbose", "--timeout", "12000",
                "--diags", self.path]

    def test_external_during_build(self):
        """The server waits for F7 and reads project options in the first editor session."""
        command = self.external_project()
        base = Path(self.tmp)
        env = self.hold_first_write()
        app = self.open("off", cols=180, **env)
        app.send_keys("<F7>")
        app.wait_until(lambda _: (base / "writing").exists(), "F7 first write", 10)
        with subprocess.Popen(command, cwd=base, env=dict(os.environ, **env),
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as proc:
            try:
                editor = self.open("external", cols=180, **env)
                with self.assertRaises(subprocess.TimeoutExpired):
                    proc.wait(timeout=1)
                self.assertNotIn("fatal error", editor.text())
                self.assertEqual((base / "starts").read_text(), "build\n")
            finally:
                (base / "finish").touch()
            output, _ = proc.communicate(timeout=30)
            self.assertEqual(proc.returncode, 0, output)
            self.assertIn("Unknown identifier `α`", output)
            self.assertIn("autoImplicit", output)
            self.assertNotIn("invalid JSON", output)
            self.assertNotIn("fatal error", output)
        app.wait_for("Build: exit 0 ", 30)
        editor.wait_for("external idle", 30)
        editor.wait_until(lambda x: x.cell(0, 5).data == "E", "project diagnostic", 10)
        self.assertFalse((base / "overlap").exists())

    def test_build_during_external_setup(self):
        """External first setup owns the first write until Lake answers. F7 stays cancellable."""
        self.fresh_project()
        base = Path(self.tmp)
        env = self.hold_first_write()
        app = self.open("off", cols=180, **env)
        editor = self.open("external", cols=180, **env)
        try:
            app.wait_until(lambda _: (base / "writing").exists(), "server first write", 10)
            app.send_keys("<F7>")
            app.wait_for("Build: running")
            app.send_keys("<F1>Build: Cancel<Enter>")
            app.wait_for("Build: exit 130 ")
            app.send_keys("<F7>")
            app.wait_for("Build: running")
            self.assertEqual((base / "starts").read_text(), "env\n")
        finally:
            (base / "finish").touch()
        app.wait_for("Build: exit 0 ", 30)
        editor.wait_for("external idle", 30)
        self.assertNotIn("fatal error", editor.text())
        # The server can run setup-file again after loading the newly built project.
        calls = (base / "starts").read_text().splitlines()
        self.assertIn("setup-file", calls)
        self.assertEqual([c for c in calls if c != "setup-file"], ["env", "build"])
        self.assertFalse((base / "overlap").exists())

    def test_external_bad_manifest(self):
        """The file worker reports Lake's real error. Repair permits a normal reopen."""
        command = self.external_project()
        manifest = Path(self.tmp) / "lake-manifest.json"
        manifest.write_text('{"packages":')
        p = subprocess.run(command, cwd=self.tmp, timeout=30, capture_output=True, text=True)
        self.assertIn("invalid JSON", p.stdout + p.stderr)
        self.assertEqual(manifest.read_text(), '{"packages":')
        manifest.unlink()
        p = subprocess.run(command, cwd=self.tmp, timeout=30, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("Unknown identifier `α`", p.stdout)
        self.assertNotIn("fatal error", p.stdout + p.stderr)

    def test_searchable_project(self):
        """A project can be used and diagnosed even when its directory cannot be listed."""
        worker = self.fresh_project()
        base = Path(self.tmp)
        manifest = base / "lake-manifest.json"
        app = self.open("off", cols=180)
        try:
            base.chmod(0o300)
            for state in ("absent", "valid", "malformed"):
                with self.subTest(manifest=state):
                    if state == "malformed":
                        manifest.write_text('{"packages":')
                    p = subprocess.run(worker, cwd=base, timeout=30, capture_output=True, text=True)
                    output = p.stdout + p.stderr
                    if state == "malformed":
                        self.assertEqual(p.returncode, 3, output)
                        self.assertIn("invalid JSON", output)
                        self.assertNotIn("con-leche: accepted", output)
                        self.assertEqual(manifest.read_text(), '{"packages":')
                    else:
                        self.assertEqual(p.returncode, 0, output)
                        self.assertIn("con-leche: accepted", output)
                        self.assertEqual(json.loads(manifest.read_text())["name"], "Offline")
            manifest.unlink()
            app.send_keys("<F7>")
            app.wait_for("Build: exit 0 ", 30)
            self.assertEqual(json.loads(manifest.read_text())["name"], "Offline")
        finally:
            base.chmod(0o700)

    def test_bad_manifest(self):
        """A broken manifest stays broken. Lake's reason reaches the user without a verdict."""
        worker = self.fresh_project()
        manifest = Path(self.tmp) / "lake-manifest.json"
        for bad in ("", '{"packages":'):
            with self.subTest(bad=bad):
                manifest.write_text(bad)
                p = subprocess.run(worker, cwd=self.tmp, timeout=30, capture_output=True, text=True)
                self.assertEqual(p.returncode, 3, p.stdout + p.stderr)
                self.assertIn("lake setup-file failed", p.stderr)
                self.assertIn("invalid JSON", p.stderr)
                self.assertNotIn("con-leche: accepted", p.stdout + p.stderr)
                self.assertEqual(manifest.read_text(), bad)

    def test_project_build_toolchain(self):
        """F7 and the worker use the validated release. Foreign builds get their own root."""
        base = Path(self.tmp)
        tc = Path(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"])
        elan = base / "manager"
        pin = elan / "toolchains" / tc.name
        root = base / "Lean with spaces"
        root.symlink_to(tc)
        (elan / "bin").mkdir(parents=True)
        (pin / "bin").mkdir(parents=True)
        (pin / "lib/lean").mkdir(parents=True)
        (pin / "lib/lean/Init.olean").write_bytes(b"olean\x02\x014.35.0" + bytes(80))
        calls = base / "calls"
        for exe in (pin / "bin/lean", pin / "bin/lake", elan / "bin/elan"):
            exe.write_text(f'#!/bin/sh\necho "$0 $*" >> "{calls}"\nexit 17\n')
            exe.chmod(0o755)
        (base / "lakefile.toml").write_text('name = "Offline"\n')
        spec = base / "lean-toolchain"
        spec.write_text(os.environ["ELAN_TOOLCHAIN"] + "\n")
        Path(self.path).write_text("theorem checked : True := trivial\n")
        env = dict(ELAN_HOME=str(elan), PATH=f"{root}/bin:/usr/bin:/bin",
                   IDEIL_TRUST=str(base / "trust"), LEAN_SYSROOT=str(root))
        launcher = elan / "bin/lean"
        launcher.symlink_to(tc / "bin/lean")
        worker = Path(BIN).with_name("ideil-engine")
        for mode in ("link", "explicit", "direct", "missing", "manager", "proxy", "lake"):
            with self.subTest(mode=mode):
                if calls.exists():
                    calls.unlink()
                if mode == "explicit":
                    launcher.unlink()
                if mode == "direct":
                    env.pop("LEAN_SYSROOT")
                if mode == "missing":
                    env["PATH"] = "/usr/bin:/bin"
                if mode in ("manager", "proxy"):
                    with (tc / "lib/lean/Init.olean").open("rb") as lib:
                        (pin / "lib/lean/Init.olean").write_bytes(lib.read(40))
                    prog = pin / "bin/lean"
                    prog.unlink()
                    if mode == "manager":
                        os.link(elan / "bin/elan", prog)
                    else:
                        os.link(pin / "bin/lake", launcher)
                        prog.symlink_to(launcher)
                if mode == "lake":
                    (pin / "bin/lean").unlink()
                    (pin / "bin/lean").symlink_to(tc / "bin/lean")
                    (pin / "bin/lake").unlink()
                    os.link(elan / "bin/elan", pin / "bin/lake")
                child = dict(os.environ)
                child.pop("LEAN_SYSROOT", None)
                child.pop("ELAN_TOOLCHAIN", None)
                child.update(env)
                q = subprocess.run([worker, "--check", self.path], cwd=base, env=child, timeout=30,
                                   capture_output=True, text=True)
                self.assertFalse(calls.exists(), calls.read_text() if calls.exists() else mode)
                good = mode in ("link", "explicit", "direct")
                self.assertEqual(q.returncode, 0 if good else 2, q.stdout + q.stderr)
                self.assertEqual("con-leche: accepted" in q.stdout + q.stderr, good)
                if mode in ("explicit", "direct"):
                    self.trusted_build(env, calls)
        if calls.exists():
            calls.unlink()
        foreign = elan / "toolchains/leanprover--lean4---v4.35.0"
        (foreign / "bin").mkdir(parents=True)
        (foreign / "bin/lean").write_text("#!/bin/sh\nexit 1\n")
        record = base / "build"
        (foreign / "bin/lake").write_text(
            '#!/bin/sh\n[ "$1" = build ] || exit 1\n'
            f'echo "$LEAN_SYSROOT|${{LEAN-unset}}|${{LAKE-unset}}|$KEEP" > "{record}"\n')
        for name in ("lake", "lean"):
            (foreign / "bin" / name).chmod(0o755)
        spec.write_text("leanprover/lean4:v4.35.0\n")
        env.update(LEAN_SYSROOT=str(root), LEAN="other", LAKE="other", KEEP="present")
        self.trusted_build(env, calls)
        self.assertEqual(record.read_text().strip(), f"{foreign}|unset|unset|present")

    def trusted_build(self, env, calls):
        """Grant trust in the dialog and verify the build without touching rejected programs."""
        trust = Path(env["IDEIL_TRUST"])
        trust.write_text("")
        a = self.open("off", cols=160, **env)
        a.wait_for(r"Trust this folder\?")
        self.assertFalse(calls.exists())
        a.send_keys("<Left><Enter>")
        a.wait_until(lambda x: "Trust this folder?" not in x.text() and trust.stat().st_size > 0,
                     "granted trust", 10)
        a.send_keys("<F7>")
        a.wait_for("Build: exit 0 ", 30)
        self.assertFalse(calls.exists())
        a.close()

    def test_no_toolchain_says_so(self):
        """No toolchain directory and no direct installation. The lookup starts no proxy."""
        empty = os.path.join(self.tmp, "elan-empty")
        os.makedirs(empty)
        a = self.open("embedded", ELAN_HOME=empty, PATH=self.fake + ":/usr/bin:/bin")
        t0 = time.time()
        a.wait_for(r"toolchain .*was not found|not found .*toolchain", 20)
        self.assertLess(time.time() - t0, 15)


if __name__ == "__main__":
    unittest.main()
