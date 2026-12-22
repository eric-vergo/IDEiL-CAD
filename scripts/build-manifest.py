#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""The build manifests of an IDEiL bundle: what went into the build, and what came out of it.

`scripts/bundle-app.sh` writes both into `IDEiL-CAD.app/Contents/Resources/` (decision file
docs/design/build-manifests.md):

  * BUILD-INPUTS.json: the flavour (product or test), the selected components, the source (commit, tree, dirty flag, the
    hash of src/MANIFEST's entry lines, where the manual's Source links point), the Lean toolchain
    with the hashes of its key files (among them the runtime libraries the shared-runtime worker
    loads, `RUNTIME_LIBS`), the Lake packages pinned by git (their revisions: LeAnTeX), the
    packages the bundled blueprint site generator is built from (`generator`: the revisions of
    generator/lake-manifest.json, the project's verso-blueprint, verso and subverso forks among them,
    and that file's hash; scripts/generator-build.sh), the vendored dependencies, the C compiler
    with the SDK it compiles against (xcrun's: its resolved path, the Version of its
    SDKSettings.json and that file's hash, or `sdk_found` false when xcrun names no SDK folder),
    the linkers and the SDK the GUI links against (the lakefile's choice, read from the link
    response file; the GUI links no library outside it), the build settings (the variables of this
    process that a build reads; `IDEIL_MACOS_SDK`, the lakefile's override of the link SDK, is
    empty in a bundle, whose programs come from a build with a clean environment; `SDKROOT` is
    not among them: the system's python3 gets one from the tool that starts it, which is not the
    builder's setting), the host (for information), and for a release the digest of the trusted base
    (`--trusted-digest`, scripts/release-build.sh) and, with the manual, of the output of PILean's
    audit of the manual's figures (`--figure-audit`). The build identity names its hash
    (`inputs <12 hex>`, scripts/identity.sh).
  * BUILD-OUTPUTS.json: the sha256 and size of every file of the bundle (and of the terminal editor
    built with it), the manual as one tree hash; a Mach-O file is hashed normalised (`normal_macho`:
    its code signature cut off and the identity slot reset), so the hash is the same before and
    after stamping and signing, and a rebuild from the same inputs gives it again.

No value names the builder's home or account: a path under the repository is written relative to
it, one under the home directory as `~/...`, and `check` refuses a manifest holding `/Users/`.

    build-manifest.py inputs OUT --generator 0|1 --books 0|1 --flavour F --source-hash H --commit C --dirty 0|1 --links REF
                             [--rsp FILE] [--docs-fingerprint FP] [--version V] [--trusted-digest D] [--figure-audit SHA256]
    build-manifest.py outputs APP OUT [--extra NAME=PATH ...]
    build-manifest.py check APP [--current] [--extra NAME=PATH ...] [--same REL=PATH ...]
    build-manifest.py paths [--toolchain DIR] FILE...
    build-manifest.py beside OUT APP [--make]
    build-manifest.py normal FILE          print the normalised sha256 of one file (exit 1 for a
                                           Mach-O file that is universal, 32-bit or malformed, or
                                           whose code signature does not end the file)
    build-manifest.py selftest

`check` re-hashes the bundle against BUILD-OUTPUTS.json, checks both manifests' form, that the
outputs name the inputs' hash, that the component selection matches the bundle
(only legacy input records can omit it, and `--current` excludes those records), that the Info.plist identity names it too, and (`--same`) that a
bundle file and a build file have the same normalised hash. A program beside the bundle (`--extra`,
the terminal editor, outside the bundle's seal) is also checked in the parts its normalised hash
leaves out (`editor_problems`): its identity slot holds exactly the Info.plist identity and its `#`
padding, nothing follows its code signature, and `/usr/bin/codesign --verify --strict` accepts it. `paths` finds `/Users/` strings in
binaries; one is allowed only when the toolchain's own libraries (lib/lean/*.a) hold the same
string (the Lean release's build paths). `beside` checks (`--make` first writes) the worker
beside the terminal editor in OUT: `ideil-engine`, `ideil-engine-rt`, `libideil_engine.dylib` and
the folder `lean-libs` as relative symbolic links into APP (`BESIDE`), each leading to the bundle's own, so the
terminal editor runs the app's supervised worker (one binary, one signature). Exit status: 0 when all is well, 1 on a problem (each is
printed), 2 on bad usage.

Python, not Lean: it runs while scripts/bundle-app.sh assembles the bundle, before any IDEiL binary
of the build may be run, and it reads git, the compilers and the bytes of the binaries.
"""
import hashlib
import json
import os
import plistlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOME = os.environ.get("IDEIL_REAL_HOME") or os.path.expanduser("~")
MARKER, SLOT = b"@ideil-identity@", 240
LEGACY_INPUTS = "ideil-build-inputs/1"
INPUTS_SCHEMA, OUTPUTS_SCHEMA = "ideil-build-inputs/2", "ideil-build-outputs/1"
# Not hashed in BUILD-OUTPUTS.json: the signature's own files and the manifest itself; the manual is
# one tree hash.
SKIP_PREFIXES = ("Contents/_CodeSignature/", "Contents/Resources/docs/html-multi/")
OUTPUTS_NAME = "Contents/Resources/BUILD-OUTPUTS.json"
INPUTS_NAME = "Contents/Resources/BUILD-INPUTS.json"
MANUAL = "Contents/Resources/docs/html-multi"
# The toolchain's runtime libraries the shared-runtime worker loads (Ideil.Engine.RuntimePins.libNames,
# whose hashes are compiled into the app): recorded with the toolchain's key files.
RUNTIME_LIBS = tuple("lib/lean/" + n for n in ("libleanshared.dylib", "libleanshared_1.dylib",
                                               "libleanshared_2.dylib", "libInit_shared.dylib",
                                               "libLake_shared.dylib"))
NORMALISATION = ("Mach-O files: the bytes before the code signature, with LC_CODE_SIGNATURE's "
                 "dataoff and datasize and __LINKEDIT's vmsize and filesize set to zero, and the "
                 "240 bytes after @ideil-identity@ set to '#'; other files as shipped")


def sha256_bytes(data):
    """The sha256 of bytes, as hex."""
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    """The sha256 of a file's bytes, as hex."""
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def mapped(path):
    """A path as a manifest records it: relative under the repository, `~/...` under the home,
    else as given."""
    for p in (path, os.path.realpath(path)):
        for base, name in ((ROOT, "."), (os.path.realpath(ROOT), "."), (HOME, "~"), (os.path.realpath(HOME), "~")):
            if p == base:
                return name
            if p.startswith(base + "/"):
                return name + p[len(base):]
    return path


def run(cmd, cwd=None):
    """The first line of a command's output (stdout, else stderr), or '' when it cannot run or
    fails."""
    try:
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return ""
    if r.returncode != 0:
        return ""
    out = (r.stdout.strip() or r.stderr.strip()).splitlines()
    return out[0].strip() if out else ""


def tree_hash(top, skip=()):
    """(file count, sha256 of the sorted `<sha256>  <path>` lines of the files under top)."""
    lines = []
    for d, _, fs in os.walk(top):
        for f in fs:
            p = os.path.join(d, f)
            rel = os.path.relpath(p, top)
            if any(rel.startswith(s) for s in skip) or os.path.islink(p):
                continue
            lines.append(f"{sha256_file(p)}  {rel}")
    lines.sort(key=lambda l: l.split("  ", 1)[1].encode())
    return len(lines), sha256_bytes(("\n".join(lines) + "\n").encode())


FAT_MAGICS = (0xCAFEBABE, 0xBEBAFECA, 0xCAFEBABF, 0xBFBAFECA)
THIN_32 = (0xFEEDFACE, 0xCEFAEDFE)


def macho_load_commands(data):
    """The offsets of __LINKEDIT's and LC_CODE_SIGNATURE's load commands in a thin 64-bit Mach-O
    (None for each that is absent), or None when data is no Mach-O file. A universal (fat) or a
    32-bit Mach-O file, load commands that do not lie exactly in the header's `sizeofcmds`, two
    LC_CODE_SIGNATURE commands, and a code signature that does not end exactly at the end of the
    file raise ValueError: such a file is never normalised."""
    if len(data) >= 4:
        be = struct.unpack_from(">I", data, 0)[0]
        if be in FAT_MAGICS:
            raise ValueError("a universal (fat) Mach-O file")
        if struct.unpack_from("<I", data, 0)[0] in THIN_32:
            raise ValueError("a 32-bit Mach-O file")
        if struct.unpack_from("<I", data, 0)[0] == 0xCFFAEDFE:
            raise ValueError("a big-endian Mach-O file")
    if len(data) < 32 or struct.unpack_from("<I", data, 0)[0] != 0xFEEDFACF:
        return None
    ncmds, sizeofcmds = struct.unpack_from("<II", data, 16)
    end = 32 + sizeofcmds
    if end > len(data):
        raise ValueError("the load commands run past the end of the file")
    off, linkedit, sig = 32, None, None
    for _ in range(ncmds):
        if off + 8 > end:
            raise ValueError("the load commands run past sizeofcmds")
        cmd, size = struct.unpack_from("<II", data, off)
        if size < 8 or size % 8 or off + size > end:
            raise ValueError(f"a load command of size {size} at {off}")
        if cmd == 0x19 and data[off + 8:off + 24].rstrip(b"\0") == b"__LINKEDIT":
            linkedit = off
        elif cmd == 0x1D:
            if sig is not None or size != 16:
                raise ValueError("two LC_CODE_SIGNATURE commands, or one of the wrong size")
            sig = off
        off += size
    if off != end:
        raise ValueError("the load commands do not fill sizeofcmds exactly")
    if sig is not None:
        dataoff, datasize = struct.unpack_from("<II", data, sig + 8)
        if dataoff < end or dataoff + datasize != len(data):
            raise ValueError(f"the code signature ({dataoff}+{datasize}) does not end exactly at the "
                             f"end of the file ({len(data)} bytes)")
    return linkedit, sig


# Code signature blobs (the superblob and the slots this script reads), and the code directory's
# flags (codesign(1) `--options`; `adhoc` for an ad hoc signature).
CS_SUPERBLOB, CS_CODEDIRECTORY, CS_ENTITLEMENTS = 0xFADE0CC0, 0xFADE0C02, 0xFADE7171
CS_FLAGS = {0x2: "adhoc", 0x100: "hard", 0x200: "kill", 0x800: "restrict", 0x1000: "enforcement",
            0x2000: "library-validation", 0x10000: "runtime", 0x20000: "linker-signed"}


def signature_info(data):
    """(flags, entitlements) of a thin 64-bit Mach-O's embedded code signature: the flags that all
    its code directories carry (they must agree) and the entitlements dictionary (empty when the
    signature carries none). Raises ValueError when data has no signature or a malformed one."""
    cmds = macho_load_commands(data)
    if not cmds or cmds[1] is None:
        raise ValueError("no code signature")
    dataoff, datasize = struct.unpack_from("<II", data, cmds[1] + 8)
    blob = bytes(data[dataoff:dataoff + datasize])
    if len(blob) < 12 or struct.unpack_from(">I", blob, 0)[0] != CS_SUPERBLOB:
        raise ValueError("the code signature is not a superblob")
    length, count = struct.unpack_from(">II", blob, 4)
    if length > len(blob) or 12 + 8 * count > length:
        raise ValueError("the code signature's index runs past its length")
    flags, ents = set(), None
    for k in range(count):
        typ, off = struct.unpack_from(">II", blob, 12 + 8 * k)
        if off + 8 > length:
            raise ValueError("a code signature slot runs past its length")
        magic, size = struct.unpack_from(">II", blob, off)
        if size < 8 or off + size > length:
            raise ValueError("a code signature blob runs past its length")
        if magic == CS_CODEDIRECTORY:
            if size < 16:
                raise ValueError("a short code directory")
            flags.add(struct.unpack_from(">I", blob, off + 12)[0])
        elif magic == CS_ENTITLEMENTS:
            if ents is not None:
                raise ValueError("two entitlements blobs")
            try:
                ents = plistlib.loads(blob[off + 8:off + size])
            except Exception as e:  # noqa: BLE001 (any parse failure is a malformed signature)
                raise ValueError(f"the entitlements do not parse: {e}") from None
            if not isinstance(ents, dict):
                raise ValueError("the entitlements are not a dictionary")
    if len(flags) != 1:
        raise ValueError("no code directory, or code directories with different flags")
    return flags.pop(), ents or {}


def flag_names(flags):
    """The names of a code directory's flags, for messages (`0x10002(adhoc,runtime)`)."""
    names = [n for b, n in sorted(CS_FLAGS.items()) if flags & b]
    rest = flags & ~sum(CS_FLAGS)
    return f"{flags:#x}(" + ",".join(names + ([f"{rest:#x}"] if rest else [])) + ")"


def reset_slot(data):
    """data with the identity slot's 240 bytes set to '#' (unchanged without a slot); two slots are
    an error."""
    at = data.find(MARKER)
    if at < 0:
        return data
    if data.find(MARKER, at + 1) >= 0:
        raise ValueError("two identity slots")
    s = at + len(MARKER)
    data[s:s + SLOT] = b"#" * SLOT
    return data


def normal_macho(data):
    """The normalised bytes of a file (NORMALISATION): for a signed Mach-O, everything before the
    signature with the fields that describe the signature zeroed; the identity slot reset."""
    data = bytearray(data)
    cmds = macho_load_commands(data)
    if cmds and cmds[1] is not None:
        linkedit, sig = cmds
        dataoff = struct.unpack_from("<I", data, sig + 8)[0]
        data = data[:dataoff]
        data[sig + 8:sig + 16] = bytes(8)
        if linkedit is not None:
            data[linkedit + 32:linkedit + 40] = bytes(8)
            data[linkedit + 48:linkedit + 56] = bytes(8)
    return reset_slot(data)


def stamped_slot(identity):
    """The identity slot's bytes for identity, as scripts/identity.sh stamp writes them."""
    ident = identity.encode()
    return ident + b"#" * max(0, SLOT - len(ident))


def editor_problems(data, identity):
    """What is wrong with a program beside the bundle (the terminal editor) in the parts the
    normalisation leaves out: a Mach-O file must carry a code signature that ends the file, and its
    identity slot must hold exactly stamped_slot(identity). Not a Mach-O file: nothing."""
    try:
        cmds = macho_load_commands(data)
    except ValueError as e:
        return [str(e)]
    if cmds is None:
        return []
    out = []
    if cmds[1] is None:
        out.append("it carries no code signature")
    at = data.find(MARKER)
    if at < 0:
        out.append("it holds no identity slot")
    elif data[at + len(MARKER):at + len(MARKER) + SLOT] != stamped_slot(identity):
        out.append("its identity is not this build's")
    return out


def codesign_problem(path):
    """The first complaint of `/usr/bin/codesign --verify --strict path`, or None when it passes
    (or there is no codesign)."""
    if not os.path.exists("/usr/bin/codesign"):
        return None
    r = subprocess.run(["/usr/bin/codesign", "--verify", "--strict", path], capture_output=True,
                       text=True)
    if r.returncode == 0:
        return None
    return (r.stderr.strip().splitlines() or [f"exit {r.returncode}"])[0]


def file_entry(path):
    """The outputs entry of one file: the sha256 and size of its normalised bytes (a Mach-O file's;
    any other file's as shipped), whether it is Mach-O."""
    with open(path, "rb") as f:
        return file_entry_bytes(f.read())


def file_entry_bytes(data):
    """file_entry of a file with these bytes."""
    macho = macho_load_commands(data) is not None
    if macho:
        data = normal_macho(data)
    return {"sha256": sha256_bytes(data), "bytes": len(data), "macho": macho}


def toolchain_dir():
    """The Lean toolchain folder the build uses: IDEIL_SUITE_TOOLCHAIN_DIR, which scripts/env.sh
    sets from the checkout's lean-toolchain and the release passes for the toolchain it checked."""
    return os.environ.get("IDEIL_SUITE_TOOLCHAIN_DIR", "")


def sdk_of(rsp):
    """The SDK folder a link response file names (`-F<sdk>/System/Library/Frameworks`), or ''."""
    try:
        text = open(rsp, encoding="utf-8").read()
    except OSError:
        return ""
    m = re.search(r'-F([^"\s]+?)/System/Library/Frameworks', text)
    return os.path.realpath(m.group(1)) if m else ""


def compile_sdk(path):
    """What BUILD-INPUTS.json records of the SDK that /usr/bin/cc compiles against, for the folder
    `path` that `xcrun --show-sdk-path` printed ('' when xcrun failed): the resolved folder, the
    Version of its SDKSettings.json and that file's hash. When `path` is no folder, `sdk_found` is
    false and the other values are empty: no folder stands in for it."""
    if not path or not os.path.isdir(path):
        return {"sdk": "", "sdk_version": "", "sdk_settings_sha256": "", "sdk_found": False}
    path = os.path.realpath(path)
    settings = os.path.join(path, "SDKSettings.json")
    version = ""
    if os.path.exists(settings):
        try:
            version = json.load(open(settings, encoding="utf-8")).get("Version", "")
        except (OSError, ValueError, AttributeError):
            version = ""
    return {"sdk": mapped(path), "sdk_version": version if isinstance(version, str) else "",
            "sdk_settings_sha256": sha256_file(settings) if os.path.exists(settings) else "",
            "sdk_found": True}


def build_settings(environ):
    """The variables of `environ` that a build reads, as BUILD-INPUTS.json records them: the
    reproducible date, the kind of signing identity, the deployment target, and the lakefile's
    override of the link SDK (`IDEIL_MACOS_SDK`). `SDKROOT` is not recorded (see the module
    docstring)."""
    sign = environ.get("IDEIL_SIGN") or environ.get("CODESIGN_IDENTITY") or environ.get("IDEIL_SIGN_IDENTITY") or "-"
    override = environ.get("IDEIL_MACOS_SDK", "")
    return {"SOURCE_DATE_EPOCH": environ.get("SOURCE_DATE_EPOCH", ""),
            "signing": "ad-hoc" if sign == "-" else "named identity",
            "MACOSX_DEPLOYMENT_TARGET": environ.get("MACOSX_DEPLOYMENT_TARGET", ""),
            "IDEIL_MACOS_SDK": mapped(override) if override else ""}


def lake_packages():
    """The git packages lake-manifest.json pins (LeAnTeX, PILean), by name: their pinned revision. The URL is
    left out: the bundle names each package by its revision only."""
    m = json.load(open(os.path.join(ROOT, "lake-manifest.json"), encoding="utf-8"))
    return {p["name"]: {"rev": p.get("rev", "")} for p in m.get("packages", []) if p.get("type") == "git"}


def generator_packages():
    """The packages the blueprint site generator is built from (generator/lake-manifest.json), by
    name: their pinned revision, and the manifest's hash. The URLs are left out, as for
    `lake_packages`."""
    path = os.path.join(ROOT, "generator", "lake-manifest.json")
    if not os.path.exists(path):
        return None
    m = json.load(open(path, encoding="utf-8"))
    return {"lake_manifest_sha256": sha256_file(path),
            "packages": {p["name"].strip("\u00ab\u00bb"): {"rev": p.get("rev", "")}
                         for p in m.get("packages", []) if p.get("type") == "git"}}


def components(args):
    """The optional components selected for assembly, after the builder applies its defaults."""
    return {"generator": args.generator == "1", "books": args.books == "1", "manual": bool(args.docs_fingerprint)}


def component_problems(app, inp):
    """Require the recorded switches to agree with the files that assembly puts in the bundle."""
    if inp.get("schema") == LEGACY_INPUTS and "components" not in inp:
        return []
    flags = inp.get("components")
    resources = os.path.join(app, "Contents", "Resources")
    actual = {"manual": os.path.isfile(os.path.join(resources, "docs", "html-multi", "index.html")),
              "books": os.path.isfile(os.path.join(resources, "books", "reference", "index.html")),
              "generator": os.path.isfile(os.path.join(app, "Contents", "Frameworks", "libideil_vbp.dylib"))}
    if flags != actual or not all(type(v) is bool for v in flags.values()):
        return [f"{INPUTS_NAME}: expected components {actual}, got {flags!r}"]
    if actual["manual"] != os.path.isdir(os.path.join(resources, "docs", "html-multi")):
        return [f"{INPUTS_NAME}: manual without an index"]
    if actual["manual"] != isinstance(inp.get("manual"), dict) or (
            not actual["manual"] and (actual["books"] or "manual" not in inp or inp["manual"] is not None)):
        return [f"{INPUTS_NAME}: inconsistent manual selection"]
    return []


def inputs(args):
    """Write BUILD-INPUTS.json (see the module docstring) to args.out."""
    if args.books == "1" and not args.docs_fingerprint:
        print("build-manifest: the books require the manual", file=sys.stderr)
        return 1
    tc = toolchain_dir()
    toolchain = open(os.path.join(ROOT, "lean-toolchain"), encoding="utf-8").read().strip()
    tc_files = {f: sha256_file(os.path.join(tc, f)) for f in
                ("bin/lean", "bin/lake", "bin/clang", "bin/ld64.lld", "lib/lean/libleanrt.a",
                 "include/lean/lean.h") + RUNTIME_LIBS if tc and os.path.exists(os.path.join(tc, f))}
    vendored = {}
    for name in ("katex", "codicons", "vscode-theme", "licenses"):
        n, h = tree_hash(os.path.join(ROOT, "vendor", name))
        vendored[name] = {"files": n, "tree_sha256": h}
    sdk = sdk_of(args.rsp) if args.rsp else ""
    sdk_settings = os.path.join(sdk, "SDKSettings.json")
    sdk_version = ""
    if os.path.exists(sdk_settings):
        sdk_version = json.load(open(sdk_settings, encoding="utf-8")).get("Version", "")
    manual = None
    cad = None
    if args.rsp and args.trusted_digest:
        policy = os.path.join(os.path.dirname(os.path.dirname(args.rsp)), "cad-policy.json")
        with open(policy, encoding="utf-8") as f:
            cad = json.load(f)
        if cad["flavour"] != args.flavour or cad["signing"] != "ad-hoc":
            raise ValueError("inconsistent CAD signing profile")
    if args.docs_fingerprint:
        manual = {"fingerprint": args.docs_fingerprint,
                  "lake_manifest_sha256": sha256_file(os.path.join(ROOT, "manual/lake-manifest.json"))}
    doc = {
        "schema": INPUTS_SCHEMA,
        "version": args.version or re.search(r'def version : String := "([^"]+)"',
                                             open(os.path.join(ROOT, "Ideil/Core/Version.lean"),
                                                  encoding="utf-8").read()).group(1),
        "flavour": args.flavour,
        "components": components(args),
        "source": {"commit": args.commit, "tree": run(["/usr/bin/env", "-i", "PATH=/usr/bin:/bin", "GIT_CONFIG_GLOBAL=/dev/null",
                                                           "GIT_CONFIG_NOSYSTEM=1", "GIT_NO_REPLACE_OBJECTS=1",
                                                           "GIT_GRAFT_FILE=/dev/null", "/usr/bin/git", "-c",
                                                           "advice.graftFileDeprecated=false", "rev-parse",
                                                           "HEAD^{tree}"], cwd=ROOT),
                   "dirty": args.dirty == "1", "manifest_sha256": args.source_hash,
                   "manual_source_links": args.links},
        "toolchain": {"name": toolchain, "lean": run([os.path.join(tc, "bin/lean"), "--version"]) if tc else "",
                      "files": tc_files},
        "lake_manifest_sha256": sha256_file(os.path.join(ROOT, "lake-manifest.json")),
        "lake_packages": lake_packages(),
        "generator": generator_packages(),
        "vendored": vendored,
        "compiler": {"cc": run(["/usr/bin/cc", "--version"]),
                     "lean_clang": run([os.path.join(tc, "bin/clang"), "--version"]) if tc else "",
                     "lean_lld": run([os.path.join(tc, "bin/ld64.lld"), "--version"]) if tc else "",
                     "ld": run(["/usr/bin/ld", "-v"]),
                     **compile_sdk(run(["/usr/bin/xcrun", "--show-sdk-path"]))},
        "sdk": {"path": mapped(sdk), "version": sdk_version,
                "settings_sha256": sha256_file(sdk_settings) if os.path.exists(sdk_settings) else ""},
        "manual": manual,
        "settings": build_settings(os.environ),
        **({"cad": cad} if cad else {}),
        "host": {"macos": run(["/usr/bin/sw_vers", "-productVersion"]), "macos_build": run(["/usr/bin/sw_vers", "-buildVersion"]),
                 "cpu": run(["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"]), "arch": run(["/usr/bin/uname", "-m"])},
    }
    if args.trusted_digest:
        if not re.fullmatch(r"[0-9a-f]{64}", args.trusted_digest):
            print("build-manifest: inputs: the trusted digest is not 64 hexadecimal digits", file=sys.stderr)
            return 1
        doc["trusted_base_sha256"] = args.trusted_digest
    if args.figure_audit:
        if not re.fullmatch(r"[0-9a-f]{64}", args.figure_audit):
            print("build-manifest: inputs: the digest of the figures' audit is not 64 hexadecimal digits", file=sys.stderr)
            return 1
        doc["figure_audit_sha256"] = args.figure_audit
    problems = value_problems(doc)
    if problems:
        print("\n".join(f"build-manifest: inputs: {p}" for p in problems), file=sys.stderr)
        return 1
    write_json(args.out, doc)
    return 0


def write_json(path, doc):
    """Write doc as sorted, indented JSON with a final newline (the same bytes for the same doc)."""
    with open(path, "w", encoding="utf-8") as f:
        f.write(json.dumps(doc, indent=2, sort_keys=True, ensure_ascii=True) + "\n")


def value_problems(doc):
    """The manifest's values that name the builder's home or account (none for a clean doc)."""
    text = json.dumps(doc)
    out = []
    user = os.path.basename(HOME.rstrip("/"))
    if "/Users/" in text:
        out.append("a value holds /Users/: " + ", ".join(sorted(set(re.findall(r'/Users/[^"]*', text)))[:3]))
    if HOME and HOME != "/" and HOME in text:
        out.append("a value holds the home directory")
    if user and re.search(r'(^|[/"])' + re.escape(user) + r'([/"]|$)', text):
        out.append("a value holds the account name as a path part")
    return out


def extras(pairs):
    """`NAME=PATH` arguments as a dict."""
    out = {}
    for p in pairs or []:
        name, _, path = p.partition("=")
        out[name] = path
    return out


def bundle_files(app):
    """The bundle's files BUILD-OUTPUTS.json lists, relative to app, sorted."""
    out = []
    for d, _, fs in os.walk(app):
        for f in fs:
            rel = os.path.relpath(os.path.join(d, f), app)
            if rel == OUTPUTS_NAME or any(rel.startswith(s) for s in SKIP_PREFIXES):
                continue
            out.append(rel)
    return sorted(out, key=str.encode)


def outputs_doc(app, extra):
    """The BUILD-OUTPUTS.json document of app (and of the extra files) as it is now."""
    manual = None
    if os.path.isdir(os.path.join(app, MANUAL)):
        n, h = tree_hash(os.path.join(app, MANUAL))
        manual = {"path": MANUAL, "files": n, "tree_sha256": h}
    inp = os.path.join(app, INPUTS_NAME)
    return {"schema": OUTPUTS_SCHEMA, "normalisation": NORMALISATION,
            "inputs_sha256": sha256_file(inp) if os.path.exists(inp) else "",
            "files": {rel: file_entry(os.path.join(app, rel)) for rel in bundle_files(app)},
            "manual": manual,
            "extra": {name: file_entry(path) for name, path in sorted(extra.items())}}


def outputs(args):
    """Write BUILD-OUTPUTS.json for the bundle args.app to args.out."""
    write_json(args.out, outputs_doc(args.app, extras(args.extra)))
    return 0


def identity_of(app):
    """The IDEiLBuildIdentity of app's Info.plist, or ''."""
    try:
        with open(os.path.join(app, "Contents/Info.plist"), "rb") as f:
            return plistlib.load(f).get("IDEiLBuildIdentity", "")
    except (OSError, plistlib.InvalidFileException):
        return ""


def check(args):
    """Check the bundle args.app against its manifests (see the module docstring)."""
    app, problems = args.app, []
    docs = {}
    for name, schema in ((INPUTS_NAME, INPUTS_SCHEMA), (OUTPUTS_NAME, OUTPUTS_SCHEMA)):
        try:
            docs[name] = json.load(open(os.path.join(app, name), encoding="utf-8"))
        except (OSError, ValueError) as e:
            problems.append(f"{name}: {e}")
            continue
        if not isinstance(docs[name], dict):
            problems.append(f"{name}: expected an object")
            continue
        legacy = name == INPUTS_NAME and not args.current and docs[name].get("schema") == LEGACY_INPUTS
        if not legacy and docs[name].get("schema") != schema:
            problems.append(f"{name}: schema is {docs[name].get('schema')!r}, not {schema}")
        problems += [f"{name}: {p}" for p in value_problems(docs[name])]
    if problems:
        return report(problems)
    inp, outp = docs[INPUTS_NAME], docs[OUTPUTS_NAME]
    for key in ("flavour", "source", "toolchain", "vendored", "compiler", "sdk", "settings"):
        if key not in inp:
            problems.append(f"{INPUTS_NAME}: no {key}")
    if inp.get("flavour") not in ("product", "test"):
        problems.append(f"{INPUTS_NAME}: flavour {inp.get('flavour')!r}")
    problems += component_problems(app, inp)
    h = sha256_file(os.path.join(app, INPUTS_NAME))
    if outp.get("inputs_sha256") != h:
        problems.append(f"{OUTPUTS_NAME}: inputs_sha256 is not the hash of {INPUTS_NAME}")
    ident = identity_of(app)
    if f"inputs {h[:12]}," not in ident:
        problems.append(f"Info.plist identity {ident!r} does not name inputs {h[:12]}")
    now = outputs_doc(app, extras(args.extra))
    for rel in sorted(set(now["files"]) | set(outp.get("files", {})), key=str.encode):
        a, b = outp.get("files", {}).get(rel), now["files"].get(rel)
        if a is None:
            problems.append(f"{rel}: in the bundle, not in {OUTPUTS_NAME}")
        elif b is None:
            problems.append(f"{rel}: in {OUTPUTS_NAME}, not in the bundle")
        elif a != b:
            problems.append(f"{rel}: differs from {OUTPUTS_NAME}")
    if now["manual"] != outp.get("manual"):
        problems.append(f"{MANUAL}: the manual differs from {OUTPUTS_NAME}")
    for name, entry in now["extra"].items():
        if outp.get("extra", {}).get(name) != entry:
            problems.append(f"{name}: differs from {OUTPUTS_NAME}")
        if entry["macho"]:
            path = extras(args.extra)[name]
            with open(path, "rb") as f:
                problems += [f"{name}: {p}" for p in editor_problems(f.read(), ident)]
            why = codesign_problem(path)
            if why:
                problems.append(f"{name}: its signature: {why}")
    for rel, path in extras(args.same).items():
        a = now["files"].get(rel) or now["extra"].get(rel)
        if a is None or a["sha256"] != file_entry(path)["sha256"]:
            problems.append(f"{rel}: its normalised hash is not the one of {mapped(path)}")
    if not problems:
        if "components" not in inp:
            print("build-manifest: legacy record without a component selection")
        print(f"build-manifest: {app}: {len(now['files'])} files, the manual "
              f"{'(' + str(now['manual']['files']) + ' files)' if now['manual'] else 'absent'}, "
              f"{len(now['extra'])} extra; inputs {h[:12]} ({inp['flavour']})")
    return report(problems)


def report(problems):
    """Print each problem; the exit status (1 when there is one)."""
    for p in problems:
        print(f"build-manifest: {p}")
    return 1 if problems else 0


# The worker beside the terminal editor: each name in OUT and the bundle file its link leads to
# (Ideil.Engine.Supervised.findWorker, Ideil.Engine.SharedRuntime.findShared), and the folder of the
# libraries that come with the app (Ideil.Project.Bundled.locate, which finds their plugins in the
# bundle from the folder's real path).
BESIDE = (("ideil-engine", "Contents/MacOS/ideil-engine"),
          ("ideil-engine-rt", "Contents/MacOS/ideil-engine-rt"),
          ("libideil_engine.dylib", "Contents/Frameworks/libideil_engine.dylib"),
          ("lean-libs", "Contents/Resources/lean-libs"))


def beside_problems(out, app):
    """What is wrong with the worker beside the terminal editor in out (see `BESIDE`): a name that
    is not a relative symbolic link, or whose link does not lead to the bundle's own file."""
    problems = []
    for name, rel in BESIDE:
        link, target = os.path.join(out, name), os.path.join(app, rel)
        if not os.path.islink(link):
            problems.append(f"{name}: not a symbolic link beside the terminal editor")
            continue
        if os.path.isabs(os.readlink(link)):
            problems.append(f"{name}: its link is absolute ({os.readlink(link)})")
        if not os.path.exists(target):
            problems.append(f"{name}: the bundle has no {rel}")
        elif not os.path.exists(link) or not os.path.samefile(link, target):
            problems.append(f"{name}: its link does not lead to the bundle's {rel}")
    return problems


def beside(args):
    """Write (with --make) and check the worker's links beside the terminal editor."""
    if args.make:
        for name, rel in BESIDE:
            link = os.path.join(args.out, name)
            if os.path.lexists(link):
                os.remove(link)
            os.symlink(os.path.relpath(os.path.join(args.app, rel), args.out), link)
    problems = beside_problems(args.out, args.app)
    if not problems:
        print(f"build-manifest: the terminal editor in {mapped(args.out)} runs the bundle's worker "
              f"({', '.join(n for n, _ in BESIDE)}: relative links into the bundle)")
    return report(problems)


def user_strings(data):
    """The printable strings of data that contain /Users/, each once."""
    out, at = set(), data.find(b"/Users/")
    while at >= 0:
        s = at
        while s > 0 and 0x20 <= data[s - 1] < 0x7F:
            s -= 1
        e = at
        while e < len(data) and 0x20 <= data[e] < 0x7F:
            e += 1
        out.add(data[s:e].decode("ascii"))
        at = data.find(b"/Users/", e)
    return out


def allowed_strings(tc):
    """The /Users/ strings of the toolchain's own libraries (lib/lean/*.a)."""
    out = set()
    lib = os.path.join(tc, "lib", "lean")
    if os.path.isdir(lib):
        for f in sorted(os.listdir(lib)):
            if f.endswith(".a"):
                with open(os.path.join(lib, f), "rb") as fh:
                    out |= user_strings(fh.read())
    return out


def paths(args):
    """Fail when a file holds a /Users/ string the toolchain's libraries do not (see the docstring)."""
    allowed = allowed_strings(args.toolchain or toolchain_dir())
    problems, seen = [], 0
    for f in args.files:
        with open(f, "rb") as fh:
            found = user_strings(fh.read())
        seen += len(found)
        problems += [f"{mapped(f)}: {s!r}" for s in sorted(found - allowed)]
    if not problems:
        print(f"build-manifest: no /Users/ path of this build in {len(args.files)} files "
              f"({seen} strings from the toolchain's own libraries)")
    return report(problems)


def selftest(_args):
    """Planted inputs: a home path caught, a toolchain string allowed, the slot and the signature
    normalised away, a flipped byte, a leaking manifest value and a broken manifest caught; the
    worker's links beside the terminal editor written, kept by a copy of the folder, leading nowhere
    without the bundle, and a copy in a link's place caught."""
    ok = True

    def expect(name, cond):
        """Print one result line; remember a failure."""
        nonlocal ok
        print(("  ok   " if cond else "  FAIL ") + name)
        ok = ok and cond
    with tempfile.TemporaryDirectory(prefix="manifest-selftest-") as d:
        record = os.path.join(d, "options.json")
        hashes = set()
        for gen in ("0", "1"):
            for docs, books in ((None, "0"), ("a" * 64, "0"), ("a" * 64, "1")):
                args = argparse_ns(generator=gen, books=books, docs_fingerprint=docs)
                write_json(record, {"components": components(args)})
                hashes.add(sha256_file(record)[:12])
        expect("all six component selections have distinct input labels", len(hashes) == 6)
        flags = {"generator": False, "books": False, "manual": False}
        expect("missing, stale and non-boolean component selections fail",
               not component_problems(d, {"components": flags, "manual": None}) and component_problems(d, {}) != []
               and component_problems(d, {"components": dict(flags, generator=True)}) != []
               and component_problems(d, {"components": dict(flags, books=0), "manual": None}) != [])
        tc = os.path.join(d, "tc")
        os.makedirs(os.path.join(tc, "lib", "lean"))
        with open(os.path.join(tc, "lib", "lean", "libx.a"), "wb") as f:
            f.write(b"\0/Users/runner/work/x.cpp\0")
        good, bad = os.path.join(d, "good"), os.path.join(d, "bad")
        with open(good, "wb") as f:
            f.write(b"\x01/Users/runner/work/x.cpp\x00text")
        with open(bad, "wb") as f:
            f.write(b"\x01/Users/someone/.elan/lean.h\x00")
        ns = argparse_ns(toolchain=tc, files=[good])
        expect("a toolchain string is allowed", quiet(paths, ns) == 0)
        expect("a home path is caught", quiet(paths, argparse_ns(toolchain=tc, files=[good, bad])) == 1)
        slot = MARKER + b"#" * SLOT
        a = b"head" + slot + b"tail"
        b = b"head" + MARKER + b"0.0.1 (commit x)".ljust(SLOT, b"#") + b"tail"
        expect("a stamped slot hashes as an unstamped one", normal_macho(a) == normal_macho(b))
        expect("a flipped byte is not normalised away", normal_macho(a) != normal_macho(a.replace(b"tail", b"tbil")))
        expect("two slots are refused", raises(lambda: normal_macho(slot + slot)))
        expect("a manifest naming the home is caught", value_problems({"p": HOME + "/x"}) != [])
        none = compile_sdk("")
        expect("no SDK from xcrun is recorded as not found, and as no folder",
               none == {"sdk": "", "sdk_version": "", "sdk_settings_sha256": "", "sdk_found": False}
               and compile_sdk(os.path.join(d, "no-such.sdk")) == none)
        sdk = os.path.join(d, "sdks", "MacOSX27.2.sdk")
        os.makedirs(sdk)
        with open(os.path.join(sdk, "SDKSettings.json"), "w", encoding="utf-8") as f:
            f.write('{"Version": "27.2"}\n')
        os.symlink("MacOSX27.2.sdk", os.path.join(d, "sdks", "MacOSX.sdk"))
        got = compile_sdk(os.path.join(d, "sdks", "MacOSX.sdk"))
        expect("the compile SDK is recorded by its resolved folder, its version and its settings' hash",
               got["sdk"].endswith("/sdks/MacOSX27.2.sdk") and got["sdk_version"] == "27.2" and got["sdk_found"]
               and got["sdk_settings_sha256"] == sha256_file(os.path.join(sdk, "SDKSettings.json")))
        st = build_settings({"SDKROOT": "/shim/MacOSX.sdk", "IDEIL_MACOS_SDK": "/x/MacOSX26.5.sdk"})
        expect("the settings record the link SDK's override and no SDKROOT",
               "SDKROOT" not in st and st["IDEIL_MACOS_SDK"] == "/x/MacOSX26.5.sdk"
               and build_settings({})["IDEIL_MACOS_SDK"] == "" and "/shim" not in json.dumps(st))
        expect("a manifest naming /Users/ is caught", value_problems({"p": "/Users/x/y"}) != [])
        expect("a mapped manifest passes", value_problems({"p": mapped(os.path.join(HOME, "x"))}) == [])
        signed1, signed2 = fake_macho(b"code" + slot, 40), fake_macho(b"code" + slot, 72)
        expect("two signatures of one binary normalise to the same bytes",
               normal_macho(signed1) == normal_macho(signed2) and len(signed1) != len(signed2))
        expect("a signed binary's code is kept", normal_macho(fake_macho(b"cod2" + slot, 40)) != normal_macho(signed1))
        ident = "0.0.1 (commit x)"
        editor = fake_macho(b"code" + MARKER + stamped_slot(ident), 40)
        expect("a stamped, signed editor has no problem", editor_problems(editor, ident) == [])
        expect("bytes after the editor's signature are caught",
               len(editor_problems(editor + b"\0" * 8, ident)) == 1
               and "does not end exactly" in editor_problems(editor + b"\0" * 8, ident)[0])
        expect("bytes after a signature are never normalised away",
               raises(lambda: normal_macho(signed1 + b"\0" * 8)))
        short = bytearray(signed1)
        struct.pack_into("<I", short, 32 + 72 + 8 + 4, 1 << 30)
        expect("a signature that runs past the end of the file is refused", raises(lambda: normal_macho(short)))
        expect("a universal (fat) Mach-O file is refused",
               raises(lambda: normal_macho(struct.pack(">II", 0xCAFEBABE, 1) + bytes(64))))
        expect("a 32-bit Mach-O file is refused", raises(lambda: normal_macho(struct.pack("<I", 0xFEEDFACE) + bytes(64))))
        bent = bytearray(signed1)
        struct.pack_into("<I", bent, 20, 80)
        expect("load commands that run past sizeofcmds are refused", raises(lambda: normal_macho(bent)))
        expect("a well-formed planted binary is taken (the two plants below differ from it in one rule each)",
               not raises(lambda: normal_macho(fake_macho(b"code" + slot, 40))))
        expect("load commands that end before sizeofcmds (8 bytes left in it) are refused",
               raises(lambda: normal_macho(fake_macho(b"code" + slot, 40, slack=8))))
        expect("two LC_CODE_SIGNATURE commands are refused",
               raises(lambda: normal_macho(fake_macho(b"code" + slot, 40, sigs=2))))
        expect("an editor with another identity is caught",
               editor_problems(editor, "0.0.9-FORGED") == ["its identity is not this build's"])
        expect("an unstamped editor is caught", editor_problems(signed1, ident) == ["its identity is not this build's"])
        app = os.path.join(d, "X.app")
        os.makedirs(os.path.join(app, "Contents/Resources"))
        with open(os.path.join(app, "Contents/Resources/f.txt"), "w") as f:
            f.write("one\n")
        with open(os.path.join(app, INPUTS_NAME), "w") as f:
            f.write("{}\n")
        doc = outputs_doc(app, {})
        expect("the outputs list every file but themselves", sorted(doc["files"]) == [INPUTS_NAME, "Contents/Resources/f.txt"])
        write_json(os.path.join(app, OUTPUTS_NAME), doc)
        expect("an unchanged bundle hashes the same", outputs_doc(app, {})["files"] == doc["files"])
        with open(os.path.join(app, "Contents/Resources/f.txt"), "w") as f:
            f.write("two\n")
        expect("a changed file is caught", outputs_doc(app, {})["files"] != doc["files"])
        expect("an empty inputs manifest fails the check",
               quiet(check, argparse_ns(app=app, extra=[], same=[], current=False)) == 1)
        # the worker beside the terminal editor: links into the bundle, a copy of the folder, the
        # editor moved away from the bundle, a copy in the link's place
        out = os.path.join(d, "dist")
        bun = os.path.join(out, "IDEiL.app")
        for _, rel in BESIDE:
            os.makedirs(os.path.dirname(os.path.join(bun, rel)), exist_ok=True)
            with open(os.path.join(bun, rel), "w") as f:
                f.write(rel)
        expect("no worker beside the terminal editor is caught", beside_problems(out, bun) != [])
        expect("the links are written and lead into the bundle",
               quiet(beside, argparse_ns(out=out, app=bun, make=True)) == 0)
        moved = os.path.join(d, "moved")
        shutil.copytree(out, moved, symlinks=True)
        expect("a copy of the folder keeps the links",
               beside_problems(moved, os.path.join(moved, "IDEiL.app")) == [])
        alone = os.path.join(d, "alone")
        os.makedirs(alone)
        for name, _ in BESIDE:
            shutil.copy(os.path.join(out, name), os.path.join(alone, name), follow_symlinks=False)
        expect("a link without the bundle beside it leads nowhere",
               not os.path.exists(os.path.join(alone, "ideil-engine")))
        os.remove(os.path.join(out, "ideil-engine"))
        shutil.copy(os.path.join(bun, "Contents/MacOS/ideil-engine"), os.path.join(out, "ideil-engine"))
        expect("a copy in the link's place is caught",
               beside_problems(out, bun) == ["ideil-engine: not a symbolic link beside the terminal editor"])
    print("build-manifest selftest: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def fake_macho(code, sig_size, sigs=1, slack=0):
    """A minimal thin 64-bit Mach-O: a header, a __LINKEDIT segment and `sigs` LC_CODE_SIGNATURE
    commands (each naming the one blob), `slack` zero bytes that the header's `sizeofcmds` counts
    after the commands, then code and a signature blob of sig_size bytes (the segment's sizes
    follow the blob's)."""
    hdr, seg, sig = 32, 72, 16
    cmds = seg + sig * sigs
    dataoff = hdr + cmds + slack + len(code)
    out = bytearray(struct.pack("<IiiIIIII", 0xFEEDFACF, 0x0100000C, 0, 2, 1 + sigs, cmds + slack, 0, 0))
    out += struct.pack("<II16sQQQQiiII", 0x19, seg, b"__LINKEDIT", 0, 0x4000 + sig_size, 0,
                       len(code) + sig_size, 1, 1, 0, 0)
    out += struct.pack("<IIII", 0x1D, sig, dataoff, sig_size) * sigs
    return bytes(out + b"\0" * slack + code + b"S" * sig_size)


def argparse_ns(**kw):
    """A namespace with the given attributes (the self-test's arguments)."""
    import argparse
    return argparse.Namespace(**kw)


def quiet(fn, ns):
    """fn(ns) with its output discarded; its exit status."""
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return fn(ns)


def raises(fn):
    """Whether fn() raises ValueError."""
    try:
        fn()
    except ValueError:
        return True
    return False


def main(argv):
    """Parse the command line and run the subcommand; the exit status."""
    import argparse
    ap = argparse.ArgumentParser(prog="build-manifest.py")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("inputs")
    p.add_argument("out")
    p.add_argument("--flavour", required=True, choices=("product", "test"))
    p.add_argument("--source-hash", required=True)
    p.add_argument("--commit", required=True)
    p.add_argument("--dirty", required=True, choices=("0", "1"))
    p.add_argument("--links", required=True)
    p.add_argument("--rsp")
    p.add_argument("--generator", required=True, choices=("0", "1"))
    p.add_argument("--books", required=True, choices=("0", "1"))
    p.add_argument("--docs-fingerprint")
    p.add_argument("--version")
    p.add_argument("--trusted-digest")
    p.add_argument("--figure-audit")
    p = sub.add_parser("outputs")
    p.add_argument("app")
    p.add_argument("out")
    p.add_argument("--extra", action="append")
    p = sub.add_parser("check")
    p.add_argument("--current", action="store_true", help="require the current input schema for a new build")
    p.add_argument("app")
    p.add_argument("--extra", action="append")
    p.add_argument("--same", action="append")
    p = sub.add_parser("paths")
    p.add_argument("--toolchain")
    p.add_argument("files", nargs="+")
    p = sub.add_parser("normal")
    p.add_argument("file")
    p = sub.add_parser("beside")
    p.add_argument("out")
    p.add_argument("app")
    p.add_argument("--make", action="store_true")
    sub.add_parser("selftest")
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    try:
        if args.cmd == "normal":
            print(file_entry(args.file)["sha256"])
            return 0
        return {"inputs": inputs, "outputs": outputs, "check": check, "paths": paths,
                "beside": beside, "selftest": selftest}[args.cmd](args)
    except ValueError as e:
        print(f"build-manifest: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
