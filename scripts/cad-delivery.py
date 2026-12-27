#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Finalize the CAD delivery between Lake builds and check its links and complete byte records.

Run in a private build with the pinned toolchain. Never start any program under inspection.
Only the test build runs under phase A. Product inputs come from the sealed build.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys


def release():
    """Use the same signing and normalization policy as the last comparison."""
    spec = importlib.util.spec_from_file_location("release_data", Path(__file__).with_name("release-data.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RD = release()
BM = RD.BM
BUILD = Path(".lake/build")
CAD = Path("cadview") / BUILD
KERNEL = Path(".lake/packages/leancad") / BUILD
SKETCH = Path("sketch") / BUILD
LIBS = BUILD / "lean-libs"
HELPER = "cad-measure"
ENTRY = "cad-entry"
PLUGINS = ("libleancad_LeanKernel.dylib", "libcadview_CadView.dylib")
LIST = ("leancad libleancad_LeanKernel.dylib LeanKernel -\n"
        "cadview libcadview_CadView.dylib CadView leancad\n"
        "sketch - SketchView,Sketch,SketchNumeric leancad\n")
MEASURE = CAD / "cad-final" / HELPER
RECEIPT = Path("cadview/CadView/Cad/helper.receipt")
FINAL = BUILD / "cad-final"
POLICY = BUILD / "cad-policy.json"
PINS = BUILD / "cad-records.txt"
INVENTORY = BUILD / "cad-inventory.json"
EVIDENCE = BUILD / "cad-links.json"
TARGET = "arm64-apple-darwin24.6.0"
SYSTEM = ["/usr/lib/libc++.dylib", "/usr/lib/libSystem.B.dylib"]
RUNTIME = ["libleanshared.dylib", "libleanshared_1.dylib", "libleanshared_2.dylib",
           "libInit_shared.dylib", "libLake_shared.dylib"]
KERNEL_MODULES = """Surd Interval Integral Val Surf Refusal Tol Trace Alg Along Tubed Curve Solid Bounds
Brep Crossing Measure Checked Tags Ops Fit Step Skin Edit Knit Net Sweep Roll Touch Blend Carry Around
Lofted Closed Loft Mould Thread Offset Ellipsoid Follow Round Plainer Bodies Pipe Cast Carried Spin Slide
Draw Held LoftBody LoftBuilt LoftCells LoftDraw LoftOutline LoftPair LoftShown NetMesh Patch PatchCell Tight
TightGraph TightPoly TightWords Account Bezier Extent LoftStated Own Region Reread TightOpen TightRound
TightSeek Quick Upon LoftUpon
Apart Approx ApproxFeature ApproxPath ApproxRoom ApproxShape Copies Cutting Feature Fewer Holes Joining LoftFeature
Gear Outlined Overlap Owners Parting Planes Repeats Room Select Setback Several"""
KERNEL_NAMES = ["LeanKernel"] + ["LeanKernel/" + n for n in KERNEL_MODULES.split()]
# CadView imports the umbrella module. Its camera also imports LeanKernel.Draw directly, the printer of
# closed forms LeanKernel.Val, and the check of a recipe's numbers LeanKernel.Brep.
CAD_KERNEL_IMPORTS = ["LeanKernel", "LeanKernel/Brep", "LeanKernel/Draw", "LeanKernel/Val"]
DATA_NAMES = ["CadView/" + n for n in ("Scene/Basic", "Scene/Format", "Cad/Exactness",
                                        "Cad/ClosedForm", "Cad/NumberForm", "Cad/Report",
                                        "Cad/MeasureData")]
CAD_NAMES = DATA_NAMES + ["CadView", "CadView/Cad", "CadView/Scene", "CadView/Scene/Encode",
                          "CadView/Scene/Decode", "CadView/Scene/Color", "CadView/Scene/Merge"] + ["CadView/Cad/" + n for n in """
Link Weaker Recheck Record MeasureBind MeasurePolicy MeasureParent MeasureMemo Source Start Shown Dispatch Command Cast
View
Mesh/Chart Mesh/Curve Mesh/Crossing Mesh/Polygon Mesh/Surface Mesh/Face Mesh MeasurePin LoftKind Write
Allowed BodyFilter Feature Picks Print Print/Body Print/Closed Print/File Print/Stl Print/ThreeMf Print/Tree
SeveralReport SeveralStep SeveralView Step""".split()]
# The sketcher with the command `#sketch`. It has no plugin.
SKETCH_NAMES = """SketchView SketchView/Source SketchView/Record SketchView/Text SketchView/Command SketchView/View
Sketch Sketch/Model Sketch/Build Sketch/Exact Sketch/Check Sketch/Plan Sketch/Solve Sketch/Place Sketch/Status
Sketch/Profile SketchNumeric SketchNumeric/Geometry SketchNumeric/Iteration
Sketch/Feature Sketch/Plane Sketch/Reference Sketch/Smooth SketchView/Keep""".split()
MODULES = {f"{pkg}/{n}.olean": root / "lib/lean" / (n + ".olean")
           for pkg, root, names in [("leancad", KERNEL, KERNEL_NAMES), ("cadview", CAD, CAD_NAMES),
                                 ("sketch", SKETCH, SKETCH_NAMES)]
           for n in names}
MAC = "Contents/MacOS/"
FW = "Contents/Frameworks/"
RES = "Contents/Resources/"
LOCATIONS = {HELPER: MAC + HELPER, ENTRY: MAC + ENTRY, **{n: FW + n for n in PLUGINS}}
IDS = {HELPER: "cad-measure", ENTRY: "cad-entry", PLUGINS[0]: "leancad", PLUGINS[1]: "cadview"}


def require(ok, reason):
    """Fail closed also when the interpreter disables assertions."""
    if not ok:
        raise ValueError(str(reason))


def regular(p):
    """Inspected inputs have a physical path and no intervening link."""
    p = Path(p)
    require(p.resolve(strict=True) == p.absolute() and p.is_file(), f"redirected or invalid file {p}")
    return p


def pin(p):
    """Return the command's ordered size and SHA-256 pair."""
    p = regular(p)
    require(0 < p.stat().st_size <= 512 << 20, f"invalid size {p}")
    return [p.stat().st_size, BM.sha256_file(p)]


def encoded(value):
    """Use the compact JSON representation of tuples and arrays in the Lean identity."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def write(p, data):
    """Publish complete data only in this build tree, with no writes on replay."""
    if p.exists() and regular(p).read_bytes() == data:
        return
    tmp = p.with_name(p.name + ".new")
    with tmp.open("xb") as f:
        f.write(data)
    tmp.replace(p)


def profile(flavour):
    """Fix the local ad hoc policy, including identifiers, before either link."""
    rules = {}
    for name, path in LOCATIONS.items():
        flags, ents = RD.signing_policy("-", path) if flavour == "product" else (2, {})
        require(flags in (2, 2 | RD.RUNTIME) and not ents, "unreviewed CAD signing rule")
        rules[name] = dict(identifier="io.github.eric-vergo.ideil-cad." + IDS[name],
                           flags=flags, entitlements=ents)
    return dict(version=1, target=TARGET, flavour=flavour, signer=pin("/usr/bin/codesign"),
                signing="ad-hoc", rules=rules)


def signature(file, rule):
    """Strictly verify the whole signature, code directory, identifier and entitlements."""
    subprocess.run(["/usr/bin/codesign", "--verify", "--strict", file], check=True)
    desc = subprocess.run(["/usr/bin/codesign", "-dvv", file], check=True, capture_output=True)
    require(("Identifier=" + rule["identifier"]).encode() in desc.stderr.splitlines(), f"identifier {file}")
    require(BM.signature_info(file.read_bytes()) == (rule["flags"], rule["entitlements"]),
            f"signature policy {file}")


def derivative(policy, src, dest, publish):
    """Sign a separate copy once. Keep the linked bytes, arguments and maps intact."""
    name = src.name
    rule = policy["rules"][name]
    source = pin(src)
    if publish:
        dest.parent.mkdir(exist_ok=True)
        tmp = dest.with_name(name + ".signing")
        with tmp.open("xb") as f:
            f.write(src.read_bytes())
        tmp.chmod(0o755)
        runtime = ["--options", "runtime"] if rule["flags"] & RD.RUNTIME else []
        subprocess.run(["/usr/bin/codesign", "--force", "--sign", "-", "--identifier",
                        rule["identifier"], *runtime, tmp], check=True)
        tmp.replace(dest)
    signed = pin(dest)
    require(BM.MARKER not in dest.read_bytes(), f"unexpected identity slot in {dest}")
    signature(dest, rule)
    normal = BM.file_entry(src)
    require(normal["macho"] and BM.file_entry(dest) == normal, f"different linked code {dest}")
    return dict(link=str(src), response=str(src) + ".rsp", original=source, signed=signed,
                normalized=normal["sha256"], policy={**policy, "rules": {name: rule}})


def libraries(file):
    """List the dynamic dependencies in load order, including a library's own name."""
    lines = subprocess.check_output(["/usr/bin/otool", "-L", regular(file)], text=True).splitlines()
    require(len(lines) > 1, f"no dependencies of {file}")
    return [line.strip().split(" (compatibility")[0] for line in lines[1:]]


def exports(file):
    """Return all external definitions, including the generated ones."""
    names = subprocess.check_output(["/usr/bin/nm", "-gjU", regular(file)]).splitlines()
    require(names or file.name in RUNTIME[1:4], f"no exports of {file}")
    return set(names)


def plugin(file, index):
    """Require the declared install name, imports, resolved symbols and initializers."""
    expected = ["@rpath/" + n for n in reversed(PLUGINS[:index+1])]
    require(libraries(file) == expected + ["@rpath/libleanshared.dylib", SYSTEM[1]], f"imports {file}")
    ids = subprocess.check_output(["/usr/bin/otool", "-D", file], text=True).splitlines()
    require(ids[1:] == [expected[0]], f"install name {file}")
    imports = subprocess.check_output(["/usr/bin/nm", "-um", file], text=True).splitlines()
    allowed = ["libSystem", "libleanshared"] + (["libleancad_LeanKernel"] if index else [])
    require(imports and all(line.endswith(tuple(f"(from {n})" for n in allowed)) for line in imports),
            f"unbound reference {file}")
    required = {"_initialize_leancad_" + n.replace("/", "_") for n in CAD_KERNEL_IMPORTS}
    if index:
        require(any(line.endswith("(from libleancad_LeanKernel)") for line in imports), "no kernel imports")
        actual = {word for line in imports if line.endswith("(from libleancad_LeanKernel)")
                  for word in line.split() if word.startswith("_initialize_leancad_")}
        require(actual == required, f"kernel initializer imports of {file}")
    symbols = exports(file)
    needed = {n.encode() for n in required} if not index else {
        b"_initialize_cadview_CadView_Cad_Cast",
        b"_initialize_cadview_CadStartup", b"_initialize_cadview_CadView",
        b"_initialize_cadview_CadView_Cad_Dispatch", b"_initialize_cadview_CadView_Cad_MeasurePin",
        b"_initialize_cadview_CadView_Cad_Start"}
    require(needed <= symbols, f"missing initializer in {file}")
    return symbols


def response(file):
    """Read exactly one canonical quoted argument per complete line."""
    text = regular(str(file) + ".rsp").read_text()
    args = [json.loads(line) for line in text.splitlines()]
    require(args and text == "".join(json.dumps(a, ensure_ascii=False) + "\n" for a in args),
            f"bad link response {file}")
    return args


def objects(root, names):
    """The sole allowed origin of each native module object."""
    return [str((root / "ir" / (n + ".c.o.export")).absolute()) for n in names]


def initializers(name):
    """The exact initializer set for this particular helper or plugin."""
    cad = CAD_NAMES + ["CadStartup"] if name == PLUGINS[1] else []
    if name == HELPER:
        cad = DATA_NAMES + ["MeasureMain"]
    # The product check reads both definitions and imported initializers.
    kernel = KERNEL_NAMES if name in (HELPER, PLUGINS[0]) else (CAD_KERNEL_IMPORTS if name == PLUGINS[1] else [])
    return {f"_initialize_{pkg}_" + n.replace("/", "_")
            for pkg, names in [("cadview", cad), ("leancad", kernel)] for n in names}


def evidence(file, objs):
    """Record object digests with the unmodified response and link identity."""
    return dict(response=pin(str(file) + ".rsp"), link=pin(file),
                objects={str(Path(o).relative_to(Path.cwd())): pin(o) for o in objs})


def helper_link(tc):
    """Enforce the data-only import and object lists and the static link recipe."""
    src = CAD / "bin" / HELPER
    args = response(src)
    objs = objects(CAD, ["MeasureMain", *DATA_NAMES]) + objects(KERNEL, KERNEL_NAMES)
    arts = {n.replace("/", "."): [[str((d / "lib/lean" / (n + ".olean")).absolute())]]
            for d, ns in [(KERNEL, KERNEL_NAMES), (CAD, DATA_NAMES)] for n in ns}
    setup = json.loads(regular(CAD / "ir/MeasureMain.setup.json").read_bytes())
    require(setup["name"] == "MeasureMain" and not setup["plugins"] and not setup["dynlibs"]
            and setup["importArts"] == arts, "measurement import closure")
    flags = ["-L", f"{tc}/lib/lean", "--sysroot", str(tc), "-L", f"{tc}/lib", "-L", f"{tc}/lib/libc",
             "-fuse-ld=lld", "-lleancpp", "-lInit", "-lStd", "-lLean", "-lleanrt", "-lcadical",
             "-lc++", "-lLake", "-lLeanExport", "-lgmp", "-luv", "-lssl", "-lcrypto", "-Wl,-dead_strip"]
    require(sorted(args[:len(objs)]) == sorted(objs) and args[len(objs):] == flags,
            "measurement link closure")
    require(libraries(src) == SYSTEM, "measurement libraries")
    return evidence(src, objs)


def plugin_link(tc, index):
    """Require exact search paths, map, objects, dependency and closed linker flags."""
    name = PLUGINS[index]
    lib = BUILD.absolute() / "lib"
    src = lib / name
    args = response(src)
    objs = objects(CAD, [*CAD_NAMES, "CadStartup"]) if index else objects(KERNEL, KERNEL_NAMES)
    flags = [f"-L{lib}", "-lleancad_LeanKernel"] if index else []
    flags += ["-fuse-ld=lld", "-nostdlib", "-target", TARGET, f"-L{tc}/lib/libc", f"--sysroot={tc}",
              f"-L{tc}/lib", f"-L{tc}/lib/lean", f"-Wl,-map,{src}.map", f"-Wl,-install_name,@rpath/{name}",
              "-Wl,-undefined,error", "-Wl,-dead_strip", "-lleanshared", "-lSystem"]
    require(sorted(args[:len(objs)]) == sorted(objs) and args[len(objs):] == flags, f"link closure {name}")
    linkmap = regular(str(src) + ".map")
    lines = linkmap.read_text().splitlines()
    table = lines[3:lines.index("# Sections:")]
    inputs = ["linker synthesized", *args[:len(objs)]]
    if index:
        inputs.append(str(lib / PLUGINS[0]))
    inputs += [f"{tc}/lib/lean/libleanshared.dylib", f"{tc}/lib/libc/libSystem.tbd"]
    require(lines[:3] == [f"# Path: {src}", "# Arch: arm64", "# Object files:"] and
            table == [f"[{i:3d}] {p}" for i, p in enumerate(inputs)], f"map inputs {name}")
    return dict(evidence(src, objs), map=pin(linkmap))


def check_modules(folder, build=False):
    """Reject a stale or redirected module or list, and any unlisted file."""
    expected = set(MODULES) | {"libraries.txt"}
    if build:
        expected.update({"libraries.txt.hash", "libraries.txt.trace"})
    found = set()
    for p in folder.rglob("*"):
        require(not p.is_symlink(), f"link in {folder}")
        if not p.is_dir():
            found.add(str(regular(p).relative_to(folder)))
    require(found == expected, f"module inventory {found ^ expected}")
    require((folder / "libraries.txt").read_bytes() == LIST.encode(), "library order, roots or dependencies")
    if build:
        for name, src in MODULES.items():
            require(pin(folder / name) == pin(src), f"stale staged module {name}")


def tools(tc):
    """Independently identify both tools and all five ordered runtime files."""
    expected = {}
    for line in (Path(__file__).parent / "toolchain-pins.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            h, name = line.split(maxsplit=1)
            require(name not in expected, f"duplicate toolchain pin {name}")
            expected[name] = h
    files = {}
    for name in ["bin/lean", "bin/lake"] + ["lib/lean/" + n for n in RUNTIME]:
        p = tc / name
        record = pin(p)
        require(expected[name] == record[1], f"toolchain mismatch {name}")
        allowed = SYSTEM + ["@rpath/" + lib for lib in RUNTIME]
        require(all(d in allowed for d in libraries(p)), f"unexpected dependency of {name}")
        files[name] = record
    return files


def records(tc, folder, plugins, helper):
    """Reconstruct both the canonical identity and the entire input to the compiled identity."""
    hashes = tools(tc)
    files = {"tool/" + n: v for n, v in hashes.items() if n.startswith("bin/")}
    files["bin/" + HELPER] = pin(helper)
    files.update({"lean-libs/" + n: pin(folder / n) for n in [*MODULES, "libraries.txt"]})
    files.update({"lib/" + n: pin(plugins / n) for n in PLUGINS})
    rows = [[n, files[n]] for n in sorted(files)] + [[n, hashes["lib/lean/" + n]] for n in RUNTIME]
    return dict(files=rows, identity=BM.sha256_bytes(encoded(rows)), measure=files["bin/" + HELPER])


def hosts(flavour):
    """Bundle-relative and build-relative paths for each consumer and the system launcher."""
    paths = {**RD.PROGRAMS, "ideil": RD.EDITOR}
    del paths[MAC + HELPER]
    result = {}
    for rel, source in paths.items():
        name = str(Path(source).relative_to(BUILD))
        if flavour == "test" and rel in (MAC + "IDEiL", "ideil"):
            require(name.endswith("-product"), f"unknown product path {name}")
            name = name[:-len("-product")]
        result[rel] = name
    return result


def host_link(file, protected, pins):
    """Check each host's object origins and restrict overlap to the same shared scene objects."""
    args = response(file)
    objs = [p for p in args if p.endswith((".c.o.export", ".c.o.noexport", ".o", ".a"))]
    require(len(objs) == len(set(objs)) > 0, f"missing or repeated object in {file}")
    system_launcher = file.name == "ideil-engine-rt"
    editor = file.name in ("ideil", "ideil-product", "ideil-gui", "ideil-gui-product")
    if not system_launcher:
        roots = ["Ideil/Engine/CadPins.lean", "Ideil/Engine/RuntimePins.lean"]
        for obj in objects(BUILD, [str(regular(p).with_suffix("")) for p in roots]):
            require(objs.count(obj) == 1, f"{file} missing {obj}")
        hashes = set(re.findall(rb"[0-9a-f]{64}", file.read_bytes()))
        require(all(h.encode() in hashes for _, (_, h) in pins["files"]), f"missing linked pins in {file}")
    scene = set(objects(CAD, [n for n in CAD_NAMES if n.startswith("CadView/Scene")]))
    allowed = set()
    for obj in objs:
        if any(f"/{pkg}/.lake/" in obj for pkg in ("cadview", "leancad", "sketch")):
            require(editor and obj in scene, f"unexpected CAD input {obj} in {file}")
            allowed.update(exports(Path(obj)))
    common = exports(file) & protected
    require(common <= allowed, f"CAD symbols in {file}: {sorted(common - allowed)[:3]}")
    deps = libraries(file)
    if file.name.startswith("ideil-gui"):
        require(all(p.startswith(("/System/Library/Frameworks/", "/usr/lib/")) for p in deps),
                f"non-system dependency of {file}")
    elif file.name == "libideil_engine.dylib":
        require(deps == ["@rpath/" + n for n in [file.name, *RUNTIME]] + SYSTEM, f"engine imports {file}")
    else:
        require(deps == (SYSTEM[1:] if system_launcher else SYSTEM), f"unexpected imports of {file}")
    return evidence(file, objs)


def finalize(tc, policy, step):
    """Validate the links and recheck each completed handoff before accepting the next one."""
    links = {HELPER: helper_link(tc)}
    helper = derivative(policy, CAD / "bin" / HELPER, MEASURE, step == "helper")
    if step == "helper":
        write(RECEIPT, encoded(helper))
        return
    require(regular(RECEIPT).read_bytes() == encoded(helper), "stale helper receipt")
    staged = BUILD / "bin" / HELPER
    require(pin(staged) == helper["signed"], "wrong staged measuring program")
    check_modules(LIBS, True)
    protected = set()
    plugins = {}
    for i, name in enumerate(PLUGINS):
        src = BUILD / "lib" / name
        links[name] = plugin_link(tc, i)
        symbols = plugin(src, i)
        require(not symbols & protected, "duplicate plugin definitions")
        protected.update(symbols)
        plugins[name] = derivative(policy, src, FINAL / name, step == "plugins")
        require(plugin(FINAL / name, i) == symbols, f"changed exports of {name}")
    require(helper["signed"][1].encode() in (FINAL / PLUGINS[1]).read_bytes(), "plugin lacks helper pin")
    receipt = FINAL / "plugins.receipt"
    if step == "plugins":
        write(receipt, encoded(plugins))
        return
    require(regular(receipt).read_bytes() == encoded(plugins), "stale plugin receipt")
    require({p.name for p in FINAL.iterdir()} == {*PLUGINS, receipt.name}, "surplus plugin files")
    pins = records(tc, LIBS, FINAL, staged)
    expected = encoded(pins["measure"]) + b"\n" + encoded(pins["files"]) + b"\n"
    require(regular(PINS).read_bytes() == expected, "compiled records differ from staged CAD files")
    for f in ["bin/lean", "bin/lake"] + ["lib/lean/" + n for n in RUNTIME]:
        require(not exports(tc / f) & protected, f"CAD definitions in {f}")
    if step == "pins":
        host_link(BUILD / "bin" / ENTRY, protected, pins)
        return
    normalized = {}
    for rel, name in hosts(policy["flavour"]).items():
        file = BUILD / name
        links[name] = host_link(file, protected, pins)
        normalized[rel] = BM.file_entry(file)
    doc = dict(pins, policy=policy, hosts=normalized, derivatives={HELPER: helper, **plugins})
    if step == "audit":
        write(INVENTORY, encoded(doc))
        write(EVIDENCE, encoded(links))
    else:
        require(regular(INVENTORY).read_bytes() == encoded(doc), "changed CAD inventory")
        require(regular(EVIDENCE).read_bytes() == encoded(links), "changed CAD link evidence")


def installed(tc, policy, app, reference, terminal):
    """Compare the outer-signed bundle, its four terminal links and every protected byte."""
    path = regular(app / RES / INVENTORY.name)
    phase = None
    if policy["flavour"] == "test":
        require(terminal, "missing terminal path for the test manifest")
        phase = RD.load_manifest(regular(terminal.parent / ".cad-phase-a"))["files"]
        require(phase["test-build/" + str(INVENTORY)]["sha256"] == pin(path)[1], "test inventory changed")
    else:
        require(reference, "missing sealed inventory")
    if reference:
        require(pin(path) == pin(reference), "wrong build inventory")
    doc = json.loads(path.read_bytes())
    require(doc["policy"] == policy, "installed policy")
    inputs = json.loads(regular(app / BM.INPUTS_NAME).read_bytes())
    require(inputs["cad"] == policy and inputs["flavour"] == policy["flavour"] and
            inputs["settings"]["signing"] == "ad-hoc", "CAD build inputs")
    check_modules(app / RD.LEAN_LIBS)
    current = records(tc, app / RD.LEAN_LIBS, app / FW, app / MAC / HELPER)
    require(all(current[n] == doc[n] for n in current), "installed files differ from compiled pins")
    if phase:
        origins = [BUILD / "bin" / HELPER] + [FINAL / n for n in PLUGINS]
        origins.extend(LIBS / n for n in [*MODULES, "libraries.txt"])
        for origin in origins:
            name = str(origin.relative_to(BUILD)).replace("cad-final/", "lib/")
            require(phase["test-build/" + str(origin)]["sha256"] == dict(current["files"])[name][1],
                    f"different test input {origin}")
    for name, rel in LOCATIONS.items():
        f = regular(app / rel)
        signature(f, policy["rules"][name])
        require(BM.MARKER not in f.read_bytes(), f"unexpected identity slot in {name}")
        if name != ENTRY:
            proof = doc["derivatives"][name]
            require(pin(f) == proof["signed"] and BM.file_entry(f)["sha256"] == proof["normalized"],
                    f"changed derivative {name}")
    if terminal:
        problems = BM.beside_problems(terminal.parent, app)
        require(not problems, problems)
        modules = (terminal.parent / "lean-libs").resolve(strict=True)
        contents = modules.parent.parent
        require(records(tc, modules, contents / "Frameworks", contents / "MacOS" / HELPER) == current,
                "terminal layout")
    for rel in hosts(policy["flavour"]):
        if rel == "ideil" and not terminal:
            continue
        f = regular(terminal if rel == "ideil" else app / rel)
        actual = BM.file_entry(f)
        require(actual == doc["hosts"][rel], f"wrong host {rel}")
        if phase:
            origin = "test-build/" + str(BUILD / hosts("test")[rel])
            require(phase[origin]["normal"] == actual["sha256"], f"wrong test link {rel}")
        flags = RD.signing_policy("-", rel) if policy["flavour"] == "product" else (2, {})
        require(BM.signature_info(f.read_bytes()) == flags, f"wrong host signing {rel}")
        if rel not in (MAC + "ideil-engine-rt", MAC + ENTRY):
            require(not BM.editor_problems(f.read_bytes(), BM.identity_of(app)), f"stamp {rel}")
        require(not BM.codesign_problem(f), f"invalid signature {rel}")


def main():
    """Run a single trusted build step or repeat the final installed comparison."""
    if len(sys.argv) == 3 and sys.argv[1] == "initializers":
        names = initializers(sys.argv[2])
        require(names, "unknown CAD image")
        print("\n".join(sorted(names)))
        return
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("step", choices=["profile", "helper", "plugins", "pins", "audit", "verify", "installed"])
    cli.add_argument("flavour", choices=["product", "test"])
    cli.add_argument("toolchain", type=Path)
    cli.add_argument("--app", type=Path)
    cli.add_argument("--reference", type=Path)
    cli.add_argument("--terminal", type=Path)
    args = cli.parse_args()
    policy = profile(args.flavour)
    if args.step == "installed":
        require(args.app, "missing app")
        installed(args.toolchain, policy, args.app, args.reference, args.terminal)
    elif args.step == "profile":
        BUILD.mkdir(parents=True, exist_ok=True)
        tools(args.toolchain)
        write(POLICY, encoded(policy))
    else:
        require(regular(POLICY).read_bytes() == encoded(policy), "different signing profile")
        finalize(args.toolchain, policy, args.step)
    print(f"CAD delivery {args.flavour} {args.step} passed")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, OSError, ValueError, RD.Refused, subprocess.CalledProcessError) as err:
        sys.exit(f"CAD delivery failed: {err}")
