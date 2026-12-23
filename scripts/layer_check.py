#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Layer gate: the import graph of IDEiL's production Lean modules against the layer table.

Reads the header (`import` lines) of every production module (IDEiL's own, and those of the Lake
packages of this repository that the table names), assigns each module to a layer by the
declarative table `scripts/layers.txt`, and reports

  * every upward edge: an import of a module whose layer is not the importer's own layer and not one
    the importer's layer may import (the table's lists, closed transitively), unless the table names
    that edge as an exception with a reason;
  * every cycle between layers in the graph of actual edges (exceptions included);
  * every production module that no row of the table assigns, and every table row that matches none;
  * every module of the UI core (the modules of the table's `pure-layer` layers and everything they
    import, transitively) that imports a forbidden module (`forbid` rows: the `Lean` library and the
    IDEiL layers that wrap it or do IO);
  * every difference between this header parser and Lean's own (`lean --deps-json`), when `lean` is
    on PATH (`--no-lean` skips it);
  * every import, in a Lake package of its own that the table's `isolated` rows name, of a module
    outside the prefixes the row allows (such a package builds alone, so an import of IDEiL from it
    would build in IDEiL's workspace and fail alone).

Python, not Lean: it is a gate that must run before (and without) a build, over plain source text;
it writes nothing, so several worktrees can run it at once.

    layer_check.py [--root DIR] [--table FILE] [--no-lean]   check; exit 0 pass, 1 violation, 2 usage
    layer_check.py --report [...]                             the violations as a Markdown list
    layer_check.py --graph [...]                              one `module (layer) -> import` per edge
    layer_check.py --selftest [...]                           plant each kind of violation; exit 0 iff all are caught
"""
import fnmatch
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import home_isolate  # noqa: E402  (the suites' toolchain: home_isolate.toolchain_dir)

sys.path.pop(0)

HEADER_MODIFIERS = {"public", "meta", "private"}


def strip_comments(text):
    """`text` with `--` line comments and nested `/- … -/` block comments (doc comments too)
    replaced by spaces; string literals cannot occur in a Lean header, so they are not handled."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
            out.append(" ")
        elif depth > 0:
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def tokens(text):
    """The whitespace-separated words of `text`, with `«…»` names kept whole."""
    words, cur, quoted = [], [], False
    for ch in text:
        if ch == "«":
            quoted = True
        elif ch == "»":
            quoted = False
        if ch.isspace() and not quoted:
            if cur:
                words.append("".join(cur))
                cur = []
        else:
            cur.append(ch)
    if cur:
        words.append("".join(cur))
    return words


def parse_header(text):
    """The modules `text` imports: its header is `module`? `prelude`? then `[public] [meta] import
    [all] Name` entries; the header ends at the first other word."""
    toks = tokens(strip_comments(text))
    imports, i = [], 0
    while i < len(toks) and toks[i] in ("module", "prelude"):
        i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in HEADER_MODIFIERS:
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if j < len(toks) and toks[j] == "all":
            j += 1
        if j >= len(toks):
            break
        imports.append(toks[j].replace("«", "").replace("»", ""))
        i = j + 1
    return imports


class Table:
    """The parsed layer table: layers in order with the layers each may import, module patterns,
    edge exceptions, UI-core roots and the forbidden patterns, and the production sources."""

    def __init__(self):
        """An empty table."""
        self.layers = []          # names, bottom first
        self.may = {}             # layer -> set of layers it lists
        self.patterns = []        # (pattern, layer, line number)
        self.allow = {}           # (from module, to module) -> reason
        self.packages = []        # (folder, paths inside it) of the `package` rows
        self.pure_layers = []     # layer names
        self.forbid = []          # module-name patterns
        self.sources = []         # file or directory paths, relative to the root
        self.isolated = []        # (directory, allowed module prefixes, line number)
        self.isolated_libs = {}   # (directory, first name component) -> the prefixes it may import too
        self.errors = []


def parse_table(text):
    """Parse the table text (format documented at the top of `scripts/layers.txt`)."""
    t = Table()
    for no, raw in enumerate(text.splitlines(), 1):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        kw, _, rest = line.partition(" ")
        rest = rest.strip()
        if kw == "layer":
            name, _, below = rest.partition(":")
            name = name.strip()
            t.layers.append(name)
            t.may[name] = set(below.split())
        elif kw == "module":
            parts = rest.split()
            if len(parts) != 2:
                t.errors.append(f"line {no}: `module <pattern> <layer>` expected")
                continue
            t.patterns.append((parts[0], parts[1], no))
        elif kw == "allow":
            edge, sep, reason = rest.partition(":")
            ends = edge.split("->")
            if not sep or not reason.strip() or len(ends) != 2:
                t.errors.append(f"line {no}: `allow <module> -> <module> : <reason>` expected")
                continue
            t.allow[(ends[0].strip(), ends[1].strip())] = reason.strip()
        elif kw == "package":
            parts = rest.split()
            if len(parts) < 2:
                t.errors.append(f"line {no}: `package <folder> <path>...` expected")
                continue
            t.packages.append((parts[0], parts[1:]))
        elif kw == "pure-layer":
            t.pure_layers += rest.split()
        elif kw == "forbid":
            t.forbid += rest.split()
        elif kw == "source":
            t.sources += rest.split()
        elif kw == "isolated":
            folder, sep, allowed = rest.partition(":")
            if not sep or not folder.strip() or not allowed.split():
                t.errors.append(f"line {no}: `isolated <dir> : <prefix>...` expected")
                continue
            t.isolated.append((folder.strip(), allowed.split(), no))
        elif kw == "isolated-library":
            where, sep, allowed = rest.partition(":")
            if not sep or len(where.split()) != 2 or not allowed.split():
                t.errors.append(f"line {no}: `isolated-library <dir> <Library> : <prefix>...` expected")
                continue
            t.isolated_libs[tuple(where.split())] = tuple(allowed.split())
        else:
            t.errors.append(f"line {no}: unknown row `{kw}`")
    for folder, lib in t.isolated_libs:
        if folder not in [f for f, _, _ in t.isolated]:
            t.errors.append(f"`isolated-library {folder} {lib}` names a folder without an `isolated` row")
    for name, below in t.may.items():
        for b in below:
            if b not in t.may:
                t.errors.append(f"layer {name} lists unknown layer {b}")
    for name in t.pure_layers:
        if name not in t.may:
            t.errors.append(f"pure-layer {name}: unknown layer")
    for _, layer, no in t.patterns:
        if layer not in t.may:
            t.errors.append(f"line {no}: unknown layer {layer}")
    return t


def reach(t):
    """Layer -> the set of layers it may import: its own list, closed transitively."""
    out = {}
    for name in t.layers:
        seen, todo = set(), list(t.may[name])
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo += list(t.may.get(x, ()))
        out[name] = seen
    return out


def module_files(root, sources, packages=()):
    """`(module name, path)` of every `.lean` file the `source` rows name (a file, or a directory
    walked recursively), and of every file a `package` row names inside its folder, sorted by name.
    A path is relative to the root; a module's name is its path relative to the root, or to the
    folder of its package (`cadview/CadView/Scene.lean` is `CadView.Scene`)."""
    out = {}
    for folder, paths in [("", sources)] + [(f, ps) for f, ps in packages]:
        base = os.path.join(root, folder)
        for s in paths:
            p = os.path.join(base, s)
            if os.path.isfile(p):
                out[s[:-5].replace("/", ".")] = os.path.relpath(p, root)
            elif os.path.isdir(p):
                for d, _, fs in os.walk(p):
                    for f in fs:
                        if f.endswith(".lean"):
                            name = os.path.relpath(os.path.join(d, f), base)
                            out[name[:-5].replace(os.sep, ".")] = os.path.relpath(os.path.join(d, f), root)
    return sorted(out.items())


def read_graph(root, files):
    """Module -> its imports, from each file's header."""
    g = {}
    for mod, rel in files:
        with open(os.path.join(root, rel), encoding="utf-8") as fh:
            g[mod] = parse_header(fh.read())
    return g


def lean_graph(root, files):
    """Module -> its imports as `lean --deps-json` parses them (without `Init`), or None when
    the checkout's toolchain is not installed; raises on a parse error. The `lean` is that
    toolchain's by full path (home_isolate.toolchain_dir), never elan's choice."""
    tc = home_isolate.toolchain_dir()
    if tc is None:
        return None
    lean = os.path.join(tc, "bin", "lean")
    paths = [rel for _, rel in files]
    res = subprocess.run([lean, "--deps-json", *paths], cwd=root, capture_output=True, text=True, check=False)
    data = json.loads(res.stdout)
    g = {}
    for (mod, rel), entry in zip(files, data["imports"]):
        if entry.get("errors"):
            raise RuntimeError(f"lean --deps-json {rel}: {entry['errors']}")
        g[mod] = [i["module"] for i in entry["result"]["imports"] if i["module"] != "Init"]
    return g


def match_score(pattern, mod):
    """How specifically `pattern` matches `mod`: None for no match; an exact name beats every glob,
    and a longer glob beats a shorter one."""
    if pattern == mod:
        return (1, len(pattern))
    if any(c in pattern for c in "*?[") and fnmatch.fnmatchcase(mod, pattern):
        return (0, len(pattern))
    return None


def assign(t, mods):
    """Module -> layer (the most specific matching row), the unassigned modules, and the rows that
    match no module."""
    layer_of, unassigned, used = {}, [], set()
    for m in mods:
        best = None
        for idx, (pat, layer, _) in enumerate(t.patterns):
            sc = match_score(pat, m)
            if sc is not None and (best is None or sc > best[0]):
                best = (sc, layer, idx)
        if best is None:
            unassigned.append(m)
        else:
            layer_of[m] = best[1]
            used.add(best[2])
    unused = [(pat, no) for idx, (pat, _, no) in enumerate(t.patterns) if idx not in used]
    return layer_of, unassigned, unused


def layer_cycles(edges):
    """The strongly connected components of more than one layer in the layer graph `edges`
    (layer -> set of layers), each sorted (Tarjan's algorithm)."""
    index, low, stack, on, comps = {}, {}, [], set(), []
    counter = [0]

    def visit(v):
        """Tarjan's visit of layer `v`."""
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on.add(v)
        for w in sorted(edges.get(v, ())):
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            if len(comp) > 1:
                comps.append(sorted(comp))

    for v in sorted(edges):
        if v not in index:
            visit(v)
    return comps


def forbidden(t, name):
    """Whether module `name` matches a `forbid` pattern."""
    return any(fnmatch.fnmatchcase(name, p) for p in t.forbid)


def check(t, g):
    """All problems of graph `g` (module -> imports) under table `t`, as `(kind, text)` pairs, and
    a summary line. Kinds: table, unassigned, unused-row, upward, stale-allow, cycle, pure."""
    probs = [("table", e) for e in t.errors]
    if t.errors:
        return probs, "layer table has errors"
    mods = sorted(g)
    layer_of, unassigned, unused = assign(t, mods)
    probs += [("unassigned", f"{m}: no row of the table assigns it a layer") for m in unassigned]
    probs += [("unused-row", f"line {no}: `module {pat}` matches no production module") for pat, no in unused]
    lower = reach(t)
    layer_edges, used_allow, internal = {}, set(), 0
    for m in mods:
        lm = layer_of.get(m)
        for i in g[m]:
            if i not in layer_of:
                continue
            internal += 1
            li = layer_of[i]
            if lm is None or li == lm:
                continue
            layer_edges.setdefault(lm, set()).add(li)
            if li in lower[lm]:
                continue
            if (m, i) in t.allow:
                used_allow.add((m, i))
                continue
            probs.append(("upward", f"{m} ({lm}) imports {i} ({li})"))
    probs += [("stale-allow", f"allow {a} -> {b}: no such upward import")
              for (a, b) in sorted(set(t.allow) - used_allow)]
    for comp in layer_cycles(layer_edges):
        probs.append(("cycle", "layers import each other: " + " <-> ".join(comp)))
    # the UI core: the modules of the pure layers and everything they import, transitively; the
    # walk stops at a forbidden module (its own imports are not the UI core's business)
    core, todo = set(), [m for m in mods if layer_of.get(m) in t.pure_layers]
    while todo:
        m = todo.pop()
        if m in core:
            continue
        core.add(m)
        todo += [i for i in g.get(m, ()) if i in g and not forbidden(t, i)]
    for m in sorted(core):
        for i in g[m]:
            if forbidden(t, i):
                probs.append(("pure", f"{m} (UI core) imports {i}"))
    summary = (f"{len(mods)} modules in {len(t.layers)} layers, {internal} imports between them, "
               f"{len(t.allow)} exceptions, UI core of {len(core)} modules")
    return probs, summary


def isolated_graph(root, t):
    """(directory, allowed prefixes, line number) -> its modules' imports, for each `isolated` row:
    every `.lean` file under the directory, by its path from that directory, with its header's
    imports."""
    out = {}
    for folder, allowed, no in t.isolated:
        base, g = os.path.join(root, folder), {}
        for d, dn, fs in os.walk(base):
            dn[:] = sorted(x for x in dn if not x.startswith("."))  # no build or package folders
            for f in sorted(fs):
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(d, f), base)
                    with open(os.path.join(d, f), encoding="utf-8") as fh:
                        g[rel[:-5].replace(os.sep, ".")] = parse_header(fh.read())
        out[(folder, tuple(allowed), no)] = g
    return out


def check_isolated(graphs, libs):
    """The problems of the isolated packages: a row whose directory holds no Lean file, and every
    import whose first name component is not among the row's allowed prefixes (`Init` is always
    allowed), as `(kind, text)` pairs. A library of `libs` may import itself and the prefixes of its own
    row too, and no other library of the package may import it."""
    probs = []
    for (folder, allowed, no), g in graphs.items():
        if not g:
            probs.append(("table", f"line {no}: `isolated {folder}` names no folder of Lean files"))
        for m in sorted(g):
            for i in g[m]:
                lib = m.split(".")[0]
                may = allowed + ((lib,) + libs[folder, lib] if (folder, lib) in libs else ())
                if i.split(".")[0] not in may + ("Init",):
                    probs.append(("isolated", f"{folder}: {m} imports {i}, outside {' '.join(may)}"))
    return probs


def load(root, table_path):
    """The table and the header graph of the production modules under `root`."""
    with open(table_path, encoding="utf-8") as fh:
        t = parse_table(fh.read())
    files = module_files(root, t.sources, t.packages)
    return t, files, read_graph(root, files)


def cross_check(root, files, g):
    """Differences between the header parser and `lean --deps-json` (an empty list when `lean` is
    not on PATH, with a note on stderr)."""
    try:
        lg = lean_graph(root, files)
    except (RuntimeError, ValueError, KeyError) as e:
        return [("lean", f"lean --deps-json failed: {e}")]
    if lg is None:
        print("layer-check: note: no `lean` on PATH, header parser not cross-checked", file=sys.stderr)
        return []
    out = []
    for m in sorted(g):
        if sorted(g[m]) != sorted(lg.get(m, [])):
            out.append(("lean", f"{m}: header parser read {sorted(g[m])}, lean read {sorted(lg.get(m, []))}"))
    return out


def selftest(t, g, root_dir):
    """Plant one violation of each kind into copies of the real table and graph (nothing is
    written) and require that each is caught and that the unplanted state is unchanged. Also checks
    the header parser on a tricky header. Returns the number of failures."""
    fails = 0
    base, _ = check(t, g)

    def expect(label, t2, g2, kind, needle):
        """One planted case: a new problem of `kind` mentioning `needle` must appear."""
        nonlocal fails
        probs, _ = check(t2, g2)
        new = [p for p in probs if p not in base]
        ok = any(k == kind and needle in s for k, s in new)
        print(("ok   " if ok else "FAIL ") + label)
        if not ok:
            fails += 1
            for p in new:
                print("     got:", p)

    def copy_graph():
        """A deep copy of the real graph."""
        return {m: list(v) for m, v in g.items()}

    def copy_table(**changes):
        """A shallow copy of the real table with some fields replaced."""
        t2 = Table()
        t2.__dict__.update({k: (v.copy() if hasattr(v, "copy") else v) for k, v in t.__dict__.items()})
        t2.__dict__.update(changes)
        return t2

    layer_of, _, _ = assign(t, sorted(g))
    low = [m for m in sorted(g) if layer_of.get(m) == t.layers[0]][0]
    high = [m for m in sorted(g) if layer_of.get(m) == t.layers[-1]][0]
    g2 = copy_graph()
    g2[low].append(high)
    expect(f"upward import {low} -> {high} is caught", t, g2, "upward", f"{low} ({t.layers[0]}) imports {high}")
    # a cycle: an exception that lets the bottom layer import the top one
    t2 = copy_table(allow={**t.allow, (low, high): "planted"})
    expect("a cycle between layers is caught", t2, g2, "cycle", t.layers[0])
    g3 = copy_graph()
    g3["Ideil.Planted.Module"] = []
    expect("a module missing from the table is caught", t, g3, "unassigned", "Ideil.Planted.Module")
    t3 = copy_table(patterns=t.patterns + [("Ideil.Planted.*", t.layers[0], 0)])
    expect("a table row matching no module is caught", t3, g, "unused-row", "Ideil.Planted.*")
    t4 = copy_table(allow={**t.allow, (low, "Ideil.Nowhere"): "planted"})
    expect("an exception for an import that does not exist is caught", t4, g, "stale-allow", "Ideil.Nowhere")
    pure = sorted(m for m in g if layer_of.get(m) in t.pure_layers)
    for planted in ("Lean.Elab.Command", "Lean.Meta.Basic", "Lean.Compiler.IR.Basic", "Lean"):
        root = "Ideil.UI.Update" if "Ideil.UI.Update" in pure else pure[0]
        g5 = copy_graph()
        g5[root].append(planted)
        expect(f"{planted} imported by the UI core ({root}) is caught", t, g5, "pure", f"{root} (UI core) imports {planted}")
    # a forbidden import below the pure layers, reached only through the UI core's imports
    deep = sorted(m for m in g if layer_of.get(m) == t.layers[0] and any(m in g[p] for p in pure))[0]
    files = module_files(root_dir, t.sources, t.packages)
    for folder, _ in t.packages:
        mods = [(m, rel) for m, rel in files if rel.startswith(folder + "/")]
        named = bool(mods) and all(rel == os.path.join(folder, *m.split(".")) + ".lean" for m, rel in mods)
        print(("ok   " if named else "FAIL ") + f"the modules of package {folder}/ are named from its folder")
        fails += 0 if named else 1
        if not mods:
            continue
        pm = mods[0][0]
        g7 = copy_graph()
        g7[pm].append(high)
        expect(f"{high} imported by the package module {pm} is caught", t, g7, "upward",
               f"{pm} ({layer_of.get(pm)}) imports {high}")
        if layer_of.get(pm) in t.pure_layers:
            g8 = copy_graph()
            g8[pm].append("LeanKernel.Solid")
            expect(f"LeanKernel.Solid imported by the package module {pm} is caught", t, g8, "pure",
                   f"{pm} (UI core) imports LeanKernel.Solid")
    g6 = copy_graph()
    g6[deep].append("Lean.Elab.Frontend")
    expect(f"Lean.Elab.Frontend imported inside the UI core ({deep}) is caught", t, g6, "pure", deep)
    graphs = isolated_graph(root_dir, t)
    for key, gi in graphs.items():
        if not gi:
            continue
        m = sorted(gi)[0]
        planted = {k: ({**v, m: v[m] + ["Ideil.Core.Color"]} if k == key else v) for k, v in graphs.items()}
        new = [p for p in check_isolated(planted, t.isolated_libs) if p not in check_isolated(graphs, t.isolated_libs)]
        ok = any(k == "isolated" and "imports Ideil.Core.Color" in s for k, s in new)
        print(("ok   " if ok else "FAIL ") + f"an import of IDEiL in the isolated package {key[0]} ({m}) is caught")
        fails += 0 if ok else 1
    lib = {("p", "V"): ("Lean",)}
    got = check_isolated({("p", ("P",), 1): {"P.A": ["Lean.Data"], "P.B": ["V"], "V": ["P.A", "V.C", "Lean.Data"],
                                             "V.C": ["Std.Data"]}}, lib)
    ok = [x[1].split(", outside")[0] for x in got] == [
        "p: P.A imports Lean.Data", "p: P.B imports V", "p: V.C imports Std.Data"]
    print(("ok   " if ok else "FAIL ") + "a library of an isolated package has imports that its siblings have not")
    fails += 0 if ok else 1
    hdr = ("/- copyright -/\nmodule\n-- import Not.This\npublic import A.B -- trailing\n"
           "meta import all «C».D\n/-! doc\nimport Not.That\n-/\nimport E\nnamespace X\nimport Not.Either\n")
    got = parse_header(hdr)
    ok = got == ["A.B", "C.D", "E"]
    print(("ok   " if ok else "FAIL ") + f"header parser: {got}")
    fails += 0 if ok else 1
    return fails


def main(argv):
    """Command line entry point (see the module docstring)."""
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    table, mode, use_lean = None, "check", True
    args = list(argv)
    while args:
        a = args.pop(0)
        if a == "--root" and args:
            root = os.path.abspath(args.pop(0))
        elif a == "--table" and args:
            table = args.pop(0)
        elif a == "--no-lean":
            use_lean = False
        elif a in ("--report", "--graph", "--selftest"):
            mode = a[2:]
        elif a in ("-h", "--help"):
            print(__doc__)
            return 0
        else:
            print(f"layer_check.py: unknown argument {a}", file=sys.stderr)
            return 2
    table = table or os.path.join(root, "scripts", "layers.txt")
    t, files, g = load(root, table)
    if mode == "graph":
        layer_of, _, _ = assign(t, sorted(g))
        for m in sorted(g):
            for i in g[m]:
                print(f"{m} ({layer_of.get(m, '?')}) -> {i} ({layer_of.get(i, '-')})")
        return 0
    if mode == "selftest":
        n = selftest(t, g, root)
        print("layer-check selftest: " + ("PASS" if n == 0 else f"FAIL ({n})"))
        return 0 if n == 0 else 1
    probs, summary = check(t, g)
    graphs = isolated_graph(root, t)
    probs += check_isolated(graphs, t.isolated_libs)
    summary += f", {len(graphs)} isolated package(s) of {sum(len(v) for v in graphs.values())} modules"
    if use_lean:
        probs += cross_check(root, files, g)
    if mode == "report":
        for kind, text in probs:
            print(f"- {kind}: {text}")
        print(f"\n{len(probs)} problem(s); {summary}.")
        return 0
    for kind, text in probs:
        print(f"FAIL {kind}: {text}")
    print(f"layer-check: {'PASS' if not probs else 'FAIL'} ({summary})")
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
