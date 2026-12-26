# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Reads the files of the flow `cad-print` with the standard library: each surface closed and outwards, its volume right,
and one named solid in each STEP file."""
import struct, sys, zipfile
import xml.etree.ElementTree as ET

folder = sys.argv[1]


def volume(points, tris):
    """The volume, after a look that each side of a triangle has one other on it, the other way round."""
    sides = [(t[i], t[(i + 1) % 3]) for t in tris for i in range(3)]
    if len(set(sides)) != len(sides) or any((b, a) not in set(sides) for a, b in sides):
        sys.exit("cad-print: FAIL (a surface is not closed)")
    v = 0
    for a, b, c in tris:
        (ax, ay, az), (bx, by, bz), (cx, cy, cz) = points[a], points[b], points[c]
        v += ax * (by * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by * cx)
    return v / 6


def near(what, got, want):
    """Ends the check unless the volumes `got` are those of `want`, to a thousandth."""
    if len(got) != len(want) or any(abs(a - b) > 1e-3 for a, b in zip(got, want)):
        sys.exit(f"cad-print: FAIL ({what}: volumes {got}, not {want})")


data = open(f"{folder}/one-cube.told.outside.stl", "rb").read()
n = struct.unpack("<I", data[80:84])[0]
if len(data) != 84 + 50 * n:
    sys.exit("cad-print: FAIL (the STL file has another length than its count says)")
index, tris = {}, []
for i in range(n):
    v = struct.unpack("<9f", data[96 + 50 * i:132 + 50 * i])
    tris.append(tuple(index.setdefault(v[k:k + 3], len(index)) for k in (0, 3, 6)))
near("one body as STL", [volume(list(index), tris)], [32])

with zipfile.ZipFile(f"{folder}/both.3mf") as z:
    if z.testzip():
        sys.exit("cad-print: FAIL (a part of the 3MF file is damaged)")
    model = ET.fromstring(z.read("3D/3dmodel.model"))
ns = {"m": "http://schemas.microsoft.com/3dmanufacturing/core/2015/02"}
volumes = []
for mesh in model.findall(".//m:mesh", ns):
    points = [tuple(float(v.get(k)) for k in "xyz") for v in mesh.findall(".//m:vertex", ns)]
    volumes.append(volume(points, [tuple(int(t.get(k)) for k in ("v1", "v2", "v3"))
                                   for t in mesh.findall(".//m:triangle", ns)]))
near("both bodies as 3MF", volumes, [32, 32])

for body in ("cube.told.inside", "cube.told.outside"):
    step = open(f"{folder}/steps-{body}.step", encoding="ascii").read()
    if step.count("MANIFOLD_SOLID_BREP('") != 1 or f"MANIFOLD_SOLID_BREP('{body}'" not in step:
        sys.exit(f"cad-print: FAIL (the STEP file of {body} does not hold this one body)")
    if "checked against its solid" not in step:
        sys.exit(f"cad-print: FAIL (the STEP file of {body} does not say that it was checked)")
