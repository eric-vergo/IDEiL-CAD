/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The shaders of the 3D pass (c/ideil_r_metal_3d.m), in the Metal Shading Language, compiled at the pass's
 * first use: the machine builds with the Command Line Tools, which have no Metal compiler, so a .metal
 * file cannot be compiled when IDEiL is built. U is a draw's numbers (the struct of the same name in
 * c/ideil_r_metal_3d.m). tri_vs maps a vertex (position, normal: six floats) by the clip matrix and turns
 * its normal into the light's frame; tri_fs shades the color it is passed by the angle of the normal to the light,
 * the z axis (1 when it faces it, C.low when it faces away, evenly between with the cosine; 1 for a zero normal). edge_vs draws
 * segment i (points s[i] and s[i] + 1) as a quad of width pixels about it with square ends, at the depth
 * of the segment's line across its width, moved toward the viewer by 2e-4 of the depth range: an edge
 * whose points round to a depth just behind the face they lie on still draws in front of it (the slant
 * of a face is met by the face's depth bias, c/ideil_r_metal_3d.m); a segment with an end behind the
 * eye is not drawn. edge_fs gives the color it is passed. C: a string constant. */
#ifdef __APPLE__
const char *ideil_m_msl_3d =
  "#include <metal_stdlib>\n"
  "using namespace metal;\n"
  "struct U { float4x4 clip; float3x3 nrm; float2 vp; float width; float pad; };\n"
  "struct V { packed_float3 p; packed_float3 n; };\n"
  "struct C { float4 c; float low; };\n"
  "struct TO { float4 pos [[position]]; float3 n; };\n"
  "struct EO { float4 pos [[position]]; };\n"
  "vertex TO tri_vs(const device V *v [[buffer(0)]], constant U &u [[buffer(2)]], uint i [[vertex_id]]) {\n"
  "  TO o; o.pos = u.clip * float4(float3(v[i].p), 1.0); o.n = u.nrm * float3(v[i].n); return o; }\n"
  "fragment float4 tri_fs(TO in [[stage_in]], constant C &c [[buffer(0)]]) {\n"
  "  float q = dot(in.n, in.n), l = q > 0.0 ? c.low + (1.0 - c.low) * (0.5 + 0.5 * in.n.z * rsqrt(q)) : 1.0;\n"
  "  return float4(c.c.rgb * min(l, 1.0), c.c.a); }\n"
  "vertex EO edge_vs(const device packed_float3 *p [[buffer(0)]], const device uint *s [[buffer(1)]],\n"
  "    constant U &u [[buffer(2)]], uint v [[vertex_id]], uint i [[instance_id]]) {\n"
  "  uint k = s[i]; float4 a = u.clip * float4(float3(p[k]), 1.0), b = u.clip * float4(float3(p[k + 1]), 1.0);\n"
  "  EO o; o.pos = float4(0.0, 0.0, 2.0, 1.0);\n"
  "  if (a.w <= 1e-6 || b.w <= 1e-6) return o;\n"
  "  float2 h = u.vp * 0.5, d = b.xy / b.w * h - a.xy / a.w * h; float n = length(d);\n"
  "  d = n > 1e-6 ? d / n : float2(1.0, 0.0);\n"
  "  bool e = v == 1 || v == 2 || v == 4; float side = (v == 2 || v == 4 || v == 5) ? 1.0 : -1.0;\n"
  "  float4 c = e ? b : a; float2 off = (float2(-d.y, d.x) * side + d * (e ? 1.0 : -1.0)) * (u.width * 0.5);\n"
  "  c.xy += off / h * c.w; c.z -= 2e-4 * c.w; o.pos = c; return o; }\n"
  "fragment float4 edge_fs(EO in [[stage_in]], constant float4 &c [[buffer(0)]]) { return c; }\n";
#endif
