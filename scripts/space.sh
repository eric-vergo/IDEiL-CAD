#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The package space/ (docs/design/space-package.md: the theorems of two pages of the manual and the
# sets of Mathlib in `#cad`): its package folder and its check, by the commands of
# scripts/sketch-proofs.sh, which has their description. Nothing is fetched and Mathlib is not built.
#
#   bash scripts/space.sh fill [--replace] [--wait SECS]
#   bash scripts/space.sh check
#   bash scripts/space.sh gate
#   bash scripts/space.sh marks
#   bash scripts/space.sh record
#   bash scripts/space.sh selftest
#
# gate: check, then every library built, space/SetCases.lean among them, which fails to build when
#   `#cad` says another thing of a set, and all of leancad's proofs, since any file of them can
#   settle a goal of the page; then space/axioms.lean, which compares the statements and the
#   definitions behind them with the records space/definitions.txt and space/gallery.txt.
# marks: the theorems of the two pages exported with all that they use, down to Lean's axioms, and
#   the export checked by con-leche and con-ron of the pinned toolchain; the verdicts are written to
#   space/marks.tsv beside a digest of each whole proof. The gate wants a mark for the proof as it is.
# record: these records written anew, with the chapters manual/Manual/SpaceTheorems.lean and
#   manual/Manual/GalleryTheorems.lean of the pages.
# selftest: copies of the built libraries, each with one change that makes a statement say less, a part
#   another one or a goal of the page a theorem, for which space/axioms.lean must fail with the name.
#   After a gate.
set -u
case "${1:-}" in
  fill|check|gate|record) ;;
  marks|selftest) own=$1 ;;
  *) sed -n '8,13s/^# \{0,1\}//p' "$0" >&2; exit 2 ;;
esac

# lake in space/, which fetches nothing.
lake_in() {
  LAKE_NO_CACHE=true GIT_ALLOW_PROTOCOL=file "$bin/lake" "$@"
}

# changed NAME SOURCE MODULE FROM TO WANT: MODULE compiled from SOURCE with the text FROM made TO,
# in the place of the built one; axioms.lean must fail with a line that holds WANT. The copy has the
# folders of a package, since axioms.lean finds the source of a part from the place of its library.
changed() {
  local copy="$t/$1" dir="$t/$1/.lake/build/lib/lean" root="${3%%/*}" from built text new
  mkdir -p "$dir/$(dirname "$3")" "$copy/$(dirname "$3")"
  case "$root" in Proofs) from="$lib" ;; *) from="$PWD" ;; esac
  built="$from/.lake/build/lib/lean"
  if [ -d "$built/$root" ]; then
    ln -s "$built/$root"/* "$dir/$root/"; ln -s "$from/$root"/* "$copy/$root/"
  fi
  [ -e "$built/$root.olean" ] && ln -s "$built/$root.olean" "$dir/$root.olean"
  rm -f "$dir/$3.olean" "$copy/$3.lean"
  text="$(<"$2")"; new="${text/"$4"/$5}"
  printf '%s\n' "$new" >"$copy/$3.lean"
  if [ "$new" = "$text" ]; then
    echo "space: selftest $1: the text to change is not there"; bad=1; return
  fi
  if ! LEAN_PATH="$dir:$path" "$bin/lean" --root="$copy" -o "$dir/$3.olean" "$copy/$3.lean" >"$t/said" 2>&1; then
    echo "space: selftest $1: the changed file does not compile"; head -5 "$t/said"; bad=1; return
  fi
  if LEAN_PATH="$dir:$path" "$bin/lean" --run axioms.lean >"$t/said" 2>&1; then
    echo "space: selftest $1: the check passes"; bad=1
  elif grep -qF -- "$6" "$t/said"; then echo "space: selftest $1: found"
  else echo "space: selftest $1: the check fails without \"$6\""; head -20 "$t/said"; bad=1; fi
}

if [ -n "${own:-}" ]; then
  cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
  # shellcheck source=scripts/env.sh
  . scripts/env.sh
  cd space || exit 1
  bin="$IDEIL_SUITE_TOOLCHAIN_DIR/bin"
  t="$(mktemp -d "${TMPDIR:-/tmp}/ideil-space.XXXXXX")" || exit 1
  # shellcheck disable=SC2064
  trap "rm -rf '$t'" EXIT
  if [ "$own" = selftest ]; then
    path="$(lake_in env printenv LEAN_PATH)" || exit 1
    lib="$PWD/.lake/packages/leancad_proofs/proofs"
    bad=0
    changed hypothesis Holds.lean Holds \
      'theorem measurable (s : Solid) :' 'theorem measurable (s : Solid) (_ : s.Fit) :' \
      '+   ∀ (s : LeanKernel.Solid), s.Fit → MeasurableSet s.points'
    changed conclusion Holds.lean Holds \
      'MeasurableSet s.points :=' 'NullMeasurableSet s.points := MeasurableSet.nullMeasurableSet <|' \
      'NullMeasurableSet s.points'
    changed definition "$lib/Proofs/Space.lean" Proofs/Space \
      'Set Space := closure (interior s.points)' 'Set Space := closure (interior (id s.points))' \
      '+ LeanKernel.Solid.regular '
    changed settled SpacePage/Sections.lean SpacePage/Sections \
      '      ⟨``Spec.extrudePathSimple,' '      ⟨``Spec.densePoints, "Dense."⟩,
      ⟨``Spec.extrudePathSimple,' \
      'LeanKernel.Spec.densePoints stands as an open goal, and '
    changed part Gallery/Balls.lean Gallery/Balls \
      'block (vec 0 0 0) (vec 4 2 1)' 'block (vec 0 0 0) (vec 4 2 2)' \
      '+ Gallery.Balls.crate '
    changed weaker Gallery/ORing.lean Gallery/ORing \
      'Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)' 'True :=
  (torus_of_isTorus (by decide +kernel)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, trivial⟩' \
      '      Nonempty (↑s.regular ≃ₜ'
    [ "$bad" = 0 ] && echo "space: selftest PASS"
    exit "$bad"
  fi
  lake_in build SpaceView SpacePage Holds GalleryPage && lake_in build leancad_proofs/Proofs &&
    lake_in env "$bin/lean" --run axioms.lean digests >"$t/digests" ||
    exit 1
  printf '# theorem\tdigest of the proof\tchecker\tverdict\n' >"$t/marks"
  # shellcheck disable=SC2046
  lake_in env "$bin/leanexport" Holds GalleryPage.Sections -- $(cut -f1 "$t/digests") >"$t/export" ||
    { echo "space: the theorems were not exported"; exit 1; }
  for checker in con-leche con-ron; do
    if ! "$bin/$checker" --verified --jobs=4 "$t/export" >"$t/said" 2>&1; then
      echo "space: $checker does not accept the export; space/marks.tsv is as it was"
      tail -3 "$t/said"; exit 1
    fi
    echo "space: $checker accepts the export ($(wc -l <"$t/export" | tr -d ' ') lines): $(tail -1 "$t/said")"
    while IFS=$'\t' read -r theorem digest; do
      printf '%s\t%s\t%s\taccepts\n' "$theorem" "$digest" "$checker" >>"$t/marks"
    done <"$t/digests"
  done
  mv "$t/marks" marks.tsv
  exit 0
fi
SHARED_PACKAGE=space exec bash "$(dirname "${BASH_SOURCE[0]}")/sketch-proofs.sh" "$@"
