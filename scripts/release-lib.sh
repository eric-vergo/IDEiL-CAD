# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Functions shared by the sealed build, the proofs gate and the release (sourced, never run):
# private folders, the checks of a sealed root, the bounded removal of a sealed directory, the
# sealed build's result file, the proofs stage that the gate and the release both run, the
# sandbox of the release's untrusted steps and the check that none of their processes is left
# (docs/design/proofs-package.md, "The sealed build" and "The release in three phases").
# Every program is named by its absolute path, so a caller's PATH changes nothing here.
# Shell, not Lean: the scripts that source it run before any IDEiL program exists.

# rl_user_tmp: the account's own temporary folder (`getconf DARWIN_USER_TEMP_DIR`, mode 0700),
# its physical path printed.
rl_user_tmp() {
  local d; d="$(/usr/bin/getconf DARWIN_USER_TEMP_DIR)" && [ -n "$d" ] && (cd "$d" && /bin/pwd -P)
}

# rl_plain_path P: status 0 when P is an absolute path on one line (no newline, no carriage
# return), the only paths the scripts make, remove or write into a result file.
rl_plain_path() {
  case "$1" in /*) ;; *) return 1 ;; esac
  case "$1" in *$'\n'*|*$'\r'*) return 1 ;; esac
}

# rl_root_ok ROOT: makes ROOT (mode 0700) when it is missing, then requires that it is a folder,
# not a symbolic link, owned by this account and not writable by its group or by others; prints
# its physical path, or a reason and status 1.
rl_root_ok() {
  local r="$1" mode
  rl_plain_path "$r" || { echo "the sealed root '$r' is not an absolute path on one line"; return 1; }
  [ ! -L "$r" ] || { echo "the sealed root $r is a symbolic link"; return 1; }
  [ -e "$r" ] || (umask 077 && /bin/mkdir -p "$r") || { echo "cannot make the sealed root $r"; return 1; }
  [ -d "$r" ] || { echo "the sealed root $r is not a folder"; return 1; }
  [ "$(/usr/bin/stat -f %u "$r")" = "$(/usr/bin/id -u)" ] \
    || { echo "the sealed root $r is not owned by this account"; return 1; }
  mode="$(/usr/bin/stat -f %Lp "$r")"
  [ $(( 8#$mode & 8#022 )) = 0 ] || { echo "the sealed root $r is writable by others (mode $mode)"; return 1; }
  (cd "$r" && /bin/pwd -P)
}

# rl_private_dir PARENT PREFIX: a new folder PARENT/PREFIX.XXXXXX of mode 0700, its physical path
# printed.
rl_private_dir() {
  local d; d="$(umask 077 && /usr/bin/mktemp -d "$1/$2.XXXXXX")" && (cd "$d" && /bin/pwd -P)
}

# rl_marker DIR: writes DIR/.sealed-build, the marker the bounded removal requires: the folder's
# name, the process that made it and that process's start time.
rl_marker() {
  printf 'ideil-sealed-build %s %s %s\n' "${1##*/}" "$$" "$(rl_started $$)" >"$1/.sealed-build"
}

# rl_started PID: the start time of process PID as `ps -o lstart=` gives it, its blanks trimmed and
# squeezed (empty when no such process runs).
rl_started() { /bin/ps -o lstart= -p "$1" 2>/dev/null | /usr/bin/awk '{ $1 = $1; print }'; }

# rl_bounded_remove ROOT DIR: removes DIR, and only when (a) DIR lies directly under ROOT (the
# physical path of a root the caller made or was given), (b) its name is seal.XXXXXX,
# plants.XXXXXX or recheck.XXXXXX, (c) it holds the marker rl_marker wrote for that name, and (d)
# neither DIR nor the marker is a symbolic link; the removal follows no symbolic link (find -P
# makes the folders writable, rm -rf unlinks links without following them). Otherwise it removes
# nothing and says why (status 1).
rl_bounded_remove() {
  local root="$1" d="$2" base m
  rl_plain_path "$root" && rl_plain_path "$d" || { echo "refused to remove '$d': not an absolute path on one line"; return 1; }
  [ "$(cd "$root" 2>/dev/null && /bin/pwd -P)" = "$root" ] || { echo "refused to remove $d: the root $root is not a physical path"; return 1; }
  [ "${d%/*}" = "$root" ] || { echo "refused to remove $d: not directly under the sealed root $root"; return 1; }
  base="${d##*/}"
  [[ "$base" =~ ^(seal|plants|recheck)\.[A-Za-z0-9]{6}$ ]] || { echo "refused to remove $d: not a sealed build's folder name"; return 1; }
  [ -d "$d" ] && [ ! -L "$d" ] || { echo "refused to remove $d: not a folder, or a symbolic link"; return 1; }
  m="$d/.sealed-build"
  [ -f "$m" ] && [ ! -L "$m" ] && [ "$(/usr/bin/head -1 "$m" | /usr/bin/cut -d' ' -f1-2)" = "ideil-sealed-build $base" ] \
    || { echo "refused to remove $d: no marker of the sealed build"; return 1; }
  /usr/bin/find -P "$d" -type d ! -perm -u+w -exec /bin/chmod u+w {} + 2>/dev/null
  /bin/rm -rf "$d"
}

# rl_stale_sweep ROOT: removes, by rl_bounded_remove, each folder of ROOT that a run left when it
# was killed: one without a SEAL whose maker (the process and start time in its marker) is gone.
# A finished sealed directory (with its SEAL) is kept.
rl_stale_sweep() {
  local root="$1" d pid start
  for d in "$root"/seal.?????? "$root"/plants.?????? "$root"/recheck.??????; do
    [ -d "$d" ] && [ ! -L "$d" ] && [ -f "$d/.sealed-build" ] || continue
    case "${d##*/}" in seal.*) [ ! -e "$d/SEAL" ] || continue ;; esac
    read -r _ _ pid start <"$d/.sealed-build" || continue
    [ -n "$pid" ] && [ -n "$start" ] || continue
    [ "$(rl_started "$pid")" != "$start" ] || continue
    rl_bounded_remove "$root" "$d" && echo "removed $d, left by a run that was stopped"
  done
}

# rl_result_new: a new, empty result file for the sealed build (`build --result`), in a new
# private folder under the account's temporary folder, outside every sealed root and checkout;
# its path printed.
rl_result_new() {
  local d; d="$(rl_private_dir "$(rl_user_tmp)" ideil-seal-result)" || return 1
  : >"$d/result" && echo "$d/result"
}

# rl_result_get FILE KEY: the value of KEY in the sealed build's result FILE (the rest of the
# line after `KEY `), printed; nothing when absent.
rl_result_get() {
  /usr/bin/awk -v k="$2" 'index($0, k " ") == 1 { print substr($0, length(k) + 2); exit }' "$1"
}

# rl_result_drop FILE: removes the result file and its private folder.
rl_result_drop() {
  case "$1" in */ideil-seal-result.??????/result) /bin/rm -f "$1" && /bin/rmdir "${1%/result}" ;; esac
}

# The files the verdict writes and the proofs stage compares with the committed ones.
rl_generated=(manual/Manual/ProvedProperties.lean manual/proved.tsv manual/proved-subjects.tsv
  manual/proved-chapter.json)

# rl_proofs_stage CHECKOUT SEALED SCRIPTS: the proofs stage after a sealed build, the same for the
# gate (scripts/proofs-check.sh) and the release (scripts/release-build.sh): (1) each generated
# file of SEALED/out is byte-equal to CHECKOUT's committed one; (2) the self-test in a copy of
# SEALED; (3) the second checker (con-leche) on every theorem module and on LeanKernel.Quick (`allowedRewrites`). SCRIPTS is the folder of
# the trusted scripts. Prints its steps; status 1 on the first failure.
rl_proofs_stage() {
  local ck="$1" s="$2" sc="$3" f stale=0 diffout
  for f in "${rl_generated[@]}"; do
    diffout="$(/usr/bin/diff -u "$ck/$f" "$s/out/${f##*/}" 2>&1)" && continue
    printf '%s\n' "$diffout" | /usr/bin/head -n 40 | /usr/bin/sed 's/^/   | /'
    echo "proofs: $f differs from the verdict of the sealed build; run bash scripts/proofs-check.sh --update"
    stale=1
  done
  [ $stale = 0 ] || { echo "proofs: FAIL (stale generated files)"; return 1; }
  echo "proofs: the generated files equal the verdict's (${rl_generated[*]})"
  /bin/bash "$sc/sealed-build.sh" selftest "$s" || { echo "proofs: FAIL (selftest)"; return 1; }
  echo "-- recheck"
  local mods=() m
  while IFS= read -r -d '' m; do mods+=("$m"); done < <(rl_proof_modules "$s/src/proofs")
  # (with them the module of the rewrites of compiled code that the check allows, whose lemmas the check relies on)
  /bin/bash "$sc/sealed-build.sh" recheck "$s" recheck "${mods[@]}" LeanKernel.Quick || { echo "proofs: FAIL (recheck)"; return 1; }
}

# rl_proof_modules DIR: prints the module of each .lean file under DIR/IdeilProofs, sorted, each
# followed by a NUL (names read NUL-separated; a caller reads them into an array with `read -d ''`,
# so no file name is split or expanded by the shell, and no `eval` runs).
rl_proof_modules() {
  local f
  while IFS= read -r -d '' f; do f="${f%.lean}"; printf '%s\0' "${f//\//.}"; done \
    < <(cd "$1" && /usr/bin/find IdeilProofs -name '*.lean' -print0 | LC_ALL=C /usr/bin/sort -z)
}

# rl_sandboxed PROFILE OUT BUILDS READS SEALROOT TC PHASEC TRUSTED -- CMD...: runs CMD under
# /usr/bin/sandbox-exec with PROFILE (scripts/phase-a.sb): writes allowed only in OUT and the
# build trees BUILDS (a colon-separated list of at most five absolute folders) and denied in
# SEALROOT, TC, PHASEC and TRUSTED; reads of the account's home (from the user database, never
# from HOME), of the shared temporary folder, of /Volumes and of the account's folder under
# /private/var/folders (USERDIR: the parent of its temporary folder) denied except its Lean
# toolchains (`.elan`), OUT, BUILDS and READS (a colon-separated list of at most six absolute
# folders); returns CMD's status.
rl_sandboxed() {
  local prof="$1" out="$2" builds="$3" reads="$4" sr="$5" tc="$6" pc="$7" tr="$8" b i=1 args=() home userdir; shift 8
  [ "$1" = -- ] && shift
  home="$(/usr/bin/dscl . -read "/Users/$(/usr/bin/id -un)" NFSHomeDirectory | /usr/bin/awk '{ print $2 }')"
  rl_plain_path "$home" || return 1
  IFS=: read -r -a _rl_b <<<"$builds"
  for b in "${_rl_b[@]}" "$out" "$out" "$out" "$out" "$out"; do
    [ $i -le 5 ] || break
    args+=(-D "BUILD$i=$b"); i=$((i + 1))
  done
  i=1; IFS=: read -r -a _rl_b <<<"$reads"
  for b in "${_rl_b[@]}" "$out" "$out" "$out" "$out" "$out" "$out"; do
    [ $i -le 6 ] || break
    args+=(-D "READ$i=$b"); i=$((i + 1))
  done
  userdir="$(rl_user_tmp)" && userdir="${userdir%/*}" && rl_plain_path "$userdir" || return 1
  /usr/bin/sandbox-exec -f "$prof" -D "OUT=$out" "${args[@]}" -D "SEALROOT=$sr" -D "TOOLCHAIN=$tc" \
    -D "PHASEC=$pc" -D "TRUSTED=$tr" -D "HOME=$home" -D "ELAN=$home/.elan" -D "USERDIR=$userdir" "$@"
}

# rl_left_processes TOKEN TREE...: prints each process of this account that is still running
# and carries TOKEN in its environment (every step of phase A is started with
# IDEIL_PHASE_A=<TOKEN>; `ps -E` reads the environment of every program but Apple's own), or whose
# current folder or program lies under one of the TREEs (`lsof -d cwd,txt`); nothing when none is
# left. An Apple program that dropped the token and left the trees is not seen: the sandbox, not
# this check, confines it.
rl_left_processes() {
  local token="$1"; shift
  # (the name and the token are passed apart, so this awk's own command line does not match)
  /bin/ps -E -ww -x -o pid=,command= 2>/dev/null | /usr/bin/awk -v n="IDEIL_PHASE_A=" -v t="$token" \
    'index($0, n t) { print "process " $1 " carries the phase-A token" }'
  /usr/sbin/lsof -n -P -w -u "$(/usr/bin/id -u)" -a -d cwd,txt -F pn 2>/dev/null | RL_TREES="$(printf '%s\n' "$@")" \
    /usr/bin/awk 'BEGIN { n = split(ENVIRON["RL_TREES"], t, "\n") }
    /^p/ { pid = substr($0, 2) } /^n/ { f = substr($0, 2)
      for (i = 1; i <= n; i++) if (t[i] != "" && (f == t[i] || index(f, t[i] "/") == 1))
        print "process " pid " has " f " open (under a phase-A tree)" }' | /usr/bin/sort -u
}

