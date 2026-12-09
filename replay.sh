#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d "${TMPDIR:-/tmp}/mirror-markov-lean.XXXXXXXX")
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for f in Counterexample61 SquaredHalfPlane MirrorCommonEndpoints MirrorCommonTree \
  MirrorCommonNorm Mirror62Bridge MirrorCommonCorrespondence Mirror62Positive \
  Mirror62Main Mirror63 Mirror63Closure MirrorCommonStride Mirror61 \
  MirrorCommonFixedBranch Mirror61Positive Mirror61Final; do
  printf '\nChecking %s.lean\n' "$f"
  lean --trust=0 --root="$src" -o "$build/$f.olean" "$src/$f.lean"
done
printf '\nAuditing final theorem dependencies\n'
lean --trust=0 --root="$src" "$src/MirrorMarkovFull.lean"
printf '\nPASS: source-only replay of all local modules\n'
