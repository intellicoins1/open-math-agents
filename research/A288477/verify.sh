#!/bin/sh
set -eu
# Run from a project with the pinned Lean 4.33.1 Mathlib ready under lake env.
srcdir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
export LEAN_PATH="$tmpdir:${LEAN_PATH:-}"
cd "$tmpdir"
mkdir -p OMAStatements
for name in OMAStatements/S_oeis_a288477 T86LunaNear T86Luna983 T86GapLight T86Necessary PrimeWitnessesBelow150504; do
  cp "$srcdir/$name.lean" "$name.lean"
  lean -j1 -M7000 -DElab.async=false -o "$name.olean" "$name.lean"
done
python3 "$srcdir/T86PowerVerify.py" "$srcdir/T86PowerCertificates.json.gz"
