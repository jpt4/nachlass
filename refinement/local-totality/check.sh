#!/usr/bin/env bash
# Run from any directory. Uses Lean's bundled Std, no Lake packages.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
if ! command -v lean >/dev/null; then
    printf '%s\n' 'Install Lean 4.16.0 and put lean on PATH.' >&2
    exit 1
fi
lean --version
build=$(mktemp -d "${TMPDIR:-/tmp}/sjas-local-totality.XXXXXXXX")
trap 'rm -r -- "$build"' EXIT
export LEAN_PATH="$build"
flags=(-t0 -DwarningAsError=true)
modules=(
    Thinning Quotients InitialSegment OldLanguage Conventions Iterated
    Elementary BinaryQuotients Omitted MissingValue FiniteFragment CountLog
    Xtab ProofCodes Guarded Reported Words FixedBasis Capped Reversed
)
for name in "${modules[@]}"; do
    printf 'Checking %s.lean\n' "$name"
    lean "${flags[@]}" -o "$build/$name.olean" "$name.lean"
done
lean "${flags[@]}" Audit.lean
