#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
export LC_ALL=C.UTF-8 TZ=UTC
mkdir -p .lake
if [[ ! -e .lake/packages ]]; then
  cache="${MATHLIB_PACKAGES:-../mathlib-cache}"
  [[ -d "$cache/mathlib" ]] || { echo 'Set MATHLIB_PACKAGES to the pinned package cache.' >&2; exit 1; }
  ln -s "$(realpath --relative-to=.lake "$cache")" .lake/packages
fi
lean --version | grep 'version 4.33.1,'
pin=$(python3 -c 'import json; print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"]=="mathlib"))')
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == "$pin" ]]
# Resolve the import path only. Compile exclusively into a fresh local directory.
out=.lake/build/lib/lean
mkdir -p "$out"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
rm -rf "$out/Games" "$out/Games.olean"
mkdir -p "$out/Games"
compile() {
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
compile Games/Core
compile Games/Minimax & other=$!
compile Games/Polytope
wait "$other"
compile Games/Frontier
compile Games/Attainment
compile Games/Separation & other=$!
compile Games/Tolerance
wait "$other"
compile Games/Consequences
compile Games
lean Audit.lean > axioms.txt
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex >.lake/typeset.log 2>&1 || {
    tail -40 .lake/typeset.log >&2
    exit 1
}
mv main.log .lake/main.log
if grep -E 'Overfull|Underfull|Missing character|undefined references|Warning' .lake/main.log; then
    exit 1
fi
python3 audit.py
sha256sum --check SHA256SUMS.txt
