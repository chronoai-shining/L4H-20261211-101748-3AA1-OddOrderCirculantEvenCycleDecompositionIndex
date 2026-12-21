#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu

source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT HUP INT TERM
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

cd "$source_dir"
lean --trust=0 -o "$build_dir/OddCirculantLowerBound.olean" OddCirculantLowerBound.lean
lean --trust=0 LowerFromTarget.lean
lean --trust=0 Order65Families.lean
lean --trust=0 SquareLayers.lean
lean --trust=0 LayerPacking.lean
python3 verify-order65.py
