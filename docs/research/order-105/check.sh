#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu

source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT HUP INT TERM
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

cd "$source_dir/../order-75"
lean --trust=0 -o "$build_dir/Order75Certificates.olean" Order75Certificates.lean
cd "$source_dir"
lean --trust=0 Order105Certificates.lean
python3 verify_certificates.py
