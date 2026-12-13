#!/usr/bin/env bash
# Keep the example shortcut on the same export path as external projects.
set -euo pipefail
export LC_ALL=C
name=$1
[[ $name =~ ^[a-zA-Z][a-zA-Z0-9_]*$ ]] || { echo "expected a contract name, e.g. P2PK" >&2; exit 1; }
mkdir -p target/proofs
exec cargo run --quiet --locked -- prove "Examples.$name" --out "target/proofs/$name.ndjson"
