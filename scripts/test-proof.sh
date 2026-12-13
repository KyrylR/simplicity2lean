#!/usr/bin/env bash
# Exercise the public reviewer interface on real exports. Require the intended reason for rejection.
set -euo pipefail
just verify P2PK
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export SIMPLICITY_SPEC_REPO=lean/.lake/packages/simplicity-spec
tool=target/debug/simplicity2lean
proof=target/proofs/P2PK.ndjson
program=lean/Examples/P2PK/Program.base64

reject() {
    local reason=$1
    shift
    if "$tool" verify Examples.P2PK --proof "$proof" "$@" >"$dir/log" 2>&1 ||
       grep -q '^verified:' "$dir/log" || ! grep -Fq "$reason" "$dir/log"; then
        cat "$dir/log" >&2
        echo "Expected rejection containing $reason" >&2
        exit 1
    fi
    echo "Rejected as expected ($reason)"
}

# Changing just one bit must fail even when no program is supplied with the pin.
wrong=1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d464
reject 'CMR mismatch' --program "$program" --cmr "$wrong"
reject 'proof does not match' --cmr "$wrong"

# Keep the name, theorem type and CMR, but change the key behind Policy.
sed 's/81798$/81799/' lean/Examples/P2PK/Policy.lean >"$dir/Policy.lean"
reject 'Examples.P2PK.alicePk' --policy "$dir/Policy.lean"

# Keep both toolchains working on the same author sources.
for name in P2MS LastWill HashLoop; do
    just prove "$name"
done

# Run the installed CLI interface in a separate Lake project. Use the local Lean
# package here because the versioned Git tag is created after release checks.
tool="$PWD/$tool"
example="$PWD/lean/Examples/P2PK"
export SIMPLICITY_SPEC_REPO="$PWD/$SIMPLICITY_SPEC_REPO"
ln -s "$PWD/lean" "$dir/toolkit"
cd "$dir"
"$tool" init Contracts.Demo
cd lean
sed -e '/^git = /d' -e '/^rev = /d' -e 's|^subDir = .*|path = "../toolkit"|' lakefile.toml >local.toml
mv local.toml lakefile.toml
"$tool" extract "$example/Program.base64" --module Contracts.Demo --out-dir Contracts/Demo
for file in Policy Spec; do
    sed 's/Examples\.P2PK/Contracts.Demo/g' "$example/$file.lean" >"Contracts/Demo/$file.lean"
done
"$tool" prove Contracts.Demo
"$tool" verify Contracts.Demo --proof Demo.ndjson
