#!/usr/bin/env bash
# Run only on author-controlled sources. The reviewer never invokes this script.
set -euo pipefail
export LC_ALL=C LEAN_ABORT_ON_PANIC=1
name=$1
[[ $name =~ ^[a-zA-Z][a-zA-Z0-9_]*$ ]] || { echo "expected a contract name, e.g. P2PK" >&2; exit 1; }
module=Examples.$name
program=lean/Examples/$name/Program.base64
root=$(cargo run --quiet --locked -- cmr "$program")

# Resolve the pinned source for a clean checkout before using the separate export toolchain.
(cd lean && lake env true)
cd proof
lake build --wfail "$module.Spec"
dir=$(mktemp -d .lake/export.XXXXXXXX)
trap 'rm -rf "$dir"' EXIT
cat >"$dir/Submission.lean" <<EOF
import $module.Spec

theorem verifiedPolicy :
    Simplicity2Lean.Claim (Simplicity.Hash256.ofBitVec 0x$root#256) $module.Policy :=
  Simplicity2Lean.claim_of_certified_live $module.certified $module.live
EOF

read -r -a roots <<<"$(tr '\n' ' ' <roots)"
export LEAN_PATH="$(pwd)/$dir:$(lake env printenv LEAN_PATH)"
lean -R "$dir" -o "$dir/Submission.olean" "$dir/Submission.lean"
lake_bin=$(lean --print-prefix)/bin
"$lake_bin/leanexport" Submission -- verifiedPolicy propext Quot.sound "${roots[@]}" >"$dir/proof.ndjson"
mkdir -p ../target/proofs
mv "$dir/proof.ndjson" "../target/proofs/$name.ndjson"
echo "Exported target/proofs/$name.ndjson"
