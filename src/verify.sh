# Embedded in the installed binary. Only the reviewer supplies Lean source.
set -euo pipefail
export LC_ALL=C LEAN_ABORT_ON_PANIC=1 LAKE_ARTIFACT_CACHE=false
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN LAKE_CACHE_DIR
module=$1
root=$2
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

# Take one snapshot for both the comparison and kernel replay.
base=${module//.//}
mkdir -p "$dir/$base"
cp "$3" "$dir/$base/Policy.lean"
cp "$4" "$dir/proof.ndjson"

# Use a clean source tree even when the pinned Git objects are cached locally.
if [[ -n ${SIMPLICITY_SPEC_REPO:-} ]]; then
    repo=$SIMPLICITY_SPEC_REPO
else
    repo="$dir/spec"
    git init -q "$repo"
    git -C "$repo" fetch -q --depth=1 https://github.com/KyrylR/rust4simplicity "$S2L_REV"
fi
git --no-replace-objects -C "$repo" archive "$S2L_REV" rust/crates/core/proofs/lean |
    tar -xf - -C "$dir" --strip-components=5

cd "$dir"
printf '%s\n' "$S2L_TOOLCHAIN" >lean-toolchain
mkdir Simplicity2Lean
printf '%s' "$S2L_STATEMENT" >Simplicity2Lean/Statement.lean
printf '%s' "$S2L_CHECK" >Check.lean
cat >lakefile.toml <<'EOF'
name = "review"
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "SimplicityCore"
roots = ["SimplicityCore.Spec"]
[[lean_lib]]
name = "Simplicity2Lean"
EOF
cat >Expected.lean <<EOF
import $module.Policy

def requestedPolicy : Prop :=
  Simplicity2Lean.Claim (Simplicity.Hash256.ofBitVec 0x$root#256) $module.Policy
EOF

bin=$(elan run "$S2L_TOOLCHAIN" lean --print-prefix)/bin
echo "Building the reviewer statement ($S2L_TOOLCHAIN)" >&2
"$bin/lake" -q build --wfail Simplicity2Lean.Statement
export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD"
"$bin/lean" -DautoImplicit=false -o "$base/Policy.olean" "$base/Policy.lean"
"$bin/lean" -DautoImplicit=false -o Expected.olean Expected.lean
read -r -a roots <<<"$S2L_ROOTS"
"$bin/leanexport" Expected -- requestedPolicy propext Quot.sound "${roots[@]}" >expected.ndjson
echo "Comparing the CMR, policy, definitions and axioms" >&2
"$bin/lean" --run Check.lean "${roots[@]}"
echo "Replaying the proof with leanchecker and Nanoda" >&2
"$bin/leanchecker" --silent --from-export proof.ndjson
cat >nanoda.json <<'EOF'
{
  "use_stdin": false, "export_file_path": "proof.ndjson",
  "permitted_axioms": ["propext", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 4, "nat_extension": true, "string_extension": true
}
EOF
"$bin/nanoda_bin" nanoda.json

# Fingerprint the private copies that actually passed both checks.
if command -v sha256sum >/dev/null; then
    sha256sum "$base/Policy.lean" proof.ndjson
else
    shasum -a 256 "$base/Policy.lean" proof.ndjson
fi
