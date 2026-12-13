# Author side only. The reviewer never calls Lake on the author's workspace.
set -euo pipefail
export LC_ALL=C LEAN_ABORT_ON_PANIC=1
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
module=$1
root=$2
out=$3
project=$(cd "$4" && pwd)
top=${module%%.*}

# Resolve the author's dependencies with their original Lake version. Export
# from source in a fresh build, keeping both versions' object files separate.
core= toolkit=
sources=$(cd "$project" && lake env printenv LEAN_SRC_PATH)
IFS=: read -r -a paths <<<"$sources"
for path in "${paths[@]}"; do
    [[ ! -f "$path/SimplicityCore/Spec.lean" ]] || core=$path
    [[ ! -f "$path/Simplicity2Lean.lean" ]] || toolkit=$path
done
if [[ -z $toolkit || -z $core ]]; then
    echo "Add simplicity2lean to the Lake project and run lake update." >&2
    exit 1
fi

parent=$(dirname "$out")
mkdir -p "$parent"
dir=$(mktemp -d "$parent/.simplicity2lean.XXXXXXXX")
trap 'rm -rf "$dir"' EXIT
(
    cd "$dir"
    ln -s "$core" core
    ln -s "$toolkit" toolkit
    ln -s "$project" author
    printf '%s\n' "$S2L_TOOLCHAIN" >lean-toolchain
    cat >lakefile.toml <<EOF
name = "portable"
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "SimplicityCore"
roots = ["SimplicityCore.Spec"]
srcDir = "core"
[[lean_lib]]
name = "Simplicity2Lean"
srcDir = "toolkit"
[[lean_lib]]
name = "$top"
srcDir = "author"
EOF
    if [[ $top != Examples ]]; then
        cat >>lakefile.toml <<'EOF'
[[lean_lib]]
name = "Examples"
srcDir = "toolkit"
EOF
    fi
    cat >Submission.lean <<EOF
import $module.Spec

theorem verifiedPolicy :
    Simplicity2Lean.Claim (Simplicity.Hash256.ofBitVec 0x$root#256) $module.Policy :=
  Simplicity2Lean.claim_of_certified_live $module.certified $module.live
EOF
    bin=$(elan run "$S2L_TOOLCHAIN" lean --print-prefix)/bin
    "$bin/lake" build --wfail "$module.Spec"
    export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD"
    "$bin/lean" -o Submission.olean Submission.lean
    read -r -a roots <<<"$S2L_ROOTS"
    "$bin/leanexport" Submission -- verifiedPolicy propext Quot.sound "${roots[@]}" >proof.ndjson
)
mv "$dir/proof.ndjson" "$out"
