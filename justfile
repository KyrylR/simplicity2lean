set shell := ["bash", "-euo", "pipefail", "-c"]

# Run the Rust tests and the original source audit
check: rust verify-hygiene verify-examples

# Check formatting, Lean prerequisite, Rust tests, and clippy
rust:
    test -f lean/lakefile.toml
    cargo fmt --all -- --check
    cd lean && lake build --wfail Simplicity2Lean
    cargo test --all-targets --locked
    cargo clippy --all-targets --locked -- -D warnings

# Build all Lean modules without auditing
lean:
    cd lean && lake build --wfail

# Audit and replay every non-Init Lean module
verify-hygiene:
    ./scripts/lean-audit.sh lean

# Export safety and liveness for the reviewer
prove name:
    ./scripts/prove.sh {{ quote(name) }}

# Check an export against the local program and reviewed policy
[positional-arguments]
review name proof cmr="":
    #!/usr/bin/env bash
    set -euo pipefail
    name=$1
    proof=$2
    pin=$3
    set --
    if [[ -n $pin ]]; then set -- --cmr "$pin"; fi
    cache=lean/.lake/packages/simplicity-spec
    if [[ -d $cache ]]; then export SIMPLICITY_SPEC_REPO="$cache"; fi
    cargo run --quiet --locked -- verify "Examples.$name" --proof "$proof" \
        --program "lean/Examples/$name/Program.base64" "$@"

# Prove and check one example, or replay a named safety theorem using the original audit
[positional-arguments]
verify name cmr="":
    #!/usr/bin/env bash
    set -euo pipefail
    if [[ $1 == *.* ]]; then
        root=$2
        module=${1%.*}
        if [[ -z $root ]]; then
            root=$(cargo run --quiet --locked -- cmr "lean/${module//.//}/Program.base64")
            echo "CMR from rust4simplicity, no external pin" >&2
        fi
        exec ./scripts/lean-audit.sh verify lean "$1" "$root"
    fi
    ./scripts/prove.sh "$1"
    just review "$1" "target/proofs/$1.ndjson" "$2"

# Exercise proof exchange and rejection paths
check-portable:
    ./scripts/test-proof.sh

# Verify all four example certificates
verify-examples: \
    (verify "Examples.P2PK.certified" "1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465") \
    (verify "Examples.P2MS.certified" "af5b897effb80a06fa19362347b7807dc0e774eaf4271d6526545965b44ddc3e") \
    (verify "Examples.LastWill.certified" "37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de") \
    (verify "Examples.HashLoop.certified" "988c6d7a1c50012028523debc8ec575ce96920c46a45f663051aa3309f6fc539")

# Extract one SimplicityHL contract into lean/Examples/<name> with simc
[positional-arguments]
extract name +args:
    name=$1; shift; \
    simc "$@" | cargo run --quiet --locked -- extract - \
        --module "Examples.$name" --out-dir "lean/Examples/$name"

# Regenerate example programs, skeletons and live templates with simc
extract-examples: \
    (extract "P2PK" "-a" "examples/p2pk/p2pk.args" "examples/p2pk/p2pk.simf") \
    (extract "P2MS" "examples/p2ms/p2ms.simf") \
    (extract "LastWill" "-Z" "enums" "examples/last_will/last_will.simf") \
    (extract "HashLoop" "examples/hash_loop/hash_loop.simf")

# Auto-fix clippy warnings and format Rust code
fix:
    cargo clippy --all-targets --locked --fix --allow-dirty --allow-staged
    cargo fmt --all
