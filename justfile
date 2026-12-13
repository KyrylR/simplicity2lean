set shell := ["bash", "-euo", "pipefail", "-c"]

# Run full CI gate: Rust checks, Lean hygiene audit, and all verified examples
check: rust verify-hygiene verify-examples

# Check formatting, Lean prerequisite, unit + jet-catalog tests, and clippy
rust:
    test -f lean/lakefile.toml
    cargo fmt --all -- --check
    cd lean && lake build --wfail Simplicity2Lean
    cargo test --all-targets --locked
    cargo clippy --all-targets --locked -- -D warnings

# Build all Lean modules without running the artifact audit
lean:
    cd lean && lake build --wfail

# Build, kernel-audit, and leanchecker-replay all non-Init declarations
verify-hygiene:
    ./scripts/lean-audit.sh lean

# Verify one contract safety certificate against its canonical 64-hex CMR
verify thm cmr:
    ./scripts/lean-audit.sh verify lean {{ quote(thm) }} {{ quote(cmr) }}

# Verify all four example contract certificates
verify-examples: \
    (verify "Examples.P2PK.certified"     "1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465") \
    (verify "Examples.P2MS.certified"     "af5b897effb80a06fa19362347b7807dc0e774eaf4271d6526545965b44ddc3e") \
    (verify "Examples.LastWill.certified" "37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de") \
    (verify "Examples.HashLoop.certified" "988c6d7a1c50012028523debc8ec575ce96920c46a45f663051aa3309f6fc539")

[private]
_extract name *args:
    simc {{ args }} | cargo run --quiet --locked -- extract - --module Examples.{{ name }} --out-dir lean/Examples/{{ name }}

# Re-extract all four example Skel.lean and Live.lean files (requires simc)
extract-examples: \
    (_extract "P2PK"     "-a" "examples/p2pk/p2pk.args" "examples/p2pk/p2pk.simf") \
    (_extract "P2MS"     "examples/p2ms/p2ms.simf") \
    (_extract "LastWill" "-Z" "enums" "examples/last_will/last_will.simf") \
    (_extract "HashLoop" "examples/hash_loop/hash_loop.simf")

# Auto-fix clippy warnings and format Rust code (modifies dirty/staged files)
fix:
    cargo clippy --all-targets --locked --fix --allow-dirty --allow-staged
    cargo fmt --all
