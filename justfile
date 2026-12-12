set shell := ["bash", "-euo", "pipefail", "-c"]

check: rust verify-hygiene verify-examples

rust:
    test -f lean/lakefile.toml
    cargo fmt --all -- --check
    cargo build --all-targets --locked
    cargo test --all-targets --locked
    cargo clippy --all-targets --locked -- -D warnings

lean:
    cd lean && lake build --wfail

verify-hygiene:
    ./scripts/lean-audit.sh lean

verify thm cmr:
    ./scripts/lean-audit.sh verify lean {{ quote(thm) }} {{ quote(cmr) }}

verify-examples:
    ./scripts/lean-audit.sh verify lean Examples.P2PK.certified 1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465
    ./scripts/lean-audit.sh verify lean Examples.P2MS.certified af5b897effb80a06fa19362347b7807dc0e774eaf4271d6526545965b44ddc3e
    ./scripts/lean-audit.sh verify lean Examples.LastWill.certified 37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de
    ./scripts/lean-audit.sh verify lean Examples.HashLoop.certified 988c6d7a1c50012028523debc8ec575ce96920c46a45f663051aa3309f6fc539

extract-examples:
    cargo build --locked
    simc -a examples/p2pk/p2pk.args examples/p2pk/p2pk.simf | cargo run --quiet --locked -- extract - --module Examples.P2PK --out-dir lean/Examples/P2PK
    simc examples/p2ms/p2ms.simf | cargo run --quiet --locked -- extract - --module Examples.P2MS --out-dir lean/Examples/P2MS
    simc -Z enums examples/last_will/last_will.simf | cargo run --quiet --locked -- extract - --module Examples.LastWill --out-dir lean/Examples/LastWill
    simc examples/hash_loop/hash_loop.simf | cargo run --quiet --locked -- extract - --module Examples.HashLoop --out-dir lean/Examples/HashLoop

fix:
    cargo clippy --all-targets --locked --fix --allow-dirty --allow-staged
    cargo fmt --all
