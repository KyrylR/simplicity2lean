set shell := ["bash", "-euo", "pipefail", "-c"]

check: rust verify-hygiene

rust:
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

fix:
    cargo clippy --all-targets --locked --fix --allow-dirty --allow-staged
    cargo fmt --all
