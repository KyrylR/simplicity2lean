set shell := ["bash", "-euo", "pipefail", "-c"]

check: rust lean verify-hygiene

rust:
    cargo fmt --all -- --check
    cargo build --all-targets --locked
    cargo test --all-targets --locked
    cargo clippy --all-targets --locked -- -D warnings

lean:
    cd lean && lake build --wfail

verify-hygiene:
    ./scripts/lean-audit.sh lean Simplicity2Lean Simplicity2Lean Simplicity2Lean

fix:
    cargo clippy --all-targets --locked --fix --allow-dirty --allow-staged
    cargo fmt --all
