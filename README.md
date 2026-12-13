# simplicity2lean

Extract Simplicity programs into Lean 4, prove what every successful spend enforces, and construct a spend witness against the formal Elements semantics from `rust4simplicity`.
Supports `1 ⊢ 1` Elements programs and rejects `disconnect`, non-zero `fail` entropy, opaque hidden commitments, and deprecated jets.

## Extract a program

The crates.io package requires Rust 1.88+ and ships only the Rust CLI, reading raw base64 or plain-text `simc` output to generate `Skel.lean` and `Live.lean`.

```sh
cargo install simplicity2lean --locked
printf '%s\n' '1JtLzfMz987l3WKtAxSudDhYOBTf5tlucUbKz5QK2LfAvMAjgMAqcUbGAgA=' \
  | simplicity2lean extract - --module Demo --out-dir Demo
```

Inside a checkout of this repo, use `just extract MyContract examples/my_contract/my_contract.simf` (or `cargo run --locked -- extract` directly) to match the checked-in proofs.
Add `Policy.lean` and `Spec.lean`, iterate quickly with `cd lean && lake build --wfail Examples.MyContract.Spec`, import `Examples.MyContract.Spec` from `lean/Examples.lean` for the default build, and verify explicitly with `just verify Examples.MyContract.certified <cmr-hex>`.

## Verify the examples

Verifying the Lean 4 proofs requires a repo checkout plus Rust 1.88+ (`rustfmt`, Clippy), Bash, Git, `just`, and `elan`.
`simc` is only needed to compile `.simf` files or regenerate the example outputs.

```sh
git clone https://github.com/KyrylR/simplicity2lean && cd simplicity2lean && just check

# Verify one safety certificate against its 64-hex commitment Merkle root (CMR)
just verify Examples.LastWill.certified \
  37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de
```

Four verified SimplicityHL contracts (`p2pk`, `p2ms`, `last_will`, `hash_loop`) live in [`examples/`](examples/README.md) with their CMRs, DAG sizes, and regeneration steps.
In `last_will`, `hot_key_fee_drain_live` proves a successful hot-key execution in the formal Elements model where the refresh covenant passes while assigning the full 1 L-BTC balance to fees.

## How it works

Each verified contract pairs two generated files with two handwritten files, plus optional shared helpers such as `lean/Examples/Common.lean`.

- `Skel.lean` holds the closed commitment DAG (`skel`), canonical `cmr`, and kernel-checked `skel_cmr`.
- `Live.lean` holds the unpruned typed spend template (`Witness`, `prog`, `prog_agree`).
- `Policy.lean` defines the isolated `Policy : ElementsEnv → ElementsTrace → Prop` specification.
- `Spec.lean` proves safety (`ElementsCertified`) and optional spend-path liveness (`ElementsLive`).

`ElementsCertified H skel Policy` proves `skel` commits to CMR `H` and every successful run agreeing with `skel` on a well-formed `ElementsEnv` (`env.WF`, `env.scriptCmr = H`) satisfies `Policy`.
`ElementsLive H skel prog` exhibits a well-formed environment committing to `H` and a witness on which `prog` succeeds and agrees with `skel`.

Both `just verify` and `just check` replay the selected proof modules through the Lean kernel and `leanchecker`.
`just verify` mechanically checks one `ElementsCertified` theorem signature, canonical CMR binding, and `Policy` import isolation.
`just check` runs the Rust suite, full-repo hygiene audit, and `just verify` across all four examples, replaying their `live` theorems too.

For **any** `1 ⊢ 1` Simplicity program `t` with CMR `H` evaluating to `some ()` on a well-formed `ElementsEnv` (`env.WF`, `env.scriptCmr = H`), `elements_certified_sound` upgrades `ElementsCertified` to `ElementsSound`, showing that either the jet trace satisfies `Policy` or `t` exhibits unequal commitment heads with the same SHA-256 hash against `skel`.

```lean
Policy env (evalTrace ElementsJet.jetSem env t () [])
  ∨ Collision ElementsJet.jetRoot skel t
```

## Trust boundary & audit

- **Untrusted.** `simc`, the `simplicity2lean` CLI, generated `Skel.lean` / `Live.lean`, and handwritten `Spec.lean` / shared helpers stay outside the trusted computing base (TCB).
- **Trusted.** The Lean 4 toolchain (`lean`, `lake`, `leanchecker`, and the elaborator for trusted modules), `scripts/lean-audit.sh`, `Init`, `SimplicityCore.Spec`, `Simplicity2Lean` (`lean/Simplicity2Lean/`), and the reviewed `Policy.lean` form the TCB.

Lake builds run arbitrary build-time code (`#eval`, macros), and `.olean` deserialization assumes well-formed binaries.
Follow these steps to audit untrusted proofs safely.

1. Build the contract in an isolated sandbox with this repo, scripts, toolchain, and kernel read-only while keeping build output directories writable.
2. Copy only untrusted `.olean` files (preserving module paths, including shared helpers, and excluding `Policy.olean`, `.olean.server`, `.olean.private`, and `.ir`) into `lean/.lake/build/lib/lean/` of a clean workspace with your reviewed `Policy.lean`.
3. Run `./scripts/lean-audit.sh verify --no-build lean <Thm> <cmr-hex>` so untrusted modules are not rebuilt while trusted roots and `Policy.lean` are rebuilt cleanly.

### Audit layers

- **Source integrity & hygiene.** Computes the `simplicity-spec` tree digest directly from disk and uses a local Lake path override for an existing checkout (initial dependency acquisition still uses ordinary Lake and Git). Rebuilds `SimplicityCore.Spec`, `Simplicity2Lean`, and (in `verify` mode) `<Contract>.Policy` with Lake's artifact cache disabled, rejecting symlinks, non-canonical paths, unexpected `.olean.server`/`.olean.private`/`.ir` files, module-system flags, and untrusted duplicate declarations.
- **Declaration & contract checks.** Restricts axioms to `Init`'s `propext`, `Classical.choice`, and `Quot.sound` globally, forbids `Classical.choice` in verified certificate and soundness closures, forbids foreign trusted-prefix declarations in untrusted modules, and forbids `unsafe`, `opaque`, and `partial` defs outside `Init` except safe-parent `_unsafe_rec` helpers. In `verify` mode, checks that `<Thm>` is monomorphic, binds `ElementsCertified` to the canonical CMR definition matching `<cmr-hex>`, uses a `<Contract>.Policy` importing only trusted modules, and emits a structured receipt with premises, guarantee, reachable axioms, and replay command.
- **Canonical replay.** Rebuilds untrusted ASTs and primitives from scratch, replays every non-partial untrusted declaration through the C++ Lean kernel with exact `Expr.equal` comparison (validating permitted `_unsafe_rec` helpers separately), and replays every non-`Init` module in `leanchecker`.

## License

Dual-licensed under [Apache-2.0](LICENSES/Apache-2.0.txt) or [MIT](LICENSES/MIT.txt); see [LICENSE](LICENSE) for details.
