# simplicity2lean

Extract Simplicity programs into Lean 4, prove what every successful spend enforces, and
construct a spend witness against the formal Elements semantics from `rust4simplicity`.
Supports `1 ⊢ 1` Elements programs; rejects `disconnect`, non-zero `fail` entropy, opaque
hidden commitments, and deprecated jets.

## Extract a program

The crates.io package requires Rust 1.88+ and ships only the Rust CLI. It reads raw base64
or plain-text `simc` output and writes `Skel.lean` and `Live.lean`:

```sh
cargo install simplicity2lean --locked
printf '%s\n' '1JtLzfMz987l3WKtAxSudDhYOBTf5tlucUbKz5QK2LfAvMAjgMAqcUbGAgA=' \
  | simplicity2lean extract - --module Demo --out-dir Demo
```

This writes `Demo/Skel.lean` and `Demo/Live.lean`. Inside a checkout of this repo, use
`cargo run --locked -- extract` to match the checked-in proofs: generate under
`lean/Examples/MyContract` with `--module Examples.MyContract`, add `Policy.lean` and
`Spec.lean`, import `Examples.MyContract.Spec` from `lean/Examples.lean` for the default
build, and verify explicitly with `just verify`.

## Verify the examples

Verifying the Lean 4 proofs requires a repo checkout plus Rust 1.88+ (`rustfmt`, Clippy),
Bash, Git, `just`, and `elan` (`simc` is only needed to compile `.simf` files or
regenerate examples):

```sh
git clone https://github.com/KyrylR/simplicity2lean && cd simplicity2lean && just check

# Verify one safety certificate against its 64-hex commitment Merkle root (CMR)
just verify Examples.LastWill.certified \
  37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de
```

Four verified SimplicityHL contracts (`p2pk`, `p2ms`, `last_will`, `hash_loop`) live in
[`examples/`](examples/README.md) with full CMRs, DAG node counts, and regeneration steps.
In `last_will`, `hot_key_fee_drain_live` proves a successful hot-key execution in the
formal Elements model where the refresh covenant passes while assigning the full 1 L-BTC
balance to fees.

## How it works

Each verified contract pairs two generated files (`Skel.lean`, `Live.lean`) with two
handwritten files (`Policy.lean`, `Spec.lean`), plus optional shared helpers such as
`lean/Examples/Common.lean`:

| File | Role |
| --- | --- |
| `Skel.lean` | Closed commitment DAG (`skel`, canonical `cmr`, and kernel-checked `skel_cmr`) |
| `Live.lean` | Unpruned typed spend template (`Witness`, `prog`, `prog_agree`) |
| `Policy.lean` | Isolated spec defining `Policy : ElementsEnv → ElementsTrace → Prop` |
| `Spec.lean` | Safety proof (`ElementsCertified`) and optional spend-path liveness (`ElementsLive`) |

- **Safety & liveness.** `ElementsCertified H skel Policy` proves `skel` commits to CMR `H`
  and every successful run agreeing with `skel` on a well-formed `ElementsEnv` (`env.WF`,
  `env.scriptCmr = H`) satisfies `Policy`. `ElementsLive H skel prog` exhibits a well-formed
  environment committing to `H` and a witness on which `prog` succeeds and agrees with `skel`.
- **Verification scope.** Both `just verify` and `just check` replay the selected proof
  modules through the Lean kernel and `leanchecker`. `just verify` mechanically checks one
  `ElementsCertified` theorem's signature, canonical CMR binding, and `Policy` import
  isolation; `just check` runs the Rust suite, full-repo hygiene audit, and `just verify`
  across all four examples, replaying their `live` theorems too.

For **any** `1 ⊢ 1` Simplicity program `t` with CMR `H` evaluating to `some ()` on a
well-formed `ElementsEnv` (`env.WF`, `env.scriptCmr = H`), `elements_certified_sound`
upgrades `ElementsCertified` to `ElementsSound`: either the jet trace satisfies `Policy`,
or `t` exhibits unequal commitment heads with the same SHA-256 hash against `skel`:

```lean
Policy env (evalTrace ElementsJet.jetSem env t () [])
  ∨ Collision ElementsJet.jetRoot skel t
```

## Trust boundary & audit

- **Outside the trusted computing base (TCB):** `simc`, the `simplicity2lean` CLI,
  generated `Skel.lean` / `Live.lean`, and handwritten `Spec.lean` / shared helpers.
- **Inside the TCB:** the Lean 4 toolchain (`lean`, `lake`, `leanchecker`, and the
  elaborator for trusted modules), `scripts/lean-audit.sh`, `Init`, `SimplicityCore.Spec`,
  `Simplicity2Lean` (`lean/Simplicity2Lean/`), and the reviewed `Policy.lean`.

Lake builds run arbitrary build-time code (`#eval`, macros), and `.olean` deserialization
assumes well-formed binaries. To audit untrusted proofs:

1. Build the contract in an isolated sandbox with this repo, scripts, toolchain, and kernel
   read-only (keeping build output directories writable).
2. Copy only untrusted `.olean` files (preserving module paths, including shared helpers,
   and excluding `Policy.olean`, `.olean.server`, `.olean.private`, and `.ir`) into
   `lean/.lake/build/lib/lean/` of a clean workspace with your reviewed `Policy.lean`.
3. Run `./scripts/lean-audit.sh verify --no-build lean <Thm> <cmr-hex>` (`--no-build`
   skips building untrusted modules while rebuilding trusted roots and `Policy.lean`).

`scripts/lean-audit.sh` then enforces three layers:

- **Source integrity & hygiene:** computes the `simplicity-spec` tree digest directly from
  disk and uses a local Lake path override for an existing checkout (initial dependency
  acquisition still uses ordinary Lake and Git), cleanly rebuilds `SimplicityCore.Spec`,
  `Simplicity2Lean`, and (in `verify` mode) `<Contract>.Policy` with Lake's artifact cache
  disabled, and rejects symlinks, non-canonical paths, unexpected
  `.olean.server`/`.olean.private`/`.ir` files, module-system flags, and untrusted
  duplicate declarations.
- **Declaration & contract checks:** restricts axioms to `Init`'s `propext`,
  `Classical.choice`, and `Quot.sound`; forbids `unsafe`, `opaque`, and `partial` defs
  (except safe-parent `_unsafe_rec`); and in `verify` mode checks that `<Thm>` is
  monomorphic, binds `ElementsCertified` to the canonical CMR definition matching
  `<cmr-hex>`, and uses a `<Contract>.Policy` importing only trusted modules.
- **Canonical replay:** rebuilds untrusted ASTs and primitives from scratch, replays every
  non-partial untrusted declaration through the C++ Lean kernel with exact `Expr.equal`
  comparison (validating permitted `_unsafe_rec` helpers separately), and replays every
  non-`Init` module in `leanchecker`.

## License

Dual-licensed under [Apache-2.0](LICENSES/Apache-2.0.txt) or [MIT](LICENSES/MIT.txt); see
[LICENSE](LICENSE) for details.
