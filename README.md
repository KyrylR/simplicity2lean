# simplicity2lean

Extract [Simplicity](https://simplicity-lang.org/) and SimplicityHL contracts
into Lean 4 to prove what every successful spend must enforce and demonstrate
that valid spends succeed, backed by
[`rust4simplicity`](https://github.com/KyrylR/rust4simplicity) (`0.10.0`,
pure-`Init` `SimplicityCore.Spec`).

## Usage

The crates.io package (`simplicity2lean`) ships only the standalone Rust
extractor CLI in `src/main.rs` (`simplicity2lean extract`). Running the Lean 4
proofs, `scripts/lean-audit.sh`, and `just check` requires a checkout of this
repository.

```sh
# Extract Skel.lean and Live.lean from plain-text simc output or raw base64
simc contract.simf | simplicity2lean extract - \
  --module Examples.MyContract \
  --out-dir lean/Examples/MyContract

# Run Rust checks, Lean hygiene audit, and verify + leanchecker on all 4 examples
just check

# Verify a single contract theorem against its canonical 64-hex CMR
just verify Examples.LastWill.certified \
  37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de

# Re-extract all 4 example skeletons and spend templates (requires simc)
just extract-examples
```

## How it works

1. Compile a SimplicityHL contract with `simc` (or provide raw base64 for a
   `1 ⊢ 1` Elements program).
2. Run `simplicity2lean extract` to generate `Skel.lean` and `Live.lean`.
3. Author an isolated `Policy.lean` defining `ElementsEnv → ElementsTrace → Prop`
   over the transaction environment and executed jet calls.
4. Prove safety (`ElementsCertified`)—and optionally spend-path liveness
   (`ElementsLive`)—in `Spec.lean`.

| File | Role |
| --- | --- |
| `Skel.lean` | Generated closed DAG with kernel-checked CMR certificates. |
| `Live.lean` | Generated unpruned, typed spend template. |
| `Policy.lean` | Human-reviewed predicate over the environment and jet trace. |
| `Spec.lean` | Handwritten safety, soundness, and spend-liveness proofs. |

## Soundness guarantee

- **Safety.** `ElementsCertified` proves that every successful execution
  agreeing with the certified skeleton satisfies `Policy`.
- **Liveness.** `ElementsLive` exhibits a well-formed environment and witness
  on which the spend succeeds.
- **Verification scope.** `just verify` requires only a safety certificate.
  The four examples also prove liveness, which `just check` verifies.

From `ElementsCertified`, `elements_certified_sound` proves universal on-chain
soundness: for **any** `1 ⊢ 1` Simplicity program `t` whose CMR equals `H` and
that evaluates to `some ()` on a well-formed `ElementsEnv` (`env.WF`,
`env.scriptCmr = H`), either the executed jet trace satisfies the policy or `t`
exhibits a SHA-256 commitment collision against the certified skeleton:

```lean
Policy env (evalTrace ElementsJet.jetSem env t () [])
  ∨ Collision ElementsJet.jetRoot skel t
```

## Verified examples

Four verified SimplicityHL contracts live in [`examples/`](examples/README.md)
with full 64-hex CMRs, node counts, and `simc` commands:

- **`p2pk`** and **`p2ms`** — single-key and 2-of-3 BIP-340 multisig policies
  plus kernel-checked spend witnesses.
- **`last_will`** — 3-branch inherit/cold/hot-refresh covenant plus
  `hot_key_fee_drain_live`, showing the hot key can drain the balance to fees.
- **`hash_loop`** — 256-iteration `for_while` SHA-256 loop proved linearly
  across shared DAG layers (~1.4s `leanchecker`).

## Trust boundary

- **Outside the TCB:** `simc`, the `simplicity2lean` extractor CLI, generated
  `Skel.lean` / `Live.lean`, and contract `Spec.lean` proofs.
- **Inside the TCB:** the Lean 4 toolchain (`lean`, `lake`, `leanchecker`, and
  the elaborator for trusted modules), `scripts/lean-audit.sh`, `Init`,
  `SimplicityCore.Spec`, `Simplicity2Lean` (`lean/Simplicity2Lean/`), and the
  reviewed `Policy.lean`.

### Reviewing untrusted proofs

Lake builds execute arbitrary Lean build-time code (`#eval`, macros), and
loading `.olean` files assumes well-formed binaries. To audit untrusted proofs:

1. Build the contract in an isolated sandbox with this repository, scripts,
   toolchain, and kernel read-only.
2. Copy only the untrusted contract `.olean` files into a clean workspace
   holding your reviewed `Policy.lean`. Exclude `Policy.olean`,
   `.olean.server`, `.olean.private`, and `.ir`.
3. Run `./scripts/lean-audit.sh verify --no-build lean <Thm> <cmr-hex>`.

`scripts/lean-audit.sh` then:

- Hashes the on-disk `simplicity-spec` sources against the pinned SHA-256
  digest without running `git` on the checkout, disables Lake's artifact cache
  (`LAKE_ARTIFACT_CACHE=false`), and cleanly rebuilds `SimplicityCore.Spec`,
  `Simplicity2Lean`, and (in `verify` mode) `<Contract>.Policy` from local
  source.
- Rejects symlinks, non-canonical module or file names, extra `.olean`/`.ir`
  parts, and any duplicate declarations involving untrusted modules.
- Canonicalizes untrusted primitives (`Nat`, `String`, `UInt32`, `Bool`,
  `BinderInfo`), reconstructs untrusted ASTs (normalizing kernel-irrelevant
  `MData` to `MData.empty`) to verify cached `hash`/`data` words, replays them
  through the C++ Lean kernel with `Expr.equal` field checks (validating
  `_unsafe_rec` helpers against their safe parent definitions), and replays
  every module independently in `leanchecker`.

## License

Licensed under either of [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt), at your option.
