# simplicity2lean

Minimal Lean 4 translation-validation extractor and contract-verification
toolkit for [Simplicity](https://simplicity-lang.org/) / SimplicityHL contracts,
backed by [`rust4simplicity`](https://github.com/KyrylR/rust4simplicity)
(`0.10.0`) and its pure-`Init` `SimplicityCore.Spec`.

## How it works

1. Compile a SimplicityHL contract with `simc` (or provide raw Simplicity
   base64 for a `1 ⊢ 1` Elements program).
2. Run `simplicity2lean extract` to emit a closed DAG skeleton with
   kernel-checked per-node CMR certificates (`Skel.lean`) and an unpruned typed
   spend template (`Live.lean`).
3. Write an isolated business policy (`Policy.lean` — a predicate
   `ElementsEnv → ElementsTrace → Prop` over the transaction environment and
   executed jet calls) and proofs of safety (`ElementsCertified`) and spend-path
   liveness (`ElementsLive`) in `Spec.lean`.
4. `elements_certified_sound` upgrades `ElementsCertified` to universal
   on-chain soundness: for **any** `1 ⊢ 1` Simplicity program `t` whose CMR
   matches `H` and evaluates to `some ()` on a well-formed `ElementsEnv`
   committing to the same script (`env.scriptCmr = H`), either
   `Policy env (evalTrace ElementsJet.jetSem env t () [])` holds or `t`
   exhibits a `Collision` against the certified skeleton.

## Trust boundary

- **Outside the TCB:** SimplicityHL (`simc`), the `simplicity2lean` Rust CLI,
  generated `Skel.lean` / `Live.lean`, and contract `Spec.lean` proofs.
- **Inside the TCB:** the Lean 4 toolchain (`lean`, `lake`, `leanchecker`, and
  the elaborator for `Policy.lean`), `scripts/lean-audit.sh`, `Init`,
  `SimplicityCore.Spec`, `Simplicity2Lean`, and the audited `Policy.lean`.
- **Verification scope:** `just verify` checks safety (`ElementsCertified`);
  liveness (`ElementsLive`) is proved per example in `Spec.lean` and checked by
  `just check`, not required by `verify`.
- **Adversarial review:** Lake builds execute Lean build-time code (`#eval`,
  macros), and `.olean` deserialization assumes well-formed binaries. When
  auditing untrusted contract proofs, build the contract in an isolated sandbox
  (with this repo, scripts, toolchain, and kernel read-only), copy only the
  untrusted contract `.olean` files (never `Policy.olean`, `.olean.server`,
  `.olean.private`, or `.ir`) into a clean workspace holding the reviewed
  `Policy.lean`, and run `./scripts/lean-audit.sh verify --no-build lean <Thm> <cmr-hex>`
  (which hashes the on-disk `simplicity-spec` source tree against the pinned
  SHA-256 digest without invoking `git` on the checkout, disables Lake's
  artifact cache via `LAKE_ARTIFACT_CACHE=false`, deletes and cleanly rebuilds
  `SimplicityCore.Spec`, `Simplicity2Lean`, and in `verify` mode
  `<Contract>.Policy` from local source, rejects symlinks, non-canonical
  module/file names, extra `.olean`/`.ir` parts, and any duplicate declarations
  involving untrusted modules, canonicalizes untrusted primitives
  (`Nat`, `String`, `UInt32`, `Bool`, `BinderInfo`) and reconstructs every
  untrusted `Name`/`Level`/`Expr`/`ConstantInfo` through `@[noinline]` Lean
  constructors — normalizing kernel-irrelevant `MData` to `MData.empty` — to
  verify all cached `hash`/`data` words, replays them through the C++ Lean
  kernel with `Expr.equal` field checks while validating compiler-generated
  `_unsafe_rec` partial helpers against their safe parent definitions, and
  independently replays all modules in `leanchecker`).

> **Note:** The crates.io package (`simplicity2lean`) ships the standalone Rust
> extractor CLI (`simplicity2lean extract`). Running the Lean 4 kernel proofs,
> `scripts/lean-audit.sh`, and `just check` requires a checkout of this
> repository.

## Layout

| Path | Contents |
| --- | --- |
| `src/main.rs` | Minimal `#![forbid(unsafe_code)]` Rust CLI (`simplicity2lean extract`) |
| `lean/Simplicity2Lean/` | Pure-`Init` Lean 4 contract kernel (`UVal`, `Skel`, `Certified`, `Elements`) |
| `examples/` | SimplicityHL sources (`.simf` / `.args`) for the verified corpus |
| `lean/Examples/` | Extracted `Skel`/`Live` modules + handwritten `Policy`/`Spec` proofs |
| `scripts/lean-audit.sh` | Two-phase artifact pin, data-mode kernel audit, and `leanchecker` replay |
| `justfile` | Local and CI verification entrypoints |

## Usage

```sh
# Extract Skel.lean and Live.lean from simc output or raw base64
simc contract.simf | simplicity2lean extract - --module Examples.MyContract --out-dir lean/Examples/MyContract

# Run all Rust checks, Lean hygiene audit, and contract verify + leanchecker on all 4 examples
just check

# Verify a single contract theorem against its canonical 64-hex CMR
just verify Examples.LastWill.certified 37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de

# Re-extract all 4 example skeletons/templates from examples/*.simf (requires simc)
just extract-examples
```

## Verified examples

See [`examples/README.md`](examples/README.md) for full details and `simc`
invocations:

| Example | CMR | What is proved |
| --- | --- | --- |
| `p2pk` | `1abc423d...5ec7d465` | BIP-340 execution-bound `Policy` + kernel-checked spend liveness |
| `p2ms` | `af5b897e...b44ddc3e` | 2-of-3 multisig counter requires two distinct verified BIP-340 calls + liveness |
| `last_will` | `37050f40...df1ee7de` | 3-branch inherit/cold/hot-refresh covenant + kernel BIP-340 `hot_key_fee_drain_live` witness |
| `hash_loop` | `988c6d7a...9f6fc539` | Linear-in-DAG 8-doubling `for_while` SHA-256 streaming proof + liveness (~1.4s `leanchecker`) |

## License

Licensed under either of [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt), at your option.
