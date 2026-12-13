# simplicity2lean

Extract Simplicity programs into Lean 4 and prove what every successful spend
must enforce. You can also construct a witness demonstrating a successful spend.

The proofs run against the formal Elements semantics from `rust4simplicity`.

## Prerequisites and usage

Requires Rust 1.88+, `just`, and `elan` (for Lean 4). Install `simc` only when
compiling SimplicityHL contracts or regenerating example files.

The crates.io package (`simplicity2lean`) ships only the Rust extractor CLI
(`simplicity2lean extract`). Running the Lean 4 proofs, `scripts/lean-audit.sh`,
and `just check` requires a checkout of this repository.

```sh
# Install the Rust extractor CLI
cargo install simplicity2lean --locked

# Extract Skel.lean and Live.lean from plain-text simc output or raw base64
simc contract.simf | simplicity2lean extract - --module MyContract --out-dir lean/MyContract

# Run the full repository check (Rust tests, hygiene audit, all verified examples)
just check

# Verify a single safety certificate against a 64-hex commitment Merkle root (CMR)
just verify Examples.LastWill.certified 37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de
```

## How it works

Each verified contract uses four files (plus optional shared proof helpers such
as `lean/Examples/Common.lean`):

| File | Role |
|---|---|
| `Skel.lean` | Generated closed commitment DAG (`skel`, canonical `cmr`, and kernel-checked `skel_cmr`) |
| `Live.lean` | Generated unpruned typed spend template (`Witness`, `prog`, `prog_agree`) |
| `Policy.lean` | Hand-authored isolated spec defining `Policy : ElementsEnv → ElementsTrace → Prop` |
| `Spec.lean` | Hand-authored safety proof (`ElementsCertified`) and optional spend-path liveness (`ElementsLive`) |

## Soundness guarantee

- **Safety.** `ElementsCertified H skel Policy` proves `skel` commits to CMR `H`
  and every successful execution agreeing with `skel` on a well-formed
  `ElementsEnv` (`env.WF`, `env.scriptCmr = H`) satisfies `Policy`.
- **Liveness.** `ElementsLive H skel prog` exhibits one well-formed environment
  committing to `H` and one witness on which `prog` succeeds and agrees with `skel`.
- **Verification scope.** `just verify` mechanically checks one safety theorem's
  signature, canonical CMR binding, and `Policy` import isolation. `just check`
  also builds and replays each example's `Spec.lean` (including its `live`
  theorem) through the Lean kernel and `leanchecker`.

For **any** `1 ⊢ 1` Simplicity program `t` with CMR `H` that evaluates to
`some ()` in the formal Elements semantics on a well-formed `ElementsEnv`
(`env.WF`, `env.scriptCmr = H`), `elements_certified_sound` upgrades
`ElementsCertified` to universal soundness—either the executed jet trace
satisfies `Policy`, or `t` exhibits unequal commitment heads with the same
SHA-256 hash against `skel`:

```lean
Policy env (evalTrace ElementsJet.jetSem env t () [])
  ∨ Collision ElementsJet.jetRoot skel t
```

## Verified examples

Four verified SimplicityHL contracts live in [`examples/`](examples/README.md)
with full 64-hex CMRs, node counts, and regeneration commands (`p2pk`, `p2ms`,
`last_will`, and `hash_loop`). In `last_will`, `hot_key_fee_drain_live` proves
a concrete witness where the hot key satisfies the refresh covenant while
draining the entire 1 L-BTC balance into the fee output.

## Trust boundary

- **Outside the TCB:** `simc`, the `simplicity2lean` extractor CLI, generated
  `Skel.lean` / `Live.lean`, and handwritten contract proofs (`Spec.lean` and
  shared helpers such as `lean/Examples/Common.lean`).
- **Inside the TCB:** the Lean 4 toolchain (`lean`, `lake`, `leanchecker`, and
  the elaborator for trusted modules), `scripts/lean-audit.sh`, `Init`,
  `SimplicityCore.Spec`, `Simplicity2Lean` (`lean/Simplicity2Lean/`), and the
  reviewed `Policy.lean`.

### Reviewing untrusted proofs

Lake builds execute arbitrary build-time code (`#eval`, macros), and loading
`.olean` files assumes well-formed binaries. To audit untrusted proofs:

1. Build the contract in an isolated sandbox with this repository, scripts,
   toolchain, and kernel read-only.
2. Copy only the untrusted `.olean` files (preserving module paths, including
   helpers like `Examples/Common.olean`, and excluding `Policy.olean`,
   `.olean.server`, `.olean.private`, and `.ir`) into `lean/.lake/build/lib/lean/`
   of a clean workspace holding your reviewed `Policy.lean`.
3. Run `./scripts/lean-audit.sh verify --no-build lean <Thm> <cmr-hex>`.
   (`--no-build` skips building untrusted modules while still rebuilding trusted
   roots and `Policy.lean` from source.)

`scripts/lean-audit.sh` then enforces three layers:

- **Trusted sources & hygiene:** verifies the on-disk `simplicity-spec` tree
  against its pinned SHA-256 (no `git`), disables Lake's artifact cache
  (`LAKE_ARTIFACT_CACHE=false`), cleanly rebuilds `SimplicityCore.Spec`,
  `Simplicity2Lean`, and `<Contract>.Policy`, and rejects symlinks,
  non-canonical paths, extra `.olean`/`.ir` files, module-system flags, and
  duplicate declarations involving untrusted modules.
- **Declaration & contract checks:** permits only `Init`'s `propext`,
  `Classical.choice`, and `Quot.sound` axioms; forbids `unsafe`, `opaque`, and
  `partial` defs (except `_unsafe_rec` for safe parents); and in `verify` mode
  checks that `<Thm>` is monomorphic, binds `ElementsCertified` to the literal
  64-hex CMR, and uses a `<Contract>.Policy` importing only trusted modules.
- **Canonical replay:** canonicalizes untrusted primitives and enum tags,
  reconstructs untrusted ASTs (normalizing `MData`) to verify cached
  `hash`/`data` words, replays untrusted declarations in the C++ Lean kernel
  with `Expr.equal` checks, and replays every non-`Init` module in `leanchecker`.

## License

Dual-licensed under [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt).
