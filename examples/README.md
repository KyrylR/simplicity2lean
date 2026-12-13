# Verified SimplicityHL Examples

Four SimplicityHL contracts compiled with `simc`, extracted with `simplicity2lean`, and formally verified in Lean 4 for both safety (`ElementsCertified` / `ElementsSound`) and spend-path liveness (`ElementsLive`).
Run `just verify P2PK` to check safety and liveness together against the saved program. Run `just check` for all four source audits.

## Contracts

### [`p2pk`](p2pk/p2pk.simf) — 10 DAG nodes
CMR `1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465`

Requires a verified BIP-340 signature for `alicePk` over `env.sigAllHash` in `ElementsTrace`.

### [`p2ms`](p2ms/p2ms.simf) — 150 DAG nodes
CMR `af5b897effb80a06fa19362347b7807dc0e774eaf4271d6526545965b44ddc3e`

Proves the 2-of-3 multisig counter requires verified BIP-340 signatures from at least two distinct keys among `pk1`, `pk2`, and `pk3`.

### [`last_will`](last_will/last_will.simf) — 171 DAG nodes
CMR `37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de`

Enforces one of three spend paths — inheritor after a 25,920-block BIP-68 relative locktime, cold key, or hot-key refresh covenant.
Because `recursive_covenant()` leaves output amounts unconstrained, `hot_key_fee_drain_live` proves a successful hot-key execution in the formal Elements model assigning 1 L-BTC to fees while leaving 0 sats in the covenant output.

### [`hash_loop`](hash_loop/hash_loop.simf) — 289 DAG nodes
CMR `988c6d7a1c50012028523debc8ec575ce96920c46a45f663051aa3309f6fc539`

Deterministic, zero-witness 256-iteration `for_while` SHA-256 loop.
An inductive proof handles the loop structure and pairs with a kernel-checked `SHA256.hashBytes allBytes = expectedHash` theorem, proving execution records `sha256Ctx8Finalize` returning `expectedHash` in `ElementsTrace` and deriving both `live` (empty `Witness`) and `certified` without unrolling 256 iterations.

## Regeneration

Install the matching `simc` compiler and regenerate all four programs, skeletons and live templates from the repository root (`p2pk` passes `-a p2pk.args`, `last_will` passes `-Z enums`).

```sh
cargo install simplicityhl --version 0.10.0 --locked
just extract-examples
git diff --exit-code HEAD -- 'lean/Examples/*/Skel.lean' 'lean/Examples/*/Live.lean' 'lean/Examples/*/Program.base64'
```

## Layout

- `examples/<name>/` holds verbatim SimplicityHL inputs (`.simf` and optional `.args`).
- `lean/Examples/<Name>/` holds `Program.base64`, generated `Skel.lean` / `Live.lean` and handwritten `Policy.lean` / `Spec.lean` (see [How it works](../README.md#how-it-works)).
- `lean/Examples/Common.lean` holds shared untrusted proof helpers imported only by `Spec.lean`, never by `Policy.lean`.
- `lean/Examples.lean` aggregates all four `Spec` modules for the default Lake build.
