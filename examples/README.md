# Verified SimplicityHL Examples

Four SimplicityHL contracts compiled with `simc`, extracted with
`simplicity2lean`, and formally verified in Lean 4. Every example proves both
safety (`ElementsCertified` / `ElementsSound`) and spend-path liveness
(`ElementsLive`). Run `just check` from the repository root to verify them all.

| Contract | DAG nodes | Expected CMR |
| --- | ---: | --- |
| [`p2pk`](p2pk/p2pk.simf) | 10 | `1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465` |
| [`p2ms`](p2ms/p2ms.simf) | 150 | `af5b897effb80a06fa19362347b7807dc0e774eaf4271d6526545965b44ddc3e` |
| [`last_will`](last_will/last_will.simf) | 171 | `37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de` |
| [`hash_loop`](hash_loop/hash_loop.simf) | 289 | `988c6d7a1c50012028523debc8ec575ce96920c46a45f663051aa3309f6fc539` |

## What each contract proves

- **`p2pk`** — Requires a verified BIP-340 signature for `alicePk` over
  `env.sigAllHash` in `ElementsTrace`.
- **`p2ms`** — Proves the 2-of-3 multisig counter requires verified BIP-340
  signatures from at least two distinct keys among `pk1`, `pk2`, and `pk3`.
- **`last_will`** — Enforces one of three spend paths: inheritor after a
  25,920-block BIP-68 relative locktime, cold key, or hot-key refresh covenant.
  Because `recursive_covenant()` leaves output amounts unconstrained,
  `hot_key_fee_drain_live` proves a successful hot-key execution in the formal
  Elements model assigning 1 L-BTC to fees while leaving 0 sats in the covenant
  output.
- **`hash_loop`** — Deterministic, zero-witness 256-iteration `for_while`
  SHA-256 loop. An inductive proof handles the loop structure, paired with a
  separate kernel-checked `SHA256.hashBytes allBytes = expectedHash` theorem,
  proving execution records `sha256Ctx8Finalize` returning `expectedHash` in
  `ElementsTrace` (deriving both `live` with empty `Witness` and `certified`
  without unrolling 256 iterations).

## Regeneration

Install the matching `simc` compiler and regenerate all eight `Skel.lean` and
`Live.lean` files from the repository root (`p2pk` passes `-a p2pk.args`;
`last_will` passes `-Z enums`):

```sh
cargo install simplicityhl --version 0.10.0 --locked
just extract-examples
git diff --exit-code HEAD -- 'lean/Examples/*/Skel.lean' 'lean/Examples/*/Live.lean'
```

## Layout

- `examples/<name>/` — SimplicityHL inputs (`.simf` and optional `.args`).
- `lean/Examples/<Name>/` — generated `Skel.lean` / `Live.lean` and handwritten
  `Policy.lean` / `Spec.lean` (see [How it works](../README.md#how-it-works)).
- `lean/Examples/Common.lean` — shared untrusted proof helpers imported by each
  `Spec.lean` (never by `Policy.lean`).
- `lean/Examples.lean` — top-level aggregator importing all four `Spec` modules.
