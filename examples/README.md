# Examples

Four SimplicityHL contracts compiled with `simc`, extracted with
`simplicity2lean extract`, and verified in pure-`Init` Lean 4 against
`SimplicityCore.Spec`.

Run `just check` from the repository root to verify all four contracts.

## Verified corpus

| Example | Nodes | CMR |
| --- | ---: | --- |
| [`p2pk/`](p2pk/) | 10 | `1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465` |
| [`p2ms/`](p2ms/) | 150 | `af5b897effb80a06fa19362347b7807dc0e774eaf4271d6526545965b44ddc3e` |
| [`last_will/`](last_will/) | 171 | `37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de` |
| [`hash_loop/`](hash_loop/) | 289 | `988c6d7a1c50012028523debc8ec575ce96920c46a45f663051aa3309f6fc539` |

- **`p2pk`** — Proves every successful spend records a verified BIP-340
  signature for `alicePk` over `sig_all_hash` in `ElementsTrace`, paired with a
  kernel-checked spend witness.
- **`p2ms`** — Proves the 2-of-3 multisig counter requires at least two
  distinct verified BIP-340 calls in `ElementsTrace`, paired with a successful
  2-of-3 spend witness.
- **`last_will`** — Proves every spend takes one of three paths: inheritance
  with `inheritorPk` after a BIP-68 relative block lock of at least 25,920
  blocks, direct cold spend with `coldPk`, or hot refresh with `hotPk` and a
  2-output script covenant. Because `recursive_covenant()` checks scripts but
  leaves output amounts unconstrained, `hot_key_fee_drain_live` exhibits a
  kernel-checked BIP-340 spend putting 0 sats on output 0 and paying the entire
  1 L-BTC balance as fees.
- **`hash_loop`** — Scaling regression for a 256-iteration `for_while` SHA-256
  streaming loop (8 doublings, 15 shared DAG layers). Proved linearly over
  shared layers with `sha256Ctx8Finalize` producing `expectedHash` in
  `ElementsTrace`, plus a spend witness (~1.4s `leanchecker` replay).

## Re-extracting

Run `just extract-examples` with `simc` in `PATH`, or extract each contract
directly:

```sh
simc -a examples/p2pk/p2pk.args examples/p2pk/p2pk.simf \
  | simplicity2lean extract - --module Examples.P2PK --out-dir lean/Examples/P2PK

simc examples/p2ms/p2ms.simf \
  | simplicity2lean extract - --module Examples.P2MS --out-dir lean/Examples/P2MS

simc -Z enums examples/last_will/last_will.simf \
  | simplicity2lean extract - --module Examples.LastWill --out-dir lean/Examples/LastWill

simc examples/hash_loop/hash_loop.simf \
  | simplicity2lean extract - --module Examples.HashLoop --out-dir lean/Examples/HashLoop
```

All eight committed `Skel.lean` and `Live.lean` files are byte-identical to
fresh `simc | simplicity2lean extract` output with zero hand edits.

## Layout

Each example pairs SimplicityHL sources in `examples/<name>/` (`.simf` and
optional `.args`) with Lean modules in `lean/Examples/<Name>/`: generated
`Skel.lean` and `Live.lean`, plus handwritten `Policy.lean` and `Spec.lean`.
Keeping `Policy.lean` in its own module lets `scripts/lean-audit.sh verify`
mechanically enforce that `<Contract>.Policy` imports only trusted modules.
