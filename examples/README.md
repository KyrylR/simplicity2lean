# Examples

End-to-end formally verified SimplicityHL contracts compiled with `simc`,
extracted with `simplicity2lean extract`, and verified in pure-`Init` Lean 4
against `rust4simplicity`'s `SimplicityCore.Spec`.

## Verified corpus

| Example | Nodes | CMR | Business logic and proofs |
| --- | ---: | --- | --- |
| [`p2pk/`](p2pk/) | 10 | `1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465` | Single BIP-340 key (`alicePk`) over `sig_all_hash` verified in `ElementsTrace` + kernel-checked spend witness |
| [`p2ms/`](p2ms/) | 150 | `af5b897effb80a06fa19362347b7807dc0e774eaf4271d6526545965b44ddc3e` | 2-of-3 multisig counter proving two distinct verified BIP-340 calls in `ElementsTrace` + 2-of-3 spend witness |
| [`last_will/`](last_will/) | 171 | `37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de` | Inherit (BIP-68 block timelock ≥ 25,920 + `inheritorPk`), cold (`coldPk`), and hot refresh (`hotPk` + 2-output script covenant). Includes `hot_key_fee_drain_live`, a kernel-checked BIP-340 witness burning 1 L-BTC as fee while leaving 0 sats on output 0 (`recursive_covenant()` never checks output amounts). |
| [`hash_loop/`](hash_loop/) | 289 | `988c6d7a1c50012028523debc8ec575ce96920c46a45f663051aa3309f6fc539` | Scaling regression: 256-iteration `for_while` SHA-256 streaming loop proved linearly across 15 shared DAG layers (`WpLayer` + `EvalLayer`), binding `sha256Ctx8Finalize` in `ElementsTrace` (~1.4s `leanchecker` replay) |

## Re-extracting from SimplicityHL

Run `just extract-examples` (requires `simc` in `PATH`), or invoke individually:

```sh
simc -a examples/p2pk/p2pk.args examples/p2pk/p2pk.simf | simplicity2lean extract - --module Examples.P2PK --out-dir lean/Examples/P2PK
simc examples/p2ms/p2ms.simf | simplicity2lean extract - --module Examples.P2MS --out-dir lean/Examples/P2MS
simc -Z enums examples/last_will/last_will.simf | simplicity2lean extract - --module Examples.LastWill --out-dir lean/Examples/LastWill
simc examples/hash_loop/hash_loop.simf | simplicity2lean extract - --module Examples.HashLoop --out-dir lean/Examples/HashLoop
```

All eight committed `Skel.lean` / `Live.lean` files are byte-identical to fresh
`simc | simplicity2lean extract` output with zero hand-edits.

## Per-example layout

Inputs live in `examples/<name>/`, and Lean modules live in one Lake package
under `lean/Examples/<Name>/` so policy isolation is enforced mechanically by
`scripts/lean-audit.sh`:

```text
examples/<name>/
├── <name>.simf               # SimplicityHL source (compiled by simc; outside the TCB)
└── <name>.args               # Optional compile-time arguments

lean/Examples/<Name>/
├── Skel.lean                 # Generated: closed DAG skeleton + demand-driven CMR certs
├── Live.lean                 # Generated: unpruned typed spend term template
├── Policy.lean               # Handwritten: trusted policy (ElementsEnv → ElementsTrace → Prop)
└── Spec.lean                 # Handwritten: ElementsCertified + sound + ElementsLive proofs
```
