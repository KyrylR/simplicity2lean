# Examples

End-to-end formally verified SimplicityHL business-logic contracts.

Each example compiles a real `.simf` program with `simc`, extracts Lean via
`simplicity2lean extract`, and proves both business-logic safety
(`ElementsCertified`, upgraded by `certified_sound` to `Policy ∨ Collision`) and
spend-path liveness (`ElementsLive`) directly in Lean 4 against
`rust4simplicity`'s pure-`Init` `SimplicityCore.Spec`.

## Planned corpus (activated once `rust4simplicity` completes)

| Example | Business logic exercised |
| --- | --- |
| `p2pk/` | Single BIP-340 key over `sig_all_hash` (minimal safety + liveness template) |
| `p2ms/` | 2-of-3 multisig counter |
| `last_will/` | Recursive covenant + `unwrap()` (`Cmr::fail(ZERO)`) + relative timelock (including its hot-key fee-drain edge case) |
| `hash_loop/` | DAG-sharing / CMR-certificate scaling regression |

## Per-example layout

Inputs live in `examples/<name>/`, and Lean modules live in one Lake package
under `lean/Examples/<Name>/` so policy isolation is enforced mechanically:

```text
examples/<name>/
├── <name>.simf               # SimplicityHL source (compiled by simc; simc is NOT in the TCB)
└── <name>.args               # Optional compile-time arguments

lean/Examples/<Name>/
├── Skel.lean                 # Generated: closed DAG skeleton + demand-driven CMR certs
├── Live.lean                 # Generated: unpruned typed spend term template
├── Policy.lean               # Handwritten: trusted business policy (never imports Skel/Spec)
└── Spec.lean                 # Handwritten: ElementsCertified + ElementsLive proofs
```
