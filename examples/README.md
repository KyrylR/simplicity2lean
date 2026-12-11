# Examples

End-to-end formally verified SimplicityHL business-logic contracts.

Each example compiles a real `.simf` program with `simc`, extracts Lean via
`simplicity2lean`, checks static gates (`Q1–Q7`) and C `libsimplicity` spend
witnesses, and proves both universal on-chain safety (`Policy ∨ Clash`) and
spend-path liveness directly in Lean 4 against `rust4simplicity`'s pure-`Init`
`SimplicityCore.Spec`.

## Planned corpus (activated once `rust4simplicity` completes)

| Example | Business logic exercised |
| --- | --- |
| `p2pk/` | Single BIP-340 key over `sig_all_hash` (minimal safety + liveness template) |
| `p2ms/` | 2-of-3 multisig counter + C-jet constant folding in `Q1` |
| `last_will/` | Recursive covenant + `unwrap()` (`Cmr::fail(ZERO)`) + relative timelock |

## Per-example layout

```text
examples/<name>/
├── <name>.simf       # SimplicityHL source (compiled by simc; simc is NOT in the TCB)
├── <name>.args       # Optional compile-time arguments
├── *.wit             # Spend-path witnesses for C consensus smoke checks
└── lean/
    ├── Skel.lean     # Generated: closed DAG skeleton + per-node CMR certs
    ├── Live.lean     # Generated: typed spend terms + jetSpecs_sat witness
    └── Spec.lean     # Handwritten: business policy + safety & liveness proofs
```
