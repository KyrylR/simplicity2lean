# simplicity2lean

Minimal Lean 4 translation-validation extractor and contract-verification
toolkit for [Simplicity](https://simplicity-lang.org/) / SimplicityHL contracts,
backed by [`rust4simplicity`](https://github.com/KyrylR/rust4simplicity)'s
pure-`Init` `SimplicityCore.Spec`.

## Idea

Compile SimplicityHL (`simc`) as usual, extract the compiled Simplicity DAG
into Lean 4, and prove business-logic safety (`Certified`) and spend-path
liveness (`Live`) directly against `rust4simplicity`'s `SimplicityCore.Spec`
with a kernel-checked CMR certificate. A single generic kernel theorem
(`certified_sound`) upgrades `Certified` to universal on-chain soundness
(`Policy ∨ Collision`).

This applies Track B's translation-validation philosophy to smart contracts:
**SimplicityHL (`simc`) and `simplicity2lean` stay completely outside the TCB**
— no formalization of SimplicityHL is required.

## Layout

| Path | Contents |
| --- | --- |
| `src/` | Minimal Rust CLI (`simplicity2lean extract`) |
| `lean/` | Pure-`Init` Lean 4 contract kernel (`Simplicity2Lean`, zero Mathlib/Aeneas/Hax) |
| `examples/` | Formally verified SimplicityHL contract inputs (`.simf` / `.args`) |
| `scripts/lean-audit.sh` | Data-mode Lean kernel hygiene audit + `leanchecker` replay |
| `justfile` | Local and CI verification entrypoints |

## Status

Initial repository skeleton. Waiting on
[`rust4simplicity`](https://github.com/KyrylR/rust4simplicity) to complete its
standalone pure-`Init` spec package and Elements jets before wiring `extract`,
`Skel`/`Agree`/`Wp`/`Bridge`/`Certified`, and the verified example contracts.

## Usage

```sh
just check   # cargo fmt, build, test, clippy + two-phase Lean build, data-mode audit, leanchecker
```

## License

Licensed under either of [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt), at your option.
