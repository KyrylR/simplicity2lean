# simplicity2lean

Translation-validation extractor and static analyzer for
[Simplicity](https://simplicity-lang.org/) / SimplicityHL contracts, targeting
Lean 4 against [`rust4simplicity`](https://github.com/KyrylR/rust4simplicity)'s
pure-`Init` Simplicity specification.

## Idea

Compile SimplicityHL (`simc`) as usual, then extract the compiled Simplicity
DAG into Lean 4 and verify business-logic safety (`Policy ∨ Clash`) and
spend-path liveness directly against `rust4simplicity`'s `SimplicityCore.Spec`
with a kernel-checked CMR certificate.

This applies Track B's translation-validation philosophy to smart contracts:
**SimplicityHL (`simc`) and `simplicity2lean` stay completely outside the TCB**
— no formalization of SimplicityHL is required.

## Layout

| Path | Contents |
| --- | --- |
| `src/` | Rust CLI (`simplicity2lean`: `check`, `extract`, `verify`) and report types |
| `lean/` | Pure-`Init` Lean 4 contract kernel (`Simplicity2Lean`, zero Mathlib/Aeneas/Hax) |
| `examples/` | Formally verified SimplicityHL business-logic contracts |
| `scripts/lean-audit.sh` | Kernel axiom audit, orphan-module check, and source lint |
| `justfile` | Local and CI verification entrypoints |

## Status

Initial repository skeleton. Waiting on
[`rust4simplicity`](https://github.com/KyrylR/rust4simplicity) to finish its
pure-`Init` spec package, Elements jets, and codec before wiring extraction,
`Skel`/`Wp`/`Bridge`, static-analysis queries (`Q1–Q7`), and verified examples.

## Usage

```sh
just check   # cargo fmt, build, test, clippy + lake build --wfail + Lean kernel audit
```

## License

Licensed under either of [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt), at your option.
