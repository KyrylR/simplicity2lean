# simplicity2lean

Prove what every successful execution of a Simplicity program must do and exhibit one successful execution in the formal Elements model. The verifier derives the commitment Merkle root (CMR) from the program with `rust4simplicity`. You choose the policy.

## Start in your own repository

Install the CLI and both toolchains through Cargo and Elan. Run these commands in a project you control. Lake and Lean can execute project code during a build.

```sh
cargo install simplicity2lean --version 0.3.0 --locked
elan toolchain install leanprover/lean4:v4.31.0
elan toolchain install leanprover/lean4:v4.35.0
simplicity2lean init Contracts.OptionOffer
```

In a new project, `init` creates `lean/lakefile.toml`, `lean/lean-toolchain` and an optional `lean/Contracts/OptionOffer/Proofs/` directory. It preserves existing configuration and handwritten files. From an existing Lake root it uses that directory. Use `--dir path/to/project` to choose another root. In an existing package, check that the library for your top-level namespace and the `simplicity2lean` dependency are declared.

Given your compiled program in `offer.base64`, extract it from the repository root and enter the Lake project.

```sh
simplicity2lean extract offer.base64 --module Contracts.OptionOffer --out-dir lean/Contracts/OptionOffer
cd lean
lake update
```

In `Contracts/OptionOffer/`, keep `Program.base64`, `Skel.lean` and `Live.lean` together. Extraction replaces those three files. Both generated Lean files carry a header. You write two more files in the same directory.

- **`Policy.lean`** imports only `Simplicity2Lean.Statement` and defines `Contracts.OptionOffer.Policy`. Review the property separately from the proof.
- **`Spec.lean`** imports your policy and generated modules and proves `certified` and `live` in that namespace. Import `Simplicity2Lean.Foundation` for helpers including `wp_le`, `wp_eq` and `wp_of_forall`. The last one closes a deterministic suffix once the postcondition holds for every result and trace. See the [proof examples](examples/README.md). Demo keys and test environments live in `Examples.Common`.

Once both theorems are complete, run these commands from the Lake root.

```sh
lake build Contracts.OptionOffer.Spec
simplicity2lean prove Contracts.OptionOffer
simplicity2lean verify Contracts.OptionOffer --proof OptionOffer.ndjson
```

`prove` computes the CMR from the saved program. It resolves the project's source dependencies with Lake, builds the contract in a separate Lean 4.35 workspace and exports the combined claim. You can omit a handwritten `claim` wrapper. The exporter supports source files under the contract's top-level namespace, the toolkit and its pinned spec. Put extra proof files under that namespace. Arbitrary Lake plugins, build targets and third-party libraries are outside this layout.

The default output is the last component of the module name plus `.ndjson` in the current directory. Use `--out proofs/offer.ndjson` to choose another path. A successful export replaces the previous proof at that path. Only `verify` performs independent replay.

## Verify an example

Use a trusted checkout of [v0.3.0](https://github.com/KyrylR/simplicity2lean/tree/v0.3.0) with Rust 1.88+, Bash, Git, tar, `sha256sum` or `shasum`, Elan and `just`. The author build and original audit use Lean 4.31.0. Proof exchange uses Lean 4.35.0 for its declaration export and replay tools.

```sh
elan toolchain install "$(cat lean/lean-toolchain)"
elan toolchain install "$(cat proof/lean-toolchain)"
just verify P2PK
```

This exports `target/proofs/P2PK.ndjson` and checks it against [Alice's signature policy](lean/Examples/P2PK/Policy.lean) and the [saved program](lean/Examples/P2PK/Program.base64). The final receipt records the CMR, how it was obtained, the spec revision, the kernels and the two file digests. A cold check builds the reviewer’s definitions in a private directory and can take several minutes.

**A locally computed root identifies the supplied program’s commitment.** If you need a claim about an existing output, authenticate the intended commitment separately, for example from your wallet’s reviewed contract record. Check that the output commits to that leaf and account for other script paths or a key path. A root bundled by the proof author offers no independent confirmation. To check both the saved program and a pin, pass the pin as the second argument.

```sh
just verify P2PK 1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465
```

## Review someone else's proof

Ask the author to run `simplicity2lean prove Examples.P2PK` and send the NDJSON file. In your own checkout, use `just review P2PK /path/to/P2PK.ndjson` with your own policy and program. An optional final pin checks both. Only `prove` and the combined `just verify` run the author build.

For a standalone review, install the CLI from crates.io with Rust 1.88+ and install Lean through Elan. You also need Bash, Git, tar and either `sha256sum` or `shasum`. You can skip the repository checkout and `just`.

```sh
cargo install simplicity2lean --version 0.3.0 --locked
elan toolchain install leanprover/lean4:v4.35.0
```

Run the installed executable from a trusted directory with the proof, your reviewed policy and the program you want checked.

```sh
simplicity2lean verify Examples.P2PK --proof P2PK.ndjson \
    --policy Policy.lean --program Program.base64
```

| Reviewer input | How the verifier selects the claim |
| --- | --- |
| No commitment flags | Decode `lean/Examples/P2PK/Program.base64` with `rust4simplicity` |
| `--program FILE` | Decode that file, or read stdin with `-` |
| `--cmr HEX` alone | Use the 64 hex digits directly, without reading a program |
| Both flags | Require the decoded program to match the pin before replay |

The default policy is `lean/Examples/P2PK/Policy.lean` from the repository root or `Examples/P2PK/Policy.lean` from the Lake root. The same rule applies to the program. It must define `Examples.P2PK.Policy` and should import only `Simplicity2Lean.Statement`. Other module names map to paths the same way. The verifier fetches the pinned Git revision of `rust4simplicity`. For offline use set `SIMPLICITY_SPEC_REPO` to a trusted local clone containing that revision. It reads the committed tree, ignoring working changes.

## How it works

The reviewer constructs [`Claim H Policy`](lean/Simplicity2Lean/Statement.lean) before comparing the exported theorem. The proof must exhibit one skeleton committing to `H` and establish both properties.

- **Safety.** For every well-formed Elements environment with script CMR `H` and every typed program with CMR `H` that evaluates to success, the policy holds on the executed jet trace or there is a path to two distinct commitment heads with the same hash. Ruling out that alternative relies on collision resistance.
- **Liveness.** Some well-formed environment and typed program with that same CMR agree with the skeleton, execute successfully and satisfy the policy. This rules out a proof that relies on every execution failing.

Both claims use the pinned Elements semantics. They establish neither transaction admission nor spendability of a specific output. A policy can also omit an economic constraint. The [LastWill example](examples/README.md#last_will--171-dag-nodes) proves that its refresh covenant can succeed while the entire balance goes to fees.

## Trust boundary and audit

| What you rely on | What it determines |
| --- | --- |
| Your policy and choice of program or authenticated CMR | Which property and which commitment you asked about |
| [Statement](lean/Simplicity2Lean/Statement.lean), `Init` and the imported `SimplicityCore.Spec` definitions | What execution, the jet trace, a collision and success mean |
| [Reviewer CLI](src/proof.rs), [driver](src/verify.sh), [comparison](proof/Check.lean), [primitive list](proof/roots), pinned toolchain and local build environment | Which statement is built and checked and how the result is reported |
| [Program decoder](src/main.rs) and `rust4simplicity` in program mode | Mapping the supplied bytes to the CMR. Pin-only review skips this step |

Program mode calls `CommitNode::decode::<_, Elements>` and `.cmr()`. The [high-level adapter](https://github.com/KyrylR/rust4simplicity/blob/ffe45a6a26c2208cb86820a6706e1e4667a47f71/rust/crates/simplicity/src/lib.rs#L3-L7) reconstructs the graph and finalizes types outside the proofs for `simplicity-core`. Lean checks a commitment computed over the proved skeleton. The equality between the input bytes’ intended meaning and the Rust decoder’s result remains a separate assumption. The CMR omits witness values and the delegated right child of `disconnect`.

The [comparison](proof/Check.lean) checks the exact theorem type and the definitions behind it, including the policy, kernel primitives and permitted axiom signatures. The only permitted axioms are `propext` and `Quot.sound`. The same copied NDJSON must pass `leanchecker` and Nanoda. The two kernels ship together, so you still trust the toolchain distribution.

The author’s `simc`, extractor, generated files, proof helpers, tactics, `Spec.lean` and export script can be wrong without changing what the reviewer asks. The verifier imports no author-supplied Lean sources or `.olean` files. **Policy files are executable Lean source.** Review them locally, including imports. Use resource limits and isolation for untrusted inputs. A private build directory does not sandbox the parsers or kernels.

### Existing source audit

`just check` runs Rust tests, formatting, Clippy, the Lean 4.31 project hygiene audit and four pinned safety checks. `just check-portable` exercises the proof exchange separately. For a safety theorem without a liveness proof, `just verify Examples.P2PK.certified` derives the CMR from the saved program. The original two-argument form uses the supplied root directly.

```sh
just verify Examples.LastWill.certified \
    37050f405a0bd8397864bacfa5ea4a20584d056825c64a7eaf557982df1ee7de
```

This path trusts [the audit script](scripts/lean-audit.sh), the full `Simplicity2Lean` library, the reviewed policy, `Init`, the pinned spec and the Lean 4.31 toolchain. It checks the spec tree digest, declaration ownership, imports and theorem shape, restricts axioms to `propext` and `Quot.sound`, and replays declarations and modules. Lake builds can execute arbitrary code and `.olean` deserialization assumes well-formed files. Prefer portable review for third-party proofs. Keep any legacy `--no-build` audits of third-party objects inside isolation.

## Add an example to this toolkit

```sh
just extract MyContract examples/my_contract/my_contract.simf
cargo run --quiet --locked -- cmr lean/Examples/MyContract/Program.base64
```

The CLI reads base64 or plain-text `simc` output and checks any supplied CMR header. Extraction accepts `1 ⊢ 1` Elements programs and rejects `disconnect`, nonzero `fail` entropy, opaque hidden commitments and deprecated jets.

Extraction saves the program alongside `Skel.lean` (including the kernel-checked `skel_cmr`) and `Live.lean` (the typed witness template). Write `Policy.lean` and prove `certified` and `live` in `Spec.lean` as in the [examples](examples/README.md). Add the spec import to `lean/Examples.lean` for the default build. Run `just verify MyContract` to export and check the combined theorem.

## License

Dual-licensed under [Apache-2.0](LICENSES/Apache-2.0.txt) or [MIT](LICENSES/MIT.txt). See [LICENSE](LICENSE) for details.
