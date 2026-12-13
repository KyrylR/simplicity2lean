use super::*;
use simplicity::jet::Jet;
use simplicity::node::{CoreConstructible, DisconnectConstructible, WitnessConstructible};
use simplicity::{types::Context, ConstructNode};
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

type N<'a> = Arc<ConstructNode<'a>>;

const P2PK: &str = "1JtLzfMz987l3WKtAxSudDhYOBTf5tlucUbKz5QK2LfAvMAjgMAqcUbGAgA=";
const CMR: &str = "1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465";

fn ensure_lean_lib() -> Result<()> {
    static BUILT: OnceLock<std::result::Result<(), String>> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            let status = Command::new("lake")
                .current_dir("lean")
                .args(["build", "--wfail", "Simplicity2Lean"])
                .status()
                .map_err(|e| format!("failed to run lake: {e}"))?;
            status
                .success()
                .then_some(())
                .ok_or_else(|| format!("lake build Simplicity2Lean failed: {status}"))
        })
        .clone()
        .map_err(Into::into)
}

fn check_lean(code: &str) -> Result<()> {
    if !Path::new("lean/lakefile.toml").exists() {
        return Ok(());
    }
    ensure_lean_lib()?;
    let mut child = Command::new("lake")
        .current_dir("lean")
        .args(["env", "lean", "-DwarningAsError=true", "--stdin"])
        .stdin(Stdio::piped())
        .spawn()?;
    child.stdin.take().unwrap().write_all(code.as_bytes())?;
    assert!(child.wait()?.success());
    Ok(())
}

fn check_pair(skel: &str, live: &str) -> Result<()> {
    check_lean(&format!(
        "{skel}\n{}",
        live.trim_start_matches("import Test.Skel\n")
    ))
}

fn build(f: impl for<'a> FnOnce(&Context<'a>) -> N<'a>) -> Arc<CommitNode> {
    Context::with_context(|ctx| {
        let root = f(&ctx).finalize_types().unwrap();
        decode(&STANDARD.encode(root.to_vec_without_witness())).unwrap()
    })
}

fn assert_prog(left: bool, cmr: Cmr) -> Arc<CommitNode> {
    build(|ctx| {
        let u = N::unit(ctx);
        let b = if left {
            N::assertl(&u, cmr)
        } else {
            N::assertr(cmr, &u)
        }
        .unwrap();
        N::comp(&N::witness(ctx, None), &b).unwrap()
    })
}

fn assert_refused(root: &CommitNode, reason: &str) {
    let err = extract(root, "Test").unwrap_err().to_string();
    assert!(err.contains(reason), "expected {reason:?} in {err:?}");
}

#[test]
fn elements_catalog() -> Result<()> {
    if !Path::new("lean/lakefile.toml").exists() {
        return Ok(());
    }
    let mut lean = String::from("import SimplicityCore.Spec.Jets.Elements\nopen Simplicity\n");
    let mut accepted = BTreeSet::new();
    for j in Elements::ALL {
        let name = j.to_string();
        if matches!(
            j,
            Elements::BrokenDoNotUseCheckLockDistance
                | Elements::BrokenDoNotUseCheckLockDuration
                | Elements::BrokenDoNotUseTxLockDistance
                | Elements::BrokenDoNotUseTxLockDuration
        ) {
            assert!(jet(&name).unwrap_err().to_string().contains(&name));
            continue;
        }
        let (expr, root) = (jet(&name)?, hash(j.cmr().to_byte_array()));
        let _ = writeln!(
            lean,
            "-- {name}\nexample : ElementsJet.cmr ({expr}) = {root} := by decide +kernel"
        );
        assert!(accepted.insert(expr), "duplicate jet {name}");
    }
    assert_eq!((Elements::ALL.len(), accepted.len()), (471, 467));
    check_lean(&lean)
}

#[test]
fn p2pk_canonical_cmr_and_output() -> Result<()> {
    let root = decode(P2PK)?;
    let block = decode(&format!("Program:\r\n{P2PK}\r\nCMR:\r\n{CMR}\r\n"))?;
    assert_eq!(
        (root.cmr().to_string(), block.cmr()),
        (CMR.into(), root.cmr())
    );
    let (skel, live, stats) = extract(&root, "Examples.P2PK")?;
    assert_eq!(
        stats,
        format!("cmr={CMR} nodes=10 witnesses=1 hidden_edges=0 fail_sites=0 jets=bip_0340_verify,sig_all_hash")
    );
    let expected_cmr = "def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk\n  \
        (BitVec.ofNat (nat_lit 32) (nat_lit 448545341)) (BitVec.ofNat (nat_lit 32) (nat_lit 1953423615))\n  \
        (BitVec.ofNat (nat_lit 32) (nat_lit 4122708690)) (BitVec.ofNat (nat_lit 32) (nat_lit 1505674168))\n  \
        (BitVec.ofNat (nat_lit 32) (nat_lit 2637274888)) (BitVec.ofNat (nat_lit 32) (nat_lit 2753943224))\n  \
        (BitVec.ofNat (nat_lit 32) (nat_lit 154049564)) (BitVec.ofNat (nat_lit 32) (nat_lit 1590154341))";
    assert!(skel.contains(expected_cmr) && skel.contains("wordCmr_eq_fast"));
    assert!(
        live.starts_with("import Examples.P2PK.Skel\n") && live.contains("w0 : (.word 9 : Ty).Sem")
    );
    Ok(())
}

#[test]
fn shares_shared_types_only() {
    let mut t = Final::unit();
    for _ in 0..32 {
        t = Final::product(t.clone(), t);
    }
    let mut tys = TyTable::default();
    tys.visit(&t);
    let mut out = String::new();
    tys.emit_abbrevs(&mut out);
    assert_eq!(
        (out.trim().lines().count(), tys.fmt(&t)),
        (31, ".prod a30 a30".into())
    );
}

#[test]
fn invalid_input_and_module() {
    let dup = format!("Program:\n{P2PK}\nProgram:\n{P2PK}\n");
    let bad_cmr = format!("Program:\n{P2PK}\nCMR:\n{}", "0".repeat(64));
    let only_cmr = format!("CMR:\n{CMR}\n");
    for data in [
        "",
        "!!!",
        "{\"program\":\"AA==\"}",
        "Program:\n",
        "Program:\nAA==",
        &dup,
        &bad_cmr,
        &only_cmr,
    ] {
        assert!(decode(data).is_err(), "{data}");
    }
    assert!(decode("{\"program\":\"AA==\"}")
        .unwrap_err()
        .to_string()
        .contains("not JSON"));

    let root = decode(P2PK).unwrap();
    let bad_syntax = [
        "", "A.", ".B", "A..B", "A.B-C", "8foo", "X.0", "X\nend X", "_",
    ];
    let reserved = [
        "Init.Foo",
        "Std.Foo",
        "Lean.Foo",
        "Lake.Foo",
        "SimplicityCore.Spec",
        "Simplicity2Lean.Foo",
    ];
    for m in bad_syntax.into_iter().chain(reserved) {
        assert!(extract(&root, m).is_err(), "{m}");
    }
}

#[test]
fn non_unit_arrow() {
    Context::with_context(|ctx| {
        for node in [N::injl(&N::unit(&ctx)), N::take(&N::unit(&ctx))] {
            let root = node.finalize_types_non_program().unwrap();
            assert_refused(&root, "1 ⊢ 1");
            assert!(decode(&STANDARD.encode(root.to_vec_without_witness())).is_err());
        }
    });
}

#[test]
fn disconnect() {
    let root = build(|ctx| {
        let disc = N::disconnect(&N::iden(ctx), &None).unwrap();
        N::comp(&disc, &N::unit(ctx)).unwrap()
    });
    assert_refused(&root, "disconnect");
}

#[test]
fn fail_entropy() {
    assert_refused(
        &build(|ctx| N::fail(ctx, FailEntropy::from_byte_array([1; 64]))),
        "entropy",
    );
    let (skel, live, stats) =
        extract(&build(|ctx| N::fail(ctx, FailEntropy::ZERO)), "Test").unwrap();
    assert!(skel.contains(":= .fail .zero .zero") && live.contains(":= .fail .zero .zero"));
    assert!(stats.contains("hidden_edges=0 fail_sites=1"));
}

#[test]
fn rejects_opaque_hidden_cmr() {
    for left in [true, false] {
        assert_refused(&assert_prog(left, Cmr::unit()), "opaque hidden CMR");
    }
}

#[test]
fn extracts_zero_fail_asserts() -> Result<()> {
    let fail = Cmr::fail(FailEntropy::ZERO);
    assert_eq!(
        fail.to_string(),
        "744339c859e7ff6f8d33f9afa73734e1c908684feedc8c4d0a6112d3bf361317"
    );
    for left in [true, false] {
        let (skel, live, stats) = extract(&assert_prog(left, fail), "Test")?;
        assert!(stats.contains("hidden_edges=1 fail_sites=1"));
        let exp = if left {
            ".case .unit (.fail .zero .zero)"
        } else {
            ".case (.fail .zero .zero) .unit"
        };
        assert!(skel.contains(exp) && live.contains(exp) && live.contains(".comp (B := "));
        check_pair(&skel, &live)?;
    }
    Ok(())
}

#[test]
fn ambiguous_comp_middle_type_inference() -> Result<()> {
    let cases = [
        build(|ctx| N::comp(&N::injl(&N::unit(ctx)), &N::unit(ctx)).unwrap()),
        build(|ctx| N::comp(&N::fail(ctx, FailEntropy::ZERO), &N::unit(ctx)).unwrap()),
        build(|ctx| {
            let inner = N::comp(&N::injl(&N::unit(ctx)), &N::iden(ctx)).unwrap();
            N::comp(&inner, &N::unit(ctx)).unwrap()
        }),
    ];
    for root in cases {
        let (skel, live, _) = extract(&root, "Test")?;
        assert!(live.contains(".comp (B := "), "{live}");
        check_pair(&skel, &live)?;
    }
    Ok(())
}

#[test]
fn write_outputs_rollback() -> Result<()> {
    let dir = env::temp_dir().join(format!("simplicity2lean-rollback-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let (s_out, l_out) = (dir.join("Skel.lean"), dir.join("Live.lean"));
    let temps = [
        dir.join(".Skel.lean.tmp"),
        dir.join(".Live.lean.tmp"),
        dir.join(".Skel.lean.bak"),
    ];

    write_outputs(&dir, "old skel", "old live")?;
    assert_eq!(
        (fs::read_to_string(&s_out)?, fs::read_to_string(&l_out)?),
        ("old skel".into(), "old live".into())
    );

    // Failing to commit Live.lean restores the prior Skel.lean and removes staging files.
    fs::remove_file(&l_out)?;
    fs::create_dir(&l_out)?;
    assert!(write_outputs(&dir, "new skel", "new live").is_err());
    assert_eq!(fs::read_to_string(&s_out)?, "old skel");
    assert!(l_out.is_dir() && temps.iter().all(|p| !p.exists()));

    // With no prior Skel.lean, rollback removes the newly placed Skel.lean as well.
    fs::remove_file(&s_out)?;
    assert!(write_outputs(&dir, "new skel", "new live").is_err());
    assert!(!s_out.exists() && l_out.is_dir() && temps.iter().all(|p| !p.exists()));

    // Refuses to overwrite a directory at Skel.lean before touching it.
    fs::create_dir(&s_out)?;
    assert!(write_outputs(&dir, "new skel", "new live").is_err());
    assert!(s_out.is_dir());

    fs::remove_dir_all(&dir)?;
    Ok(())
}
