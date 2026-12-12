#![forbid(unsafe_code)]

use simplicity::base64::{engine::general_purpose::STANDARD, Engine};
use simplicity::dag::{DagLike, InternalSharing};
use simplicity::types::{CompleteBound, Final};
use simplicity::{jet::Elements, node::Inner::*, BitIter, Cmr, CommitNode, FailEntropy, Ihr, Tmr};
use std::collections::{BTreeSet, HashMap};
use std::{env, fs, io, path::Path};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const USAGE: &str = "Usage: simplicity2lean extract <input> --module <ModulePrefix> --out-dir <dir>
Read raw base64 or simc output from a file or - for stdin. Write Skel.lean and Live.lean.";

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let strs: Vec<_> = args.iter().map(|s| s.to_str()).collect();
    match strs[..] {
        [] | [Some("--help" | "-h")] => println!("{USAGE}"),
        [Some("--version" | "-V")] => println!("simplicity2lean {}", env!("CARGO_PKG_VERSION")),
        [Some("extract"), _, Some("--module"), Some(module), Some("--out-dir"), _]
            if !args[5].is_empty() =>
        {
            let data = if args[1] == "-" {
                io::read_to_string(io::stdin())?
            } else {
                fs::read_to_string(&args[1])?
            };
            let (skel, live, stats) = extract(decode(&data)?.as_ref(), module)?;
            let dir = Path::new(&args[5]);
            fs::create_dir_all(dir)?;
            let (skel_out, live_out) = (dir.join("Skel.lean"), dir.join("Live.lean"));
            if skel_out.is_dir() || live_out.is_dir() {
                return Err("Skel.lean or Live.lean target is a directory".into());
            }
            let (skel_tmp, live_tmp, skel_bak) = (
                dir.join(".Skel.lean.tmp"),
                dir.join(".Live.lean.tmp"),
                dir.join(".Skel.lean.bak"),
            );
            let write = || -> Result<()> {
                fs::write(&skel_tmp, &skel)?;
                fs::write(&live_tmp, &live)?;
                let had_skel = skel_out.exists();
                if had_skel {
                    fs::rename(&skel_out, &skel_bak)?;
                }
                let res = fs::rename(&skel_tmp, &skel_out)
                    .and_then(|()| fs::rename(&live_tmp, &live_out));
                if let Err(e) = res {
                    let _ = fs::remove_file(&skel_out);
                    if had_skel {
                        let _ = fs::rename(&skel_bak, &skel_out);
                    }
                    return Err(e.into());
                }
                let _ = fs::remove_file(&skel_bak);
                Ok(())
            };
            if let Err(e) = write() {
                let _ = fs::remove_file(&skel_tmp);
                let _ = fs::remove_file(&live_tmp);
                return Err(e);
            }
            eprintln!("{stats}");
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}

fn decode(data: &str) -> Result<std::sync::Arc<CommitNode>> {
    let lines: Vec<_> = data.lines().map(str::trim).collect();
    let progs: Vec<_> = lines
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == "Program:")
        .map(|(i, _)| i)
        .collect();
    let cmrs: Vec<_> = lines
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == "CMR:")
        .map(|(i, _)| i)
        .collect();
    if progs.len() > 1 {
        return Err("multiple Program: blocks".into());
    }
    if cmrs.len() > 1 {
        return Err("multiple CMR: blocks".into());
    }
    let b64 = match progs.first() {
        Some(&i) => lines
            .get(i + 1)
            .copied()
            .filter(|s| !s.is_empty())
            .ok_or("missing base64 payload after Program:")?,
        None => {
            if !cmrs.is_empty() {
                return Err("CMR: without Program:".into());
            }
            data.trim()
        }
    };
    let bytes = STANDARD.decode(b64).map_err(|e| format!("base64: {e}"))?;
    let root = CommitNode::decode::<_, Elements>(BitIter::from(bytes))
        .map_err(|e| format!("cannot decode a 1 ⊢ 1 Elements program: {e}"))?;
    if let Some(&i) = cmrs.first() {
        let expected = lines
            .get(i + 1)
            .copied()
            .filter(|s| !s.is_empty())
            .ok_or("missing CMR value after CMR:")?;
        let actual = root.cmr().to_string();
        if !actual.eq_ignore_ascii_case(expected) {
            return Err(format!("CMR mismatch: expected {expected}, decoded {actual}").into());
        }
    }
    Ok(root)
}

fn capitalized(s: &str) -> String {
    s[..1].to_ascii_uppercase() + &s[1..]
}

fn jet(name: &str) -> Result<String> {
    let mut parts = name.split('_');
    let family = parts.next().unwrap();
    let op = family.to_owned() + &parts.map(capitalized).collect::<String>();
    let core = match family {
        "broken" => return Err(format!("deprecated jet {name}").into()),
        "div" if name == "div_mod_128_64" => ".scalar .divMod128_64".into(),
        "parse" => format!(".scalar .{op}"),
        "sha" if name.starts_with("sha_256_ctx_8_add_") && !name.contains("buffer") => {
            format!(".sha256Ctx8Add .b{}", name.rsplit('_').next().unwrap())
        }
        "sha" | "verify" | "tapdata" => format!(".{op}"),
        "eq" if name == "eq_256" => ".eq256".into(),
        "fe" | "scalar" => format!(".secp .{op}"),
        "ge" | "gej" | "decompress" | "scale" | "generate" | "swu" | "hash" | "linear"
        | "point" | "bip" => format!(".curve .{op}"),
        "check" if name == "check_sig_verify" => format!(".curve .{op}"),
        _ => {
            let Some(i) = name.find(|c: char| c.is_ascii_digit()) else {
                return Ok(format!(".{op}"));
            };
            let width = &name[i..];
            let op = op.trim_end_matches(|c: char| c.is_ascii_digit());
            match family {
                _ if width.contains('_') => format!(".window (.{op} .w{width})"),
                "left" | "right" => format!(".shift .{op} .w{width}"),
                _ => format!(".scalar (.{op} .w{width})"),
            }
        }
    };
    Ok(format!(".core ({core})"))
}

// Keep shared type trees shared, even for products of zero-width types.
fn ty(t: &Final, types: &mut HashMap<Tmr, String>, out: &mut String) -> String {
    if let Some(n) = t.as_word() {
        return format!("(.word {n})");
    }
    if let Some(name) = types.get(&t.tmr()) {
        return name.clone();
    }
    let (op, l, r) = match t.bound() {
        CompleteBound::Unit => return ".unit".into(),
        CompleteBound::Sum(a, b) => ("sum", a, b),
        CompleteBound::Product(a, b) => ("prod", a, b),
    };
    let (a, b) = (ty(l, types, out), ty(r, types, out));
    let name = format!("a{}", types.len());
    *out += &format!("private abbrev {name} : Ty := .{op} {a} {b}\n");
    types.insert(t.tmr(), name.clone());
    name
}

fn hash(h: [u8; 32]) -> String {
    let mut s = "Simplicity.Hash256.mk".to_owned();
    for (i, &bytes) in h.as_chunks::<4>().0.iter().enumerate() {
        let w = u32::from_be_bytes(bytes);
        s.push_str(if i % 2 == 0 { "\n  " } else { " " });
        s += &format!("(BitVec.ofNat (nat_lit 32) (nat_lit {w}))");
    }
    s
}

fn step(via: String) -> String {
    match via.as_str() {
        "" => "by decide +kernel".into(),
        _ => format!("({via}).trans (by decide +kernel)"),
    }
}

#[derive(Default)]
struct Words {
    pieces: HashMap<String, (usize, Cmr)>,
    ihrs: BTreeSet<usize>,
    types: usize,
}

impl Words {
    // Equal-length binary strings retain leading zeroes and uniquely encode (n, w).
    fn scribe(&mut self, bits: &str, out: &mut String) -> (usize, Cmr) {
        if let Some(&hit) = self.pieces.get(bits) {
            return hit;
        }
        let n = bits.len().ilog2() as usize;
        let (h, via, ty_via) = if n == 0 {
            let inj = if bits == "0" { Cmr::injl } else { Cmr::injr };
            (inj(Cmr::unit()), String::new(), String::new())
        } else {
            let (l, r) = bits.split_at(bits.len() / 2);
            let (a, x) = self.scribe(l, out);
            let (b, y) = self.scribe(r, out);
            let k = n - 1;
            let via = format!("congr (congrArg Merkle.cmrPair s{a}) s{b}");
            let ty = format!("congr (congrArg Merkle.tmrProd ty{k}) ty{k}");
            (Cmr::pair(x, y), via, ty)
        };
        if self.types == n {
            let t = hash(Tmr::TWO_TWO_N[n].to_byte_array());
            let proof = step(ty_via);
            *out +=
                &format!("private theorem ty{n} : Merkle.typeRoot (.word {n}) = {t} := {proof}\n");
            self.types += 1;
        }
        let i = self.pieces.len();
        let digest = hash(h.to_byte_array());
        let proof = step(via);
        *out += &format!(
            "private theorem s{i} : Merkle.scribeWordCmr {n} 0b{bits} = {digest} := {proof}\n"
        );
        self.pieces.insert(bits.to_owned(), (i, h));
        (i, h)
    }

    fn word(&mut self, w: &simplicity::Word, node: &CommitNode, out: &mut String) -> String {
        let bits: String = w.iter().map(|b| if b { '1' } else { '0' }).collect();
        let (i, h) = self.scribe(&bits, out);
        if self.ihrs.insert(i) {
            let n = w.n();
            let mid = simplicity::hashes::sha256::Midstate::hash_tag(b"Simplicity\x1fIdentity")
                .update_2x32_unoptimized(&[0; 32], h.as_byte_array());
            let (m, ihr) = (
                hash(mid.to_parts().0),
                hash(Ihr::from_imr(h.into(), node.arrow()).to_byte_array()),
            );
            *out += &format!("private theorem mid{i} : SHA256.compressHalf Merkle.identityIv (Merkle.scribeWordCmr {n} {w}) = {m} :=
  (congrArg (SHA256.compressHalf Merkle.identityIv) s{i}).trans (by decide +kernel)
private theorem ihr{i} : Merkle.ihrFinalize (Merkle.scribeWordCmr {n} {w}) (Merkle.typeRoot .unit) (Merkle.typeRoot (.word {n})) = {ihr} :=
  (congr (congrArg (fun x => SHA256.compress2x32 x Merkle.tmrUnit) mid{i}) ty{n}).trans (by decide +kernel)\n");
        }
        format!("congrArg (Merkle.cmrJet {}) ihr{i}", w.len())
    }
}

fn extract(root: &CommitNode, module: &str) -> Result<(String, String, String)> {
    if !module.split('.').all(|s| {
        s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && s != "_"
            && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    }) || matches!(
        module.split('.').next(),
        Some("Init" | "Std" | "Lean" | "Lake" | "SimplicityCore" | "Simplicity2Lean")
    ) {
        return Err("invalid Lean module name".into());
    }
    if !root.arrow().source.is_unit() || !root.arrow().target.is_unit() {
        return Err("root arrow must be 1 ⊢ 1".into());
    }
    let quoted = format!("«{module}»");
    let ns = module.split_once('.').map_or(quoted.as_str(), |_| module);
    let header = format!("open Simplicity\nnamespace {ns}\n\n");
    let mut skel = format!("import Simplicity2Lean.Elements\n{header}");
    let mut live = format!("import {module}.Skel\n{header}");
    let mut fields = String::from("structure Witness where\n");
    let (mut types, mut terms) = (HashMap::new(), String::new());
    let (mut words, mut jets) = (Words::default(), BTreeSet::new());
    let (mut nodes, mut witnesses, mut hidden, mut fails) = (0, 0, 0, 0);
    let fail = Cmr::fail(FailEntropy::ZERO);
    for item in root.post_order_iter::<InternalSharing>() {
        let (i, node) = (item.index, item.node);
        nodes += 1;
        let src = ty(&node.arrow().source, &mut types, &mut live);
        let tgt = ty(&node.arrow().target, &mut types, &mut live);
        let mut children = vec![item.left_index, item.right_index];
        children.retain(Option::is_some);
        let (mut via, mut extra, mut field) = (String::new(), String::new(), String::new());
        let op = match node.inner() {
            Iden | Unit | InjL(_) | InjR(_) | Take(_) | Drop(_) | Pair(..) | Comp(..)
            | Case(..) => node.inner().to_string(),
            Disconnect(..) => return Err("unsupported disconnect".into()),
            AssertL(_, h) | AssertR(h, _) => {
                if *h != fail {
                    return Err(format!("opaque hidden CMR {h}").into());
                }
                if hidden == 0 {
                    let h = hash(fail.to_byte_array());
                    skel += &format!("private theorem zeroFail : Merkle.cmrFail .zero .zero = {h} := by decide +kernel\n");
                }
                children.insert(usize::from(matches!(node.inner(), AssertL(..))), None);
                hidden += 1;
                fails += 1;
                "case".into()
            }
            Fail(e) if *e != FailEntropy::ZERO => return Err("non-zero fail entropy".into()),
            Fail(_) => {
                fails += 1;
                extra = " .zero .zero".into();
                "fail".into()
            }
            Witness(_) => {
                fields += &format!("  w{witnesses} : ({tgt} : Ty).Sem\n");
                field = format!(" w.w{witnesses}");
                witnesses += 1;
                "witness".into()
            }
            Jet(j) => {
                let name = j.to_string();
                extra = format!(" ({})", jet(&name)?);
                jets.insert(name);
                "jet".into()
            }
            Word(w) => {
                extra = format!(" {} {w}", w.n());
                via = words.word(w, node, &mut skel);
                "word".into()
            }
        };
        let mut agree = format!(".{op}");
        let mut sk = format!("{agree}{extra}");
        let mut term = format!("{sk}{field}");
        let uses_w = !field.is_empty() || !children.is_empty();
        let binder = if uses_w { "w" } else { "_w" };
        for child in children {
            let cert = if let Some(c) = child {
                sk += &format!(" n{c}");
                term += &format!(" (t{c} w)");
                agree += &format!(" (agree_t{c} w)");
                format!("cmr_n{c}")
            } else {
                sk += " (.fail .zero .zero)";
                term += " (.fail .zero .zero)";
                agree += " .fail";
                "zeroFail".into()
            };
            via = if via.is_empty() {
                format!("congrArg Merkle.cmr{} {cert}", capitalized(&op))
            } else {
                format!("congr ({via}) {cert}")
            };
        }
        let h = hash(node.cmr().to_byte_array());
        let proof = step(via);
        skel += &format!(
            "\ndef n{i} : Simplicity2Lean.Skel Simplicity.ElementsJet := {sk}
theorem cmr_n{i} : n{i}.cmr Simplicity.ElementsJet.jetRoot = {h} := {proof}\n"
        );
        terms += &format!("\nprivate def t{i} ({binder} : Witness) : Simplicity.Term Simplicity.ElementsJet {src} {tgt} := {term}
private theorem agree_t{i} (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n{i} (t{i} w) := {agree}\n");
    }
    let r = nodes - 1;
    let cmr = hash(root.cmr().to_byte_array());
    let skel = format!(
        "{skel}\ndef cmr : Simplicity.Hash256 := {cmr}
def skel : Simplicity2Lean.Skel Simplicity.ElementsJet := n{r}
theorem skel_cmr : skel.cmr Simplicity.ElementsJet.jetRoot = cmr := cmr_n{r}\n\nend {ns}\n"
    );
    let live = format!("{live}{fields}{terms}\ndef prog (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := t{r} w
theorem prog_agree (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot skel (prog w) := agree_t{r} w\n\nend {ns}\n");
    let jets = jets.into_iter().collect::<Vec<_>>().join(",");
    let stats = format!("cmr={} nodes={nodes} witnesses={witnesses} hidden_edges={hidden} fail_sites={fails} jets={jets}",root.cmr());
    Ok((skel, live, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::jet::Jet;
    use simplicity::node::{CoreConstructible, DisconnectConstructible, WitnessConstructible};
    use simplicity::{types::Context, ConstructNode};
    use std::io::Write;
    use std::process::{Command, Stdio};
    use std::sync::Arc;

    type N<'a> = Arc<ConstructNode<'a>>;
    const P2PK: &str = "1JtLzfMz987l3WKtAxSudDhYOBTf5tlucUbKz5QK2LfAvMAjgMAqcUbGAgA=";
    const CMR: &str = "1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465";

    #[test]
    fn elements_catalog() -> Result<()> {
        if !Path::new("lean/lakefile.toml").exists() {
            return Ok(());
        }
        // Let the pinned Lean spec check the syntax and meaning of every constructor.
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
            let expr = jet(&name)?;
            let root = hash(j.cmr().to_byte_array());
            lean += &format!(
                "-- {name}\nexample : ElementsJet.cmr ({expr}) = {root} := by decide +kernel\n"
            );
            assert!(accepted.insert(expr), "duplicate jet {name}");
        }
        assert_eq!(Elements::ALL.len(), 471);
        assert_eq!(accepted.len(), 467);
        assert!(Command::new("lake")
            .current_dir("lean")
            .args(["build", "--wfail", "SimplicityCore.Spec.Jets.Elements"])
            .status()?
            .success());
        let mut child = Command::new("lake")
            .current_dir("lean")
            .args(["env", "lean", "-DwarningAsError=true", "--stdin"])
            .stdin(Stdio::piped())
            .spawn()?;
        child.stdin.take().unwrap().write_all(lean.as_bytes())?;
        assert!(child.wait()?.success());
        Ok(())
    }

    #[test]
    fn p2pk() -> Result<()> {
        let root = decode(P2PK)?;
        let block = decode(&format!("Program:\r\n{P2PK}\r\nCMR:\r\n{CMR}\r\n"))?;
        assert_eq!(root.cmr().to_string(), CMR);
        assert_eq!(block.cmr(), root.cmr());
        let (skel, live, stats) = extract(&root, "Examples.P2PK")?;
        assert_eq!(stats,format!("cmr={CMR} nodes=10 witnesses=1 hidden_edges=0 fail_sites=0 jets=bip_0340_verify,sig_all_hash"));
        assert!(skel.contains("def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk\n  (BitVec.ofNat (nat_lit 32) (nat_lit 448545341))"));
        assert_eq!(skel.matches(" : Merkle.scribeWordCmr 8 ").count(), 1);
        assert!(live.starts_with("import Examples.P2PK.Skel\n"));
        assert!(live.contains("w0 : ((.word 9) : Ty).Sem"));
        Ok(())
    }

    #[test]
    fn shares_type_and_subword_proofs() {
        let mut types = HashMap::new();
        let mut text = String::new();
        let mut t = Final::unit();
        for _ in 0..32 {
            t = Final::product(t.clone(), t);
        }
        assert_eq!(ty(&t, &mut types, &mut text), "a31");
        assert_eq!(text.lines().count(), 32);

        let mut words = Words::default();
        let mut out = String::new();
        words.scribe("00000000", &mut out);
        assert_eq!(words.pieces.len(), 4);
        words.scribe("00000001", &mut out);
        assert_eq!(words.pieces.len(), 8);
        let len = out.len();
        words.scribe("0001", &mut out);
        assert_eq!(len, out.len());
        assert_eq!(out.matches(" : Merkle.typeRoot ").count(), 4);
    }

    #[test]
    fn invalid_input_and_module() {
        for data in [
            "",
            "!!!",
            "Program:\n",
            "Program:\nAA==",
            &format!("Program:\n{P2PK}\nProgram:\n{P2PK}\n"),
            &format!("Program:\n{P2PK}\nCMR:\n{}", "0".repeat(64)),
            &format!("CMR:\n{CMR}\n"),
        ] {
            assert!(decode(data).is_err(), "{data}");
        }
        let root = decode(P2PK).unwrap();
        for module in [
            "",
            "A.",
            ".B",
            "A..B",
            "A.B-C",
            "8foo",
            "X.0",
            "X\nend X",
            "_",
            "Simplicity2Lean.Foo",
            "SimplicityCore.Spec",
            "Init.Foo",
        ] {
            assert!(extract(&root, module).is_err(), "{module}");
        }
    }

    fn roundtrip(node: N<'_>) -> Arc<CommitNode> {
        let root = node.finalize_types().unwrap();
        decode(&STANDARD.encode(root.to_vec_without_witness())).unwrap()
    }

    fn assert_refused(root: &CommitNode, reason: &str) {
        let err = extract(root, "Test").unwrap_err().to_string();
        assert!(err.contains(reason), "expected {reason:?} in {err:?}");
    }

    #[test]
    fn non_unit_arrow() {
        Context::with_context(|ctx| {
            for node in [N::injl(&N::unit(&ctx)), N::take(&N::unit(&ctx))] {
                let root = node.finalize_types_non_program().unwrap();
                assert_refused(&root, "1 ⊢ 1");
                // CommitNode::decode already unifies both ends with unit.
                assert!(decode(&STANDARD.encode(root.to_vec_without_witness())).is_err());
            }
        });
    }

    #[test]
    fn disconnect() {
        Context::with_context(|ctx| {
            let disc = N::disconnect(&N::iden(&ctx), &None).unwrap();
            assert_refused(
                &roundtrip(N::comp(&disc, &N::unit(&ctx)).unwrap()),
                "disconnect",
            );
        });
    }

    #[test]
    fn fail_entropy() {
        Context::with_context(|ctx| {
            let bad = roundtrip(N::fail(&ctx, FailEntropy::from_byte_array([1; 64])));
            assert_refused(&bad, "entropy");
            let good = roundtrip(N::fail(&ctx, FailEntropy::ZERO));
            let (skel, live, stats) = extract(&good, "Test").unwrap();
            assert!(skel.contains(":= .fail .zero .zero"));
            assert!(live.contains(":= .fail .zero .zero"));
            assert!(stats.contains("hidden_edges=0 fail_sites=1"));
        });
    }

    #[test]
    fn hidden_branches() {
        let fail = Cmr::fail(FailEntropy::ZERO);
        assert_eq!(
            fail.to_string(),
            "744339c859e7ff6f8d33f9afa73734e1c908684feedc8c4d0a6112d3bf361317"
        );
        for h in [Cmr::unit(), fail] {
            for left in [true, false] {
                let root = Context::with_context(|ctx| {
                    let u = N::unit(&ctx);
                    let branch = if left {
                        N::assertl(&u, h)
                    } else {
                        N::assertr(h, &u)
                    }
                    .unwrap();
                    roundtrip(N::comp(&N::witness(&ctx, None), &branch).unwrap())
                });
                if h != fail {
                    assert_refused(&root, "opaque hidden CMR");
                    continue;
                }
                let (skel, live, stats) = extract(&root, "Test").unwrap();
                assert!(stats.contains("hidden_edges=1 fail_sites=1"));
                let (sl, sr) = if left {
                    ("n1", "(.fail .zero .zero)")
                } else {
                    ("(.fail .zero .zero)", "n1")
                };
                let (ll, lr) = if left {
                    ("(t1 w)", "(.fail .zero .zero)")
                } else {
                    ("(.fail .zero .zero)", "(t1 w)")
                };
                assert!(skel.contains(&format!(".case {sl} {sr}")));
                assert!(live.contains(&format!(".case {ll} {lr}")));
            }
        }
    }
}
