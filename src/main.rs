#![forbid(unsafe_code)]

use simplicity::base64::{engine::general_purpose::STANDARD, Engine};
use simplicity::dag::{DagLike, InternalSharing};
use simplicity::types::{CompleteBound, Final};
use simplicity::{jet::Elements, node::Inner::*, BitIter, Cmr, CommitNode, FailEntropy, Tmr};
use std::collections::{BTreeSet, HashMap};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs, io};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const USAGE: &str = "Usage: simplicity2lean extract <input> --module <ModulePrefix> --out-dir <dir>
Read raw base64 or plain-text simc output (Program: / optional CMR:, not JSON)
from a file or - for stdin. Write Skel.lean and Live.lean.";

enum Cmd {
    Help,
    Version,
    Extract(OsString, String, PathBuf),
}

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

fn parse_args(args: impl IntoIterator<Item = OsString>) -> Result<Cmd> {
    let args: Vec<_> = args.into_iter().collect();
    match args.as_slice() {
        [] => Ok(Cmd::Help),
        [f] if f == "--help" || f == "-h" => Ok(Cmd::Help),
        [f] if f == "--version" || f == "-V" => Ok(Cmd::Version),
        [sub, input, mf, module, of, dir]
            if sub == "extract" && mf == "--module" && of == "--out-dir" && !dir.is_empty() =>
        {
            let m = module.to_str().ok_or("module name must be valid UTF-8")?;
            Ok(Cmd::Extract(input.clone(), m.to_owned(), dir.into()))
        }
        _ => Err(USAGE.into()),
    }
}

fn run() -> Result<()> {
    match parse_args(env::args_os().skip(1))? {
        Cmd::Help => println!("{USAGE}"),
        Cmd::Version => println!("simplicity2lean {}", env!("CARGO_PKG_VERSION")),
        Cmd::Extract(input, module, dir) => {
            let data = if input == "-" {
                io::read_to_string(io::stdin())?
            } else {
                fs::read_to_string(&input)?
            };
            let (skel, live, stats) = extract(decode(&data)?.as_ref(), &module)?;
            write_outputs(&dir, &skel, &live)?;
            eprintln!("{stats}");
        }
    }
    Ok(())
}

fn write_outputs(dir: &Path, skel: &str, live: &str) -> Result<()> {
    fs::create_dir_all(dir)?;
    let (s_out, l_out) = (dir.join("Skel.lean"), dir.join("Live.lean"));
    if s_out.is_dir() || l_out.is_dir() {
        return Err("Skel.lean or Live.lean target is a directory".into());
    }
    let (s_tmp, l_tmp) = (dir.join(".Skel.lean.tmp"), dir.join(".Live.lean.tmp"));
    let s_bak = dir.join(".Skel.lean.bak");
    let res = fs::write(&s_tmp, skel)
        .and_then(|()| fs::write(&l_tmp, live))
        .and_then(|()| commit_pair(&s_tmp, &l_tmp, &s_bak, &s_out, &l_out));
    if res.is_err() {
        let _ = fs::remove_file(&s_tmp);
        let _ = fs::remove_file(&l_tmp);
    }
    Ok(res?)
}

fn commit_pair(
    s_tmp: &Path,
    l_tmp: &Path,
    s_bak: &Path,
    s_out: &Path,
    l_out: &Path,
) -> io::Result<()> {
    let had_skel = s_out.exists();
    if had_skel {
        fs::rename(s_out, s_bak)?;
    }
    let r = fs::rename(s_tmp, s_out).and_then(|()| fs::rename(l_tmp, l_out));
    if r.is_err() {
        let _ = fs::remove_file(s_out);
        if had_skel {
            let _ = fs::rename(s_bak, s_out);
        }
    } else {
        let _ = fs::remove_file(s_bak);
    }
    r
}

fn section<'a>(lines: &[&'a str], header: &str) -> Result<Option<&'a str>> {
    let mut hits = lines
        .iter()
        .enumerate()
        .filter_map(|(i, &s)| (s == header).then_some(i));
    let Some(i) = hits.next() else {
        return Ok(None);
    };
    if hits.next().is_some() {
        return Err(format!("multiple {header} blocks").into());
    }
    let val = lines.get(i + 1).copied().filter(|s| !s.is_empty());
    Ok(Some(val.ok_or_else(|| {
        format!("missing payload after {header}")
    })?))
}

fn decode(data: &str) -> Result<Arc<CommitNode>> {
    let lines: Vec<_> = data.lines().map(str::trim).collect();
    let (prog, cmr) = (section(&lines, "Program:")?, section(&lines, "CMR:")?);
    let b64 = match prog {
        Some(s) => s,
        None if cmr.is_some() => return Err("CMR: without Program:".into()),
        None => data.trim(),
    };
    let bytes = STANDARD.decode(b64).map_err(|e| {
        format!(
            "invalid base64 (expected raw base64 or plain-text simc Program:/CMR:, not JSON): {e}"
        )
    })?;
    let root = CommitNode::decode::<_, Elements>(BitIter::from(bytes))
        .map_err(|e| format!("cannot decode a 1 ⊢ 1 Elements program: {e}"))?;
    if let Some(expected) = cmr {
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

fn core_jet(name: &str, family: &str, op: &str) -> Option<String> {
    let expr = match family {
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
            let i = name.find(|c: char| c.is_ascii_digit())?;
            let (w, base) = (
                &name[i..],
                op.trim_end_matches(|c: char| c.is_ascii_digit()),
            );
            match family {
                _ if w.contains('_') => format!(".window (.{base} .w{w})"),
                "left" | "right" => format!(".shift .{base} .w{w}"),
                _ => format!(".scalar (.{base} .w{w})"),
            }
        }
    };
    Some(expr)
}

fn jet(name: &str) -> Result<String> {
    let mut parts = name.split('_');
    let family = parts.next().unwrap();
    if family == "broken" {
        return Err(format!("deprecated jet {name}").into());
    }
    let op = family.to_owned() + &parts.map(capitalized).collect::<String>();
    Ok(match core_jet(name, family, &op) {
        Some(c) if c.contains(' ') => format!(".core ({c})"),
        Some(c) => format!(".core {c}"),
        None => format!(".{op}"),
    })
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

fn paren(s: &str) -> String {
    if s.contains([' ', '\n']) {
        format!("({s})")
    } else {
        s.to_owned()
    }
}

fn join_bin(head: &str, l: &str, r: &str) -> String {
    let (pl, pr) = (paren(l), paren(r));
    if !pl.contains('\n') && !pr.contains('\n') && head.len() + pl.len() + pr.len() + 2 <= 96 {
        return format!("{head} {pl} {pr}");
    }
    let left = format!("{head} {}", pl.replace('\n', "\n  "));
    let tail = left.len() - left.rfind('\n').map_or(0, |i| i + 1);
    if !pr.contains('\n') && tail + 1 + pr.len() <= 96 {
        format!("{left} {pr}")
    } else if head.starts_with(".comp") && r.starts_with(".comp") {
        format!("{left}\n  {pr}")
    } else {
        format!("{left}\n  {}", pr.replace('\n', "\n  "))
    }
}

fn fmt_def(header: &str, body: &str) -> String {
    if !body.contains('\n') && header.len() + 1 + body.len() <= 100 {
        format!("{header} {body}\n")
    } else {
        format!("{header}\n  {}\n", body.replace('\n', "\n  "))
    }
}

fn validate_module(module: &str) -> Result<String> {
    let ok = module.split('.').all(|s| {
        s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && s != "_"
            && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    });
    let reserved = matches!(
        module.split('.').next(),
        Some("Init" | "Std" | "Lean" | "Lake" | "SimplicityCore" | "Simplicity2Lean")
    );
    if !ok || reserved {
        return Err("invalid Lean module name".into());
    }
    Ok(if module.contains('.') {
        module.to_owned()
    } else {
        format!("«{module}»")
    })
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Kind {
    Leaf(&'static str),
    Witness(usize),
    Word(usize, String),
    Jet(String),
    Unary(&'static str, usize),
    Binary(&'static str, Option<usize>, Option<usize>),
}

impl Kind {
    fn kids(&self) -> [Option<usize>; 2] {
        match *self {
            Self::Unary(_, c) => [Some(c), None],
            Self::Binary(_, l, r) => [l, r],
            _ => [None, None],
        }
    }

    fn untyped(&self, map: &[usize]) -> Self {
        match self {
            Self::Witness(_) => Self::Witness(0),
            Self::Unary(op, c) => Self::Unary(op, map[*c]),
            Self::Binary(op, l, r) => Self::Binary(op, l.map(|c| map[c]), r.map(|c| map[c])),
            other => other.clone(),
        }
    }

    fn weight(&self, eff: &[usize], word_weight: bool) -> usize {
        match *self {
            Self::Word(n, _) if word_weight => 1usize << n.min(5).saturating_sub(1),
            Self::Unary(_, c) => 1 + eff[c],
            Self::Binary(_, l, r) => 1 + l.map_or(1, |c| eff[c]) + r.map_or(1, |c| eff[c]),
            _ => 1,
        }
    }

    fn fmt(&self, exprs: &[String], wit: impl FnOnce(usize) -> String, comp_head: &str) -> String {
        match self {
            Self::Leaf(s) => (*s).into(),
            Self::Witness(idx) => wit(*idx),
            Self::Word(n, lit) => format!(".word {n} {lit}"),
            Self::Jet(j) => format!(".jet {}", paren(j)),
            Self::Unary(op, c) => format!("{op} {}", paren(&exprs[*c])),
            Self::Binary(op, l, r) => {
                let head = if *op == ".comp" { comp_head } else { op };
                let ls = l.map_or(".fail .zero .zero", |c| exprs[c].as_str());
                let rs = r.map_or(".fail .zero .zero", |c| exprs[c].as_str());
                join_bin(head, ls, rs)
            }
        }
    }
}

struct Node {
    kind: Kind,
    cmr: Cmr,
    src: Arc<Final>,
    tgt: Arc<Final>,
}

#[derive(Default)]
struct Stats {
    nodes: usize,
    witnesses: usize,
    hidden: usize,
    fails: usize,
    jets: BTreeSet<String>,
}

fn build_dag(root: &CommitNode) -> Result<(Vec<Node>, Stats)> {
    if !root.arrow().source.is_unit() || !root.arrow().target.is_unit() {
        return Err("root arrow must be 1 ⊢ 1".into());
    }
    let zero_fail = Cmr::fail(FailEntropy::ZERO);
    let (mut nodes, mut stats) = (Vec::new(), Stats::default());
    for item in root.post_order_iter::<InternalSharing>() {
        let node = item.node;
        let single = || item.left_index.or(item.right_index).unwrap();
        let kind = match node.inner() {
            Iden => Kind::Leaf(".iden"),
            Unit => Kind::Leaf(".unit"),
            InjL(_) => Kind::Unary(".injl", single()),
            InjR(_) => Kind::Unary(".injr", single()),
            Take(_) => Kind::Unary(".take", single()),
            Drop(_) => Kind::Unary(".drop", single()),
            Comp(..) => Kind::Binary(".comp", item.left_index, item.right_index),
            Pair(..) => Kind::Binary(".pair", item.left_index, item.right_index),
            Case(..) => Kind::Binary(".case", item.left_index, item.right_index),
            Disconnect(..) => return Err("unsupported disconnect".into()),
            AssertL(_, h) | AssertR(h, _) => {
                if *h != zero_fail {
                    return Err(format!("opaque hidden CMR {h}").into());
                }
                stats.hidden += 1;
                stats.fails += 1;
                let (l, r) = if matches!(node.inner(), AssertL(..)) {
                    (Some(single()), None)
                } else {
                    (None, Some(single()))
                };
                Kind::Binary(".case", l, r)
            }
            Fail(e) if *e != FailEntropy::ZERO => return Err("non-zero fail entropy".into()),
            Fail(_) => {
                stats.fails += 1;
                Kind::Leaf(".fail .zero .zero")
            }
            Witness(_) => {
                stats.witnesses += 1;
                Kind::Witness(stats.witnesses - 1)
            }
            Jet(j) => {
                let name = j.to_string();
                let expr = jet(&name)?;
                stats.jets.insert(name);
                Kind::Jet(expr)
            }
            Word(w) => Kind::Word(w.n(), w.to_string()),
        };
        nodes.push(Node {
            kind,
            cmr: node.cmr(),
            src: node.arrow().source.clone(),
            tgt: node.arrow().target.clone(),
        });
    }
    stats.nodes = nodes.len();
    Ok((nodes, stats))
}

fn ref_counts<'a>(kinds: impl IntoIterator<Item = &'a Kind>, len: usize) -> Vec<usize> {
    let mut rc = vec![0; len];
    for k in kinds {
        for c in k.kids().into_iter().flatten() {
            rc[c] += 1;
        }
    }
    rc
}

fn cmr_proof(name: &str, has_word: bool, deps: &BTreeSet<usize>) -> String {
    let mut args = vec![name.to_owned(), "Skel.cmr".to_owned()];
    if has_word {
        args.push("wordCmr_eq_fast".to_owned());
    }
    args.extend(deps.iter().map(|d| format!("cmr_s{d}")));
    format!("by simp only [{}]; decide +kernel", args.join(", "))
}

fn emit_skel(nodes: &[Node], ns: &str) -> (String, Vec<String>) {
    let (mut dedup, mut kinds, mut cmrs) = (HashMap::new(), Vec::new(), Vec::new());
    let mut of = Vec::with_capacity(nodes.len());
    for node in nodes {
        let uk = node.kind.untyped(&of);
        let id = *dedup.entry(uk.clone()).or_insert_with(|| {
            kinds.push(uk);
            cmrs.push(node.cmr);
            kinds.len() - 1
        });
        of.push(id);
    }
    let (m, root) = (kinds.len(), *of.last().unwrap());
    let rc = ref_counts(&kinds, m);
    let (mut eff, mut exprs) = (vec![0; m], vec![String::new(); m]);
    let (mut deps, mut has_word) = (vec![BTreeSet::new(); m], vec![false; m]);
    let mut out =
        format!("import Simplicity2Lean\nopen Simplicity Simplicity2Lean\nnamespace {ns}\n\n");
    let mut next_id = 0usize;
    for u in 0..m {
        let w = kinds[u].weight(&eff, true);
        let body = kinds[u].fmt(&exprs, |_| ".witness".into(), ".comp");
        let (mut d, mut hw) = (BTreeSet::new(), matches!(kinds[u], Kind::Word(..)));
        for c in kinds[u].kids().into_iter().flatten() {
            d.extend(&deps[c]);
            hw |= has_word[c];
        }
        let big_word = matches!(kinds[u], Kind::Word(n, _) if n >= 5);
        if u != root && (big_word || (rc[u] >= 2 && w >= 4) || w >= 24) {
            let k = next_id;
            next_id += 1;
            let (name, proof) = (format!("s{k}"), cmr_proof(&format!("s{k}"), hw, &d));
            out += &fmt_def(&format!("def {name} : Skel ElementsJet :="), &body);
            out += &format!(
                "private theorem cmr_{name} : {name}.cmr ElementsJet.jetRoot = .ofBitVec 0x{}#256 := {proof}\n",
                cmrs[u]
            );
            exprs[u] = name;
            deps[u].insert(k);
            eff[u] = 1;
        } else {
            (exprs[u], deps[u], has_word[u], eff[u]) = (body, d, hw, w);
        }
    }
    if next_id > 0 {
        out.push('\n');
    }
    let root_cmr = hash(cmrs[root].to_byte_array());
    let proof = cmr_proof("skel", has_word[root], &deps[root]);
    out += &format!("def cmr : Simplicity.Hash256 := {root_cmr}\n");
    out += &fmt_def("def skel : Skel ElementsJet :=", &exprs[root]);
    out +=
        &format!("theorem skel_cmr : skel.cmr ElementsJet.jetRoot = cmr := {proof}\n\nend {ns}\n");
    let flat = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    (out, of.iter().map(|&u| flat(&exprs[u])).collect())
}

#[derive(Default)]
struct TyTable {
    rc: HashMap<Tmr, usize>,
    order: Vec<Final>,
    names: HashMap<Tmr, String>,
}

impl TyTable {
    fn visit(&mut self, t: &Final) {
        if t.as_word().is_some() || t.is_unit() {
            return;
        }
        let count = self.rc.entry(t.tmr()).or_insert(0);
        *count += 1;
        if *count > 1 {
            return;
        }
        if let CompleteBound::Sum(a, b) | CompleteBound::Product(a, b) = t.bound() {
            self.visit(a);
            self.visit(b);
        }
        self.order.push(t.clone());
    }

    fn emit_abbrevs(&mut self, out: &mut String) {
        let start = self.names.len();
        for t in std::mem::take(&mut self.order) {
            if self.rc[&t.tmr()] >= 2 {
                let name = format!("a{}", self.names.len());
                *out += &format!("private abbrev {name} : Ty := {}\n", self.fmt_raw(&t));
                self.names.insert(t.tmr(), name);
            }
        }
        if self.names.len() > start {
            out.push('\n');
        }
    }

    fn fmt_raw(&self, t: &Final) -> String {
        match t.bound() {
            CompleteBound::Unit => ".unit".into(),
            CompleteBound::Sum(a, b) => {
                format!(".sum {} {}", paren(&self.fmt(a)), paren(&self.fmt(b)))
            }
            CompleteBound::Product(a, b) => {
                format!(".prod {} {}", paren(&self.fmt(a)), paren(&self.fmt(b)))
            }
        }
    }

    fn fmt(&self, t: &Final) -> String {
        if let Some(n) = t.as_word() {
            return format!(".word {n}");
        }
        self.names
            .get(&t.tmr())
            .cloned()
            .unwrap_or_else(|| self.fmt_raw(t))
    }
}

fn agree_proof(deps: &BTreeSet<(usize, bool)>) -> String {
    if deps.is_empty() {
        return "by repeat constructor".into();
    }
    let arms: Vec<_> = deps
        .iter()
        .map(|&(k, w)| format!("exact agree_t{k}{}", if w { " w" } else { "" }))
        .collect();
    format!("by repeat first | {} | constructor", arms.join(" | "))
}

fn emit_live(nodes: &[Node], skel_refs: &[String], module: &str, ns: &str) -> String {
    let (n, root) = (nodes.len(), nodes.len() - 1);
    let rc = ref_counts(nodes.iter().map(|node| &node.kind), n);
    let (mut eff, mut cut, mut uses_w) = (vec![0; n], vec![false; n], vec![false; n]);
    let (mut kt, mut ks, mut comp_ann) = (vec![false; n], vec![false; n], vec![false; n]);
    let mut tys = TyTable::default();
    for i in 0..n {
        let k = &nodes[i].kind;
        let size = k.weight(&eff, false);
        cut[i] = i != root && rc[i] >= 2 && size >= 4;
        eff[i] = if cut[i] { 1 } else { size };
        uses_w[i] =
            matches!(k, Kind::Witness(_)) || k.kids().into_iter().flatten().any(|c| uses_w[c]);
        let fixed = |j: usize| cut[j] || matches!(nodes[j].kind, Kind::Word(..) | Kind::Jet(_));
        if let Kind::Binary(".comp", Some(l), Some(r)) = *k {
            comp_ann[i] = !(kt[l] || ks[r]);
            if comp_ann[i] {
                tys.visit(&nodes[l].tgt);
            }
        }
        kt[i] = cut[i]
            || match *k {
                Kind::Leaf(".iden" | ".unit") | Kind::Word(..) | Kind::Jet(_) => true,
                Kind::Unary(".take" | ".drop", c) => kt[c],
                Kind::Binary(".pair", Some(l), Some(r)) => kt[l] && kt[r],
                Kind::Binary(".case", l, r) => l.is_some_and(|c| kt[c]) || r.is_some_and(|c| kt[c]),
                Kind::Binary(".comp", Some(l), Some(r)) => {
                    ((comp_ann[i] || kt[l]) && kt[r]) || fixed(r)
                }
                _ => false,
            };
        ks[i] = cut[i]
            || match *k {
                Kind::Leaf(".iden") | Kind::Word(..) | Kind::Jet(_) => true,
                Kind::Unary(".injl" | ".injr", c) => ks[c],
                Kind::Binary(".pair", Some(l), Some(r)) => ks[l] || ks[r],
                Kind::Binary(".comp", Some(l), Some(r)) => {
                    ((comp_ann[i] || ks[r]) && ks[l]) || fixed(l)
                }
                _ => false,
            };
        if matches!(k, Kind::Witness(_)) {
            tys.visit(&nodes[i].tgt);
        }
        if cut[i] {
            tys.visit(&nodes[i].src);
            tys.visit(&nodes[i].tgt);
        }
    }

    let mut out =
        format!("import {module}.Skel\nopen Simplicity Simplicity2Lean\nnamespace {ns}\n\n");
    tys.emit_abbrevs(&mut out);
    out += "structure Witness where\n";
    for node in nodes {
        if let Kind::Witness(idx) = node.kind {
            out += &format!("  w{idx} : ({} : Ty).Sem\n", tys.fmt(&node.tgt));
        }
    }
    out.push('\n');

    let (mut exprs, mut deps, mut next_id) = (vec![String::new(); n], vec![BTreeSet::new(); n], 0);
    for i in 0..n {
        let comp_head = match nodes[i].kind {
            Kind::Binary(".comp", Some(l), _) if comp_ann[i] => {
                format!(".comp (B := {})", tys.fmt(&nodes[l].tgt))
            }
            _ => ".comp".into(),
        };
        let body = nodes[i]
            .kind
            .fmt(&exprs, |idx| format!(".witness w.w{idx}"), &comp_head);
        let mut d = BTreeSet::new();
        for c in nodes[i].kind.kids().into_iter().flatten() {
            d.extend(&deps[c]);
        }
        if cut[i] {
            let k = next_id;
            next_id += 1;
            let (src, tgt) = (
                paren(&tys.fmt(&nodes[i].src)),
                paren(&tys.fmt(&nodes[i].tgt)),
            );
            let (param, call) = if uses_w[i] {
                (" (w : Witness)", format!("t{k} w"))
            } else {
                ("", format!("t{k}"))
            };
            out += &fmt_def(
                &format!("private def t{k}{param} : Term ElementsJet {src} {tgt} :="),
                &body,
            );
            out += &format!(
                "private theorem agree_t{k}{param} : Agree ElementsJet.jetRoot {} {} := {}\n",
                paren(&skel_refs[i]),
                paren(&call),
                agree_proof(&d)
            );
            exprs[i] = call;
            deps[i].insert((k, uses_w[i]));
        } else {
            (exprs[i], deps[i]) = (body, d);
        }
    }
    if next_id > 0 {
        out.push('\n');
    }
    let binder = if uses_w[root] { "w" } else { "_w" };
    out += &fmt_def(
        &format!("def prog ({binder} : Witness) : Term ElementsJet .unit .unit :="),
        &exprs[root],
    );
    out += &format!(
        "theorem prog_agree (w : Witness) : Agree ElementsJet.jetRoot skel (prog w) := {}\n\nend {ns}\n",
        agree_proof(&deps[root])
    );
    out
}

fn extract(root: &CommitNode, module: &str) -> Result<(String, String, String)> {
    let ns = validate_module(module)?;
    let (nodes, stats) = build_dag(root)?;
    let (skel, skel_refs) = emit_skel(&nodes, &ns);
    let live = emit_live(&nodes, &skel_refs, module, &ns);
    let jets = stats.jets.into_iter().collect::<Vec<_>>().join(",");
    let summary = format!(
        "cmr={} nodes={} witnesses={} hidden_edges={} fail_sites={} jets={jets}",
        root.cmr(),
        stats.nodes,
        stats.witnesses,
        stats.hidden,
        stats.fails
    );
    Ok((skel, live, summary))
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::jet::Jet;
    use simplicity::node::{CoreConstructible, DisconnectConstructible, WitnessConstructible};
    use simplicity::{types::Context, ConstructNode};
    use std::io::Write;
    use std::process::{Command, Stdio};

    type N<'a> = Arc<ConstructNode<'a>>;
    const P2PK: &str = "1JtLzfMz987l3WKtAxSudDhYOBTf5tlucUbKz5QK2LfAvMAjgMAqcUbGAgA=";
    const CMR: &str = "1abc423d746ee0fff5bb8ad259bec3b89d319f08a425d6b8092e9c1c5ec7d465";

    fn check_lean(code: &str) -> Result<()> {
        if !Path::new("lean/lakefile.toml").exists() {
            return Ok(());
        }
        let mut child = Command::new("lake")
            .current_dir("lean")
            .args(["env", "lean", "-DwarningAsError=true", "--stdin"])
            .stdin(Stdio::piped())
            .spawn()?;
        child.stdin.take().unwrap().write_all(code.as_bytes())?;
        assert!(child.wait()?.success());
        Ok(())
    }

    fn build(f: impl for<'a> FnOnce(&Context<'a>) -> N<'a>) -> Arc<CommitNode> {
        Context::with_context(|ctx| {
            let root = f(&ctx).finalize_types().unwrap();
            decode(&STANDARD.encode(root.to_vec_without_witness())).unwrap()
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
            lean += &format!(
                "-- {name}\nexample : ElementsJet.cmr ({expr}) = {root} := by decide +kernel\n"
            );
            assert!(accepted.insert(expr), "duplicate jet {name}");
        }
        assert_eq!((Elements::ALL.len(), accepted.len()), (471, 467));
        let ok = Command::new("lake")
            .current_dir("lean")
            .args(["build", "--wfail", "SimplicityCore.Spec.Jets.Elements"])
            .status()?
            .success();
        assert!(ok);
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
            live.starts_with("import Examples.P2PK.Skel\n")
                && live.contains("w0 : (.word 9 : Ty).Sem")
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
        for data in [
            "",
            "!!!",
            "{\"program\":\"AA==\"}",
            "Program:\n",
            "Program:\nAA==",
            &format!("Program:\n{P2PK}\nProgram:\n{P2PK}\n"),
            &format!("Program:\n{P2PK}\nCMR:\n{}", "0".repeat(64)),
            &format!("CMR:\n{CMR}\n"),
        ] {
            assert!(decode(data).is_err(), "{data}");
        }
        assert!(decode("{\"program\":\"AA==\"}")
            .unwrap_err()
            .to_string()
            .contains("not JSON"));
        let root = decode(P2PK).unwrap();
        for m in [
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
            let root = build(|ctx| {
                let u = N::unit(ctx);
                let b = if left {
                    N::assertl(&u, Cmr::unit())
                } else {
                    N::assertr(Cmr::unit(), &u)
                }
                .unwrap();
                N::comp(&N::witness(ctx, None), &b).unwrap()
            });
            assert_refused(&root, "opaque hidden CMR");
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
            let root = build(|ctx| {
                let u = N::unit(ctx);
                let b = if left {
                    N::assertl(&u, fail)
                } else {
                    N::assertr(fail, &u)
                }
                .unwrap();
                N::comp(&N::witness(ctx, None), &b).unwrap()
            });
            let (skel, live, stats) = extract(&root, "Test")?;
            assert!(stats.contains("hidden_edges=1 fail_sites=1"));
            let exp = if left {
                ".case .unit (.fail .zero .zero)"
            } else {
                ".case (.fail .zero .zero) .unit"
            };
            assert!(skel.contains(exp) && live.contains(exp) && live.contains(".comp (B := "));
            check_lean(&format!(
                "{skel}\n{}",
                live.trim_start_matches("import Test.Skel\n")
            ))?;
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
            check_lean(&format!(
                "{skel}\n{}",
                live.trim_start_matches("import Test.Skel\n")
            ))?;
        }
        Ok(())
    }
}
