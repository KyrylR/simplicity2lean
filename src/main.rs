#![forbid(unsafe_code)]

use simplicity::base64::{engine::general_purpose::STANDARD, Engine};
use simplicity::dag::{DagLike, InternalSharing};
use simplicity::types::{CompleteBound, Final};
use simplicity::{jet::Elements, node::Inner::*, BitIter, Cmr, CommitNode, FailEntropy, Tmr};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;
use std::{env, fs, io};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const USAGE: &str = "\
Usage: simplicity2lean extract <input> --module <ModulePrefix> --out-dir <dir>

Read a base64 Elements program or plain-text simc output.
Use - to read from stdin. JSON is unsupported.
Write Skel.lean and Live.lean to <dir>.";

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    match args.as_slice() {
        [] => println!("{USAGE}"),
        [f] if f == "--help" || f == "-h" => println!("{USAGE}"),
        [f] if f == "--version" || f == "-V" => {
            println!("simplicity2lean {}", env!("CARGO_PKG_VERSION"));
        }
        [sub, input, mf, module, of, dir]
            if sub == "extract" && mf == "--module" && of == "--out-dir" && !dir.is_empty() =>
        {
            let module = module.to_str().ok_or("module name must be valid UTF-8")?;
            let data = if input == "-" {
                io::read_to_string(io::stdin())?
            } else {
                fs::read_to_string(input)?
            };
            let (skel, live, stats) = extract(decode(&data)?.as_ref(), module)?;
            write_outputs(Path::new(dir), &skel, &live)?;
            eprintln!("{stats}");
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}

// Stage both files and roll back Skel.lean if committing Live.lean fails so the pair stays matched.
fn write_outputs(dir: &Path, skel: &str, live: &str) -> Result<()> {
    fs::create_dir_all(dir)?;
    let (s_out, l_out) = (dir.join("Skel.lean"), dir.join("Live.lean"));
    if s_out.is_dir() {
        return Err("Skel.lean target is a directory".into());
    }
    let (s_tmp, l_tmp) = (dir.join(".Skel.lean.tmp"), dir.join(".Live.lean.tmp"));
    let s_bak = dir.join(".Skel.lean.bak");
    let (mut backed_up, mut placed) = (false, false);
    let res = (|| -> io::Result<()> {
        fs::write(&s_tmp, skel)?;
        fs::write(&l_tmp, live)?;
        if s_out.symlink_metadata().is_ok() {
            fs::rename(&s_out, &s_bak)?;
            backed_up = true;
        }
        fs::rename(&s_tmp, &s_out)?;
        placed = true;
        fs::rename(&l_tmp, &l_out)
    })();
    if let Err(e) = res {
        let _ = fs::remove_file(&s_tmp);
        let _ = fs::remove_file(&l_tmp);
        let restore = match (backed_up, placed) {
            (true, _) => fs::rename(&s_bak, &s_out),
            (false, true) => fs::remove_file(&s_out),
            (false, false) => Ok(()),
        };
        return match restore {
            Ok(()) => Err(e.into()),
            Err(re) => Err(format!("{e} (rollback failed: {re})").into()),
        };
    }
    if backed_up {
        let _ = fs::remove_file(&s_bak);
    }
    Ok(())
}

fn decode(data: &str) -> Result<Arc<CommitNode>> {
    let lines: Vec<_> = data.lines().map(str::trim).collect();
    let section = |hdr: &str| -> Result<Option<&str>> {
        let hits: Vec<_> = lines
            .iter()
            .enumerate()
            .filter(|(_, &s)| s == hdr)
            .collect();
        match hits.as_slice() {
            [] => Ok(None),
            [(i, _)] => lines
                .get(i + 1)
                .copied()
                .filter(|s| !s.is_empty())
                .map(Some)
                .ok_or_else(|| format!("missing payload after {hdr}").into()),
            _ => Err(format!("multiple {hdr} blocks").into()),
        }
    };
    let (prog, cmr) = (section("Program:")?, section("CMR:")?);
    let b64 = match (prog, cmr) {
        (Some(s), _) => s,
        (None, Some(_)) => return Err("CMR: without Program:".into()),
        (None, None) => data.trim(),
    };
    let bytes = STANDARD.decode(b64).map_err(|e| {
        format!(
            "invalid base64 (expected raw base64 or plain-text simc Program:/CMR:, not JSON): {e}"
        )
    })?;
    let root = CommitNode::decode::<_, Elements>(BitIter::from(bytes))
        .map_err(|e| format!("cannot decode a 1 ⊢ 1 Elements program: {e}"))?;
    if let Some(exp) = cmr {
        let got = root.cmr().to_string();
        if !got.eq_ignore_ascii_case(exp) {
            return Err(format!("CMR mismatch: expected {exp}, decoded {got}").into());
        }
    }
    Ok(root)
}

fn jet(name: &str) -> Result<String> {
    let mut parts = name.split('_');
    let family = parts.next().unwrap();
    if family == "broken" {
        return Err(format!("deprecated jet {name}").into());
    }
    let op = parts.fold(family.to_owned(), |mut acc, p| {
        let mut ch = p.chars();
        if let Some(c) = ch.next() {
            acc.push(c.to_ascii_uppercase());
            acc.push_str(ch.as_str());
        }
        acc
    });
    let core = match family {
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
    Ok(format!(".core {}", paren(&core)))
}

// Canonical `Hash256` literal checked verbatim by `scripts/lean-audit.sh`.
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
    let flat = !head.contains('\n') && !pl.contains('\n') && !pr.contains('\n');
    if flat && head.len() + pl.len() + pr.len() + 2 <= 84 {
        return format!("{head} {pl} {pr}");
    }
    let left = format!("{head} {}", pl.replace('\n', "\n  "));
    let right = if head.starts_with(".comp") && r.starts_with(".comp") {
        pr
    } else {
        pr.replace('\n', "\n  ")
    };
    format!("{left}\n  {right}")
}

fn fmt_def(header: &str, body: &str) -> String {
    if !header.contains('\n') && !body.contains('\n') && header.len() + 1 + body.len() <= 100 {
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

enum Kind {
    Leaf(&'static str),
    Witness(usize),
    Word(usize, String),
    Jet(String),
    Unary(&'static str, usize),
    Binary(&'static str, Option<usize>, Option<usize>),
}

impl Kind {
    fn kids(&self) -> impl Iterator<Item = usize> {
        let pair = match *self {
            Self::Unary(_, c) => [Some(c), None],
            Self::Binary(_, l, r) => [l, r],
            _ => [None, None],
        };
        pair.into_iter().flatten()
    }

    fn weight(&self, mut eff: impl FnMut(usize) -> usize, skel: bool) -> usize {
        match *self {
            Self::Word(n, _) if skel && n >= 7 => 24,
            Self::Unary(_, c) => 1 + eff(c),
            Self::Binary(_, l, r) => 1 + l.map_or(1, &mut eff) + r.map_or(1, eff),
            _ => 1,
        }
    }

    fn fmt<'a>(
        &self,
        mut arg: impl FnMut(usize) -> &'a str,
        wit: impl FnOnce(usize) -> String,
        comp_head: &str,
    ) -> String {
        match self {
            Self::Leaf(s) => (*s).into(),
            Self::Witness(idx) => wit(*idx),
            Self::Word(n, lit) => format!(".word {n} {lit}"),
            Self::Jet(j) => format!(".jet {}", paren(j)),
            Self::Unary(op, c) => format!("{op} {}", paren(arg(*c))),
            Self::Binary(op, l, r) => {
                let head = if *op == ".comp" { comp_head } else { op };
                let ls = l.map_or(".fail .zero .zero", &mut arg);
                let rs = r.map_or(".fail .zero .zero", arg);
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

fn build_dag(root: &CommitNode) -> Result<(Vec<Node>, String)> {
    if !root.arrow().source.is_unit() || !root.arrow().target.is_unit() {
        return Err("root arrow must be 1 ⊢ 1".into());
    }
    let zero_fail = Cmr::fail(FailEntropy::ZERO);
    let (mut nodes, mut wits, mut hidden, mut fails) = (Vec::new(), 0, 0, 0);
    let mut jets = BTreeSet::new();
    for item in root.post_order_iter::<InternalSharing>() {
        let node = item.node;
        let kind = match node.inner() {
            Iden => Kind::Leaf(".iden"),
            Unit => Kind::Leaf(".unit"),
            InjL(_) => Kind::Unary(".injl", item.left_index.unwrap()),
            InjR(_) => Kind::Unary(".injr", item.left_index.unwrap()),
            Take(_) => Kind::Unary(".take", item.left_index.unwrap()),
            Drop(_) => Kind::Unary(".drop", item.left_index.unwrap()),
            Comp(..) => Kind::Binary(".comp", item.left_index, item.right_index),
            Pair(..) => Kind::Binary(".pair", item.left_index, item.right_index),
            Case(..) => Kind::Binary(".case", item.left_index, item.right_index),
            Disconnect(..) => return Err("unsupported disconnect".into()),
            // Zero-entropy assertions share their CMR with `.case` against `.fail .zero .zero`.
            AssertL(_, h) | AssertR(h, _) if *h != zero_fail => {
                return Err(format!("opaque hidden CMR {h}").into());
            }
            AssertL(..) => {
                (hidden, fails) = (hidden + 1, fails + 1);
                Kind::Binary(".case", Some(item.left_index.unwrap()), None)
            }
            AssertR(..) => {
                (hidden, fails) = (hidden + 1, fails + 1);
                Kind::Binary(".case", None, Some(item.left_index.unwrap()))
            }
            Fail(e) if *e != FailEntropy::ZERO => return Err("non-zero fail entropy".into()),
            Fail(_) => {
                fails += 1;
                Kind::Leaf(".fail .zero .zero")
            }
            Witness(_) => {
                wits += 1;
                Kind::Witness(wits - 1)
            }
            Jet(j) => {
                let name = j.to_string();
                let expr = jet(&name)?;
                jets.insert(name);
                Kind::Jet(expr)
            }
            Word(w) => Kind::Word(w.n(), w.to_string()),
        };
        let a = node.arrow();
        nodes.push(Node {
            kind,
            cmr: node.cmr(),
            src: a.source.clone(),
            tgt: a.target.clone(),
        });
    }
    let jets = jets.into_iter().collect::<Vec<_>>().join(",");
    let stats = format!(
        "cmr={} nodes={} witnesses={wits} hidden_edges={hidden} fail_sites={fails} jets={jets}",
        root.cmr(),
        nodes.len()
    );
    Ok((nodes, stats))
}

fn cmr_proof(name: &str, has_word: bool, deps: &BTreeSet<usize>) -> String {
    let mut s = format!("by simp only [{name}, Skel.cmr");
    if has_word {
        s.push_str(", wordCmr_eq_fast");
    }
    for d in deps {
        let _ = write!(s, ", cmr_s{d}");
    }
    s + "]; decide +kernel"
}

#[derive(Default)]
struct SkelNode {
    eff: usize,
    has_word: bool,
    expr: String,
    deps: BTreeSet<usize>,
}

// Erase types and witnesses by merging equal-CMR subtrees; hoist shared/large nodes and wide
// words into `s{k}` definitions with standalone `cmr_s{k}` proofs to bound `decide +kernel`.
fn emit_skel(nodes: &[Node], ns: &str) -> (String, Vec<String>) {
    let n = nodes.len();
    let (mut by_cmr, mut canon) = (HashMap::new(), Vec::with_capacity(n));
    let mut rc = vec![0; n];
    for (i, node) in nodes.iter().enumerate() {
        let u = *by_cmr.entry(node.cmr).or_insert(i);
        canon.push(u);
        if u == i {
            node.kind.kids().for_each(|c| rc[canon[c]] += 1);
        }
    }
    let root = canon[n - 1];
    let mut state: Vec<SkelNode> = Vec::with_capacity(n);
    let mut out =
        format!("import Simplicity2Lean\nopen Simplicity Simplicity2Lean\nnamespace {ns}\n\n");
    let mut proofs = String::new();
    let mut next_id = 0usize;
    for (i, node) in nodes.iter().enumerate() {
        if canon[i] != i {
            state.push(SkelNode::default());
            continue;
        }
        let (mut eff, mut expr) = (
            node.kind.weight(|c| state[canon[c]].eff, true),
            node.kind
                .fmt(|c| &state[canon[c]].expr, |_| ".witness".into(), ".comp"),
        );
        let (mut deps, mut has_word) = (BTreeSet::new(), matches!(node.kind, Kind::Word(..)));
        for u in node.kind.kids().map(|c| canon[c]) {
            deps.extend(&state[u].deps);
            has_word |= state[u].has_word;
        }
        if i != root && ((rc[i] >= 2 && eff >= 8) || eff >= 24) {
            let (k, name) = (next_id, format!("s{next_id}"));
            next_id += 1;
            let proof = cmr_proof(&name, has_word, &deps);
            out += &fmt_def(&format!("def {name} : Skel ElementsJet :="), &expr);
            let _ = writeln!(
                proofs,
                "private theorem cmr_{name} : {name}.cmr ElementsJet.jetRoot = .ofBitVec 0x{}#256 := {proof}",
                node.cmr
            );
            (eff, has_word, expr, deps) = (1, false, name, BTreeSet::from([k]));
        }
        state.push(SkelNode {
            eff,
            has_word,
            expr,
            deps,
        });
    }
    if !proofs.is_empty() {
        let _ = writeln!(out, "\n{proofs}");
    }
    let root_cmr = hash(nodes[root].cmr.to_byte_array());
    let proof = cmr_proof("skel", state[root].has_word, &state[root].deps);
    let _ = writeln!(out, "def cmr : Simplicity.Hash256 := {root_cmr}");
    out += &fmt_def("def skel : Skel ElementsJet :=", &state[root].expr);
    let _ = writeln!(
        out,
        "theorem skel_cmr : skel.cmr ElementsJet.jetRoot = cmr := {proof}\n\nend {ns}"
    );
    let flat = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    (out, canon.iter().map(|&u| flat(&state[u].expr)).collect())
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
        for t in std::mem::take(&mut self.order) {
            if self.rc[&t.tmr()] >= 2 {
                let name = format!("a{}", self.names.len());
                *out += &fmt_def(&format!("private abbrev {name} : Ty :="), &self.fmt(&t));
                self.names.insert(t.tmr(), name);
            }
        }
        if !self.names.is_empty() {
            out.push('\n');
        }
    }

    fn fmt(&self, t: &Final) -> String {
        if let Some(n) = t.as_word() {
            return format!(".word {n}");
        }
        if let Some(name) = self.names.get(&t.tmr()) {
            return name.clone();
        }
        match t.bound() {
            CompleteBound::Unit => ".unit".into(),
            CompleteBound::Sum(a, b) => join_bin(".sum", &self.fmt(a), &self.fmt(b)),
            CompleteBound::Product(a, b) => join_bin(".prod", &self.fmt(a), &self.fmt(b)),
        }
    }
}

fn agree_proof(deps: &BTreeSet<(usize, bool)>) -> String {
    if deps.is_empty() {
        return "by repeat constructor".into();
    }
    let mut s = String::from("by repeat first");
    for &(k, w) in deps {
        let _ = write!(s, " | exact agree_t{k}{}", if w { " w" } else { "" });
    }
    s + " | constructor"
}

struct LivePlan<'a> {
    eff: usize,
    cut: bool,
    uses_w: bool,
    kt: bool,
    comp_mid: Option<&'a Final>,
}

struct Rendered {
    expr: String,
    deps: BTreeSet<(usize, bool)>,
}

fn emit_live(nodes: &[Node], skel_refs: &[String], module: &str, ns: &str) -> String {
    let (n, root) = (nodes.len(), nodes.len() - 1);
    let mut rc = vec![0; n];
    for node in nodes {
        node.kind.kids().for_each(|c| rc[c] += 1);
    }
    let mut plan: Vec<LivePlan<'_>> = Vec::with_capacity(n);
    let mut tys = TyTable::default();
    for (i, node) in nodes.iter().enumerate() {
        let k = &node.kind;
        let size = k.weight(|c| plan[c].eff, false);
        let cut = i != root && rc[i] >= 2 && size >= 8;
        let uses_w = matches!(k, Kind::Witness(_)) || k.kids().any(|c| plan[c].uses_w);
        let fixed =
            |j: usize| plan[j].cut || matches!(nodes[j].kind, Kind::Word(..) | Kind::Jet(_));
        // Lean elaborates `.comp l r` left-to-right; annotate `B` whenever neither `l`
        // (from its source) nor a fixed-type `r` pins the middle type.
        let comp_mid = match *k {
            Kind::Binary(".comp", Some(l), Some(r)) if !plan[l].kt && !fixed(r) => {
                Some(nodes[l].tgt.as_ref())
            }
            _ => None,
        };
        let kt = cut
            || match *k {
                Kind::Leaf(".iden" | ".unit") | Kind::Word(..) | Kind::Jet(_) => true,
                Kind::Unary(".take" | ".drop", c) => plan[c].kt,
                Kind::Binary(".pair", Some(l), Some(r)) => plan[l].kt && plan[r].kt,
                Kind::Binary(".case", l, r) => {
                    l.is_some_and(|c| plan[c].kt) || r.is_some_and(|c| plan[c].kt)
                }
                Kind::Binary(".comp", _, Some(r)) => plan[r].kt,
                _ => false,
            };
        if let Some(mid) = comp_mid {
            tys.visit(mid);
        }
        if cut {
            tys.visit(&node.src);
        }
        if cut || matches!(k, Kind::Witness(_)) {
            tys.visit(&node.tgt);
        }
        plan.push(LivePlan {
            eff: if cut { 1 } else { size },
            cut,
            uses_w,
            kt,
            comp_mid,
        });
    }

    let mut out =
        format!("import {module}.Skel\nopen Simplicity Simplicity2Lean\nnamespace {ns}\n\n");
    tys.emit_abbrevs(&mut out);
    out += "structure Witness where\n";
    for node in nodes {
        if let Kind::Witness(idx) = node.kind {
            let ty = tys.fmt(&node.tgt).replace('\n', "\n    ");
            let _ = writeln!(out, "  w{idx} : ({ty} : Ty).Sem");
        }
    }
    out.push('\n');

    let mut rendered: Vec<Rendered> = Vec::with_capacity(n);
    let mut next_id = 0usize;
    for (i, (node, p)) in nodes.iter().zip(&plan).enumerate() {
        let comp_head = match p.comp_mid {
            Some(mid) => format!(".comp (B := {})", tys.fmt(mid)),
            None => ".comp".into(),
        };
        let mut expr = node.kind.fmt(
            |c| &rendered[c].expr,
            |idx| format!(".witness w.w{idx}"),
            &comp_head,
        );
        let mut deps = BTreeSet::new();
        node.kind
            .kids()
            .for_each(|c| deps.extend(&rendered[c].deps));
        if p.cut {
            let k = next_id;
            next_id += 1;
            let src = paren(&tys.fmt(&node.src)).replace('\n', "\n  ");
            let tgt = paren(&tys.fmt(&node.tgt)).replace('\n', "\n  ");
            let (param, call) = if p.uses_w {
                (" (w : Witness)", format!("t{k} w"))
            } else {
                ("", format!("t{k}"))
            };
            out += &fmt_def(
                &format!("private def t{k}{param} : Term ElementsJet {src} {tgt} :="),
                &expr,
            );
            let _ = writeln!(
                out,
                "private theorem agree_t{k}{param} : Agree ElementsJet.jetRoot {} {} := {}",
                paren(&skel_refs[i]),
                paren(&call),
                agree_proof(&deps)
            );
            (expr, deps) = (call, BTreeSet::from([(k, p.uses_w)]));
        }
        rendered.push(Rendered { expr, deps });
    }
    if next_id > 0 {
        out.push('\n');
    }
    let binder = if plan[root].uses_w { "w" } else { "_w" };
    out += &fmt_def(
        &format!("def prog ({binder} : Witness) : Term ElementsJet .unit .unit :="),
        &rendered[root].expr,
    );
    let _ = writeln!(
        out,
        "theorem prog_agree (w : Witness) : Agree ElementsJet.jetRoot skel (prog w) := {}\n\nend {ns}",
        agree_proof(&rendered[root].deps)
    );
    out
}

fn extract(root: &CommitNode, module: &str) -> Result<(String, String, String)> {
    let ns = validate_module(module)?;
    let (nodes, summary) = build_dag(root)?;
    let (skel, skel_refs) = emit_skel(&nodes, &ns);
    let live = emit_live(&nodes, &skel_refs, module, &ns);
    Ok((skel, live, summary))
}

#[cfg(test)]
mod tests;
