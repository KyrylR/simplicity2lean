#![forbid(unsafe_code)]

use simplicity::base64::{engine::general_purpose::STANDARD, Engine};
use simplicity::dag::{DagLike, InternalSharing};
use simplicity::types::{CompleteBound, Final};
use simplicity::{jet::Elements, node::Inner::*, BitIter, Cmr, CommitNode, FailEntropy, Tmr};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;
use std::{env, fs, io};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const MAX_COL: usize = 104;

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
        [sub, f] if sub == "extract" && (f == "--help" || f == "-h") => println!("{USAGE}"),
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
    enum Undo {
        None,
        RestoreSkel,
        RemoveSkel,
    }
    fs::create_dir_all(dir)?;
    let (s_out, l_out) = (dir.join("Skel.lean"), dir.join("Live.lean"));
    if s_out.is_dir() {
        return Err("Skel.lean target is a directory".into());
    }
    let (s_tmp, l_tmp) = (dir.join(".Skel.lean.tmp"), dir.join(".Live.lean.tmp"));
    let s_bak = dir.join(".Skel.lean.bak");
    let rollback = |e: io::Error, undo: Undo| -> Box<dyn std::error::Error> {
        let _ = fs::remove_file(&s_tmp);
        let _ = fs::remove_file(&l_tmp);
        let restore = match undo {
            Undo::None => Ok(()),
            Undo::RestoreSkel => fs::rename(&s_bak, &s_out),
            Undo::RemoveSkel => fs::remove_file(&s_out),
        };
        match restore {
            Ok(()) => e.into(),
            Err(re) => format!("{e} (rollback failed: {re})").into(),
        }
    };
    fs::write(&s_tmp, skel).map_err(|e| rollback(e, Undo::None))?;
    fs::write(&l_tmp, live).map_err(|e| rollback(e, Undo::None))?;
    let backed_up = s_out.symlink_metadata().is_ok();
    if backed_up {
        fs::rename(&s_out, &s_bak).map_err(|e| rollback(e, Undo::None))?;
    }
    let undo_before_live = if backed_up {
        Undo::RestoreSkel
    } else {
        Undo::None
    };
    let undo_after_skel = if backed_up {
        Undo::RestoreSkel
    } else {
        Undo::RemoveSkel
    };
    fs::rename(&s_tmp, &s_out).map_err(|e| rollback(e, undo_before_live))?;
    fs::rename(&l_tmp, &l_out).map_err(|e| rollback(e, undo_after_skel))?;
    if backed_up {
        let _ = fs::remove_file(&s_bak);
    }
    Ok(())
}

fn decode(data: &str) -> Result<Arc<CommitNode>> {
    let section = |hdr: &str| -> Result<Option<&str>> {
        let mut lines = data.lines().map(str::trim).peekable();
        let mut found = None;
        while let Some(line) = lines.next() {
            if line == hdr {
                if found.is_some() {
                    return Err(format!("multiple {hdr} blocks").into());
                }
                let payload = lines
                    .peek()
                    .copied()
                    .filter(|s| !s.is_empty() && !s.ends_with(':'));
                found = Some(payload.ok_or_else(|| format!("missing payload after {hdr}"))?);
            }
        }
        Ok(found)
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
        let sep = if i % 2 == 0 { "\n  " } else { " " };
        let w = u32::from_be_bytes(bytes);
        let _ = write!(s, "{sep}(BitVec.ofNat (nat_lit 32) (nat_lit {w}))");
    }
    s
}

fn paren(s: &str) -> String {
    if s.contains(' ') {
        format!("({s})")
    } else {
        s.to_owned()
    }
}

enum Doc {
    Atom(String),
    App(String, Rc<Doc>, Option<Rc<Doc>>, String),
}

impl Doc {
    fn atom(s: impl Into<String>) -> Rc<Self> {
        Rc::new(Self::Atom(s.into()))
    }

    fn app(head: impl Into<String>, l: Rc<Self>, r: Option<Rc<Self>>) -> Rc<Self> {
        let head = head.into();
        let flat = match &r {
            Some(r) => format!("{head} {} {}", paren(l.flat()), paren(r.flat())),
            None => format!("{head} {}", paren(l.flat())),
        };
        Rc::new(Self::App(head, l, r, flat))
    }

    fn flat(&self) -> &str {
        match self {
            Self::Atom(s) | Self::App(_, _, _, s) => s,
        }
    }

    // Render within MAX_COL: `tail_width` reserves trailing chars on the final line,
    // `par` parenthesizes compound docs, and `chain` keeps right-nested `.comp` pipelines aligned.
    fn render(
        &self,
        out: &mut String,
        ind: usize,
        col: usize,
        tail_width: usize,
        par: bool,
        chain: bool,
    ) -> usize {
        let sep = |out: &mut String, col, w, same| {
            if same {
                out.push(' ');
                col + 1
            } else {
                let _ = write!(out, "\n{:w$}", "");
                w
            }
        };
        let atom_w = |s: &str| s.len() + usize::from(s.contains(' ')) * 2;
        let flat = self.flat();
        let wrap = par && flat.contains(' ');
        let (mut col, tail_width) = if wrap {
            (col + 1, tail_width + 1)
        } else {
            (col, tail_width)
        };
        if wrap {
            out.push('(');
        }
        match self {
            Self::App(head, l, r, _) if col + flat.len() + tail_width > MAX_COL => {
                out.push_str(head);
                col += head.len();
                let left_tail_width = if r.is_none() { tail_width } else { 0 };
                let first = match l.as_ref() {
                    Self::Atom(s) => atom_w(s) + left_tail_width,
                    Self::App(h, ..) => h.len() + 1,
                };
                col = sep(out, col, ind + 2, col + 1 + first <= MAX_COL);
                col = l.render(out, ind + 2, col, left_tail_width, true, false);
                if let Some(r) = r {
                    let is_comp = head.starts_with(".comp");
                    let step = if is_comp && chain { ind } else { ind + 2 };
                    let pack = matches!(
                        r.as_ref(),
                        Self::Atom(s) if s.len() <= 10 && col + 1 + atom_w(s) + tail_width <= MAX_COL
                    );
                    col = sep(out, col, step, pack);
                    col = r.render(out, step, col, tail_width, true, is_comp);
                }
            }
            _ => {
                out.push_str(flat);
                col += flat.len();
            }
        }
        if wrap {
            out.push(')');
            col += 1;
        }
        col
    }

    fn write_line(&self, out: &mut String, head: &str, ind: usize, suffix: &str) {
        out.push_str(head);
        if !head.contains('\n') && head.len() + 1 + self.flat().len() + suffix.len() <= MAX_COL {
            let _ = writeln!(out, " {}{suffix}", self.flat());
        } else {
            let _ = write!(out, "\n{:ind$}", "");
            self.render(out, ind, ind, suffix.len(), false, false);
            let _ = writeln!(out, "{suffix}");
        }
    }

    fn def(&self, out: &mut String, head: &str) {
        self.write_line(out, head, 2, "");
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
    if !ok {
        return Err(format!("invalid Lean module name: {module}").into());
    }
    if reserved {
        return Err(format!("reserved Lean module prefix: {module}").into());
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

    fn weight(&self, mut size: impl FnMut(usize) -> usize, skel: bool) -> usize {
        match *self {
            Self::Word(n, _) if skel && n >= 7 => 24,
            Self::Unary(_, c) => 1 + size(c),
            Self::Binary(_, l, r) => 1 + l.map_or(1, &mut size) + r.map_or(1, size),
            _ => 1,
        }
    }

    fn doc(
        &self,
        mut arg: impl FnMut(usize) -> Rc<Doc>,
        wit: impl FnOnce(usize) -> String,
        comp: &str,
    ) -> Rc<Doc> {
        match self {
            Self::Leaf(s) => Doc::atom(*s),
            Self::Witness(idx) => Doc::atom(wit(*idx)),
            Self::Word(n, lit) if *n >= 9 => {
                fn chunk_word(hex: &str) -> Rc<Doc> {
                    if hex.len() <= 64 {
                        Doc::atom(format!("0x{hex}#256"))
                    } else {
                        let (hi, lo) = hex.split_at(hex.len() / 2);
                        Doc::app("BitVec.append", chunk_word(hi), Some(chunk_word(lo)))
                    }
                }
                let hex = lit.strip_prefix("0x").unwrap_or(lit);
                Doc::app(format!(".word {n}"), chunk_word(hex), None)
            }
            Self::Word(n, lit) => Doc::atom(format!(".word {n} {lit}")),
            Self::Jet(j) => Doc::atom(format!(".jet {}", paren(j))),
            Self::Unary(op, c) => Doc::app(*op, arg(*c), None),
            Self::Binary(op, l, r) => {
                let fail = || Doc::atom(".fail .zero .zero");
                let head = if *op == ".comp" { comp } else { op };
                let (l, r) = (l.map_or_else(fail, &mut arg), r.map_or_else(fail, arg));
                Doc::app(head, l, Some(r))
            }
        }
    }
}

struct Node<'a> {
    raw: &'a CommitNode,
    kind: Kind,
}

fn build_dag(root: &CommitNode) -> Result<(Vec<Node<'_>>, String)> {
    if !root.arrow().source.is_unit() || !root.arrow().target.is_unit() {
        return Err("root arrow must be 1 ⊢ 1".into());
    }
    let zero_fail = Cmr::fail(FailEntropy::ZERO);
    let (mut nodes, mut wits, mut hidden, mut fails) = (Vec::new(), 0, 0, 0);
    let mut jets = BTreeSet::new();
    for item in root.post_order_iter::<InternalSharing>() {
        let raw = item.node;
        let kind = match raw.inner() {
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
        nodes.push(Node { raw, kind });
    }
    let jets = jets.into_iter().collect::<Vec<_>>().join(",");
    let stats = format!(
        "cmr={} nodes={} witnesses={wits} hidden_edges={hidden} fail_sites={fails} jets={jets}",
        root.cmr(),
        nodes.len()
    );
    Ok((nodes, stats))
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum CmrDep {
    Word(usize),
    Skel(usize),
}

fn write_cmr(out: &mut String, head: &str, rhs: &str, base: &[&str], deps: &BTreeSet<CmrDep>) {
    Doc::atom(rhs).write_line(out, head, 4, " := by");
    let mut line = format!("  simp only [{}", base.join(", "));
    for d in deps {
        let arg = match d {
            CmrDep::Word(k) => format!("cmr_w{k}"),
            CmrDep::Skel(k) => format!("cmr_s{k}"),
        };
        if line.len() + 3 + arg.len() > MAX_COL {
            let _ = writeln!(out, "{line},");
            line.replace_range(.., "    ");
        } else {
            line.push_str(", ");
        }
        line.push_str(&arg);
    }
    let tail = "]; decide +kernel";
    let end = if line.len() + tail.len() <= MAX_COL {
        tail
    } else {
        "]\n  decide +kernel"
    };
    let _ = writeln!(out, "{line}{end}");
}

struct SkelNode {
    size: usize,
    expr: Rc<Doc>,
    deps: BTreeSet<CmrDep>,
}

// Erase types and witnesses by merging equal-CMR subtrees; hoist shared/large nodes and wide
// words into `s{k}` definitions with standalone `cmr_s{k}` proofs, and isolate inline words in
// `cmr_w{k}` proofs to bound `decide +kernel`.
fn emit_skel(nodes: &[Node<'_>], ns: &str) -> (String, Vec<Rc<Doc>>) {
    let n = nodes.len();
    let (mut by_cmr, mut canon, mut uses) = (HashMap::new(), Vec::with_capacity(n), vec![0; n]);
    for (i, node) in nodes.iter().enumerate() {
        let u = *by_cmr.entry(node.raw.cmr()).or_insert(i);
        canon.push(u);
        if u == i {
            node.kind.kids().for_each(|c| uses[canon[c]] += 1);
        }
    }
    let root = canon[n - 1];
    let mut state: Vec<Option<SkelNode>> = Vec::with_capacity(n);
    let mut out =
        format!("import Simplicity2Lean\nopen Simplicity Simplicity2Lean\nnamespace {ns}\n\n");
    let (mut proofs, mut next_s, mut next_w) = (String::new(), 0usize, 0usize);
    for (i, node) in nodes.iter().enumerate() {
        if canon[i] != i {
            state.push(None);
            continue;
        }
        let get = |c: usize| state[canon[c]].as_ref().unwrap();
        let mut size = node.kind.weight(|c| get(c).size, true);
        let mut expr = node
            .kind
            .doc(|c| Rc::clone(&get(c).expr), |_| ".witness".into(), ".comp");
        let mut deps = BTreeSet::new();
        for c in node.kind.kids() {
            deps.extend(&get(c).deps);
        }
        if i != root && ((uses[i] >= 2 && size >= 8) || size >= 24) {
            let (k, name) = (next_s, format!("s{next_s}"));
            next_s += 1;
            expr.def(&mut out, &format!("def {name} : Skel ElementsJet :="));
            let head = format!("private theorem cmr_{name} : {name}.cmr ElementsJet.jetRoot =");
            let rhs = format!(".ofBitVec 0x{}#256", node.raw.cmr());
            let base: &[&str] = if matches!(node.kind, Kind::Word(..)) {
                &[&name, "Skel.cmr", "wordCmr_eq_fast"]
            } else {
                &[&name, "Skel.cmr"]
            };
            write_cmr(&mut proofs, &head, &rhs, base, &deps);
            (size, expr, deps) = (1, Doc::atom(name), BTreeSet::from([CmrDep::Skel(k)]));
        } else if let Kind::Word(w, ref lit) = node.kind {
            let head = format!("private theorem cmr_w{next_w} : Merkle.wordCmr {w} {lit} =");
            let rhs = format!(".ofBitVec 0x{}#256", node.raw.cmr());
            write_cmr(
                &mut proofs,
                &head,
                &rhs,
                &["wordCmr_eq_fast"],
                &BTreeSet::new(),
            );
            deps.insert(CmrDep::Word(next_w));
            next_w += 1;
        }
        state.push(Some(SkelNode { size, expr, deps }));
    }
    if !proofs.is_empty() {
        if next_s > 0 {
            out.push('\n');
        }
        let _ = writeln!(out, "{proofs}");
    }
    let root_s = state[root].as_ref().unwrap();
    let root_cmr = hash(nodes[root].raw.cmr().to_byte_array());
    let _ = writeln!(out, "def cmr : Simplicity.Hash256 := {root_cmr}\n");
    root_s.expr.def(&mut out, "def skel : Skel ElementsJet :=");
    out.push('\n');
    let head = "theorem skel_cmr : skel.cmr ElementsJet.jetRoot =";
    write_cmr(&mut out, head, "cmr", &["skel", "Skel.cmr"], &root_s.deps);
    let _ = writeln!(out, "\nend {ns}");
    let refs = canon
        .iter()
        .map(|&u| Rc::clone(&state[u].as_ref().unwrap().expr))
        .collect();
    (out, refs)
}

#[derive(Default)]
struct TyTable {
    uses: HashMap<Tmr, usize>,
    order: Vec<Final>,
    names: HashMap<Tmr, String>,
    comp_mids: std::collections::HashSet<Tmr>,
}

impl TyTable {
    fn visit(&mut self, t: &Final) {
        if t.as_word().is_some() || t.is_unit() {
            return;
        }
        let count = self.uses.entry(t.tmr()).or_insert(0);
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
            let oversized_mid =
                self.comp_mids.contains(&t.tmr()) && self.doc(&t).flat().len() + 24 > MAX_COL;
            if self.uses[&t.tmr()] >= 2 || oversized_mid {
                let name = format!("a{}", self.names.len());
                self.doc(&t)
                    .def(out, &format!("private abbrev {name} : Ty :="));
                self.names.insert(t.tmr(), name);
            }
        }
        if !self.names.is_empty() {
            out.push('\n');
        }
    }

    fn doc(&self, t: &Final) -> Rc<Doc> {
        if let Some(n) = t.as_word() {
            return Doc::atom(format!(".word {n}"));
        }
        if let Some(name) = self.names.get(&t.tmr()) {
            return Doc::atom(name.clone());
        }
        match t.bound() {
            CompleteBound::Unit => Doc::atom(".unit"),
            CompleteBound::Sum(a, b) => Doc::app(".sum", self.doc(a), Some(self.doc(b))),
            CompleteBound::Product(a, b) => Doc::app(".prod", self.doc(a), Some(self.doc(b))),
        }
    }
}

fn write_agree(
    out: &mut String,
    head: &str,
    skel: Rc<Doc>,
    call: &str,
    deps: &BTreeSet<(usize, bool)>,
) {
    Doc::app("Agree ElementsJet.jetRoot", skel, Some(Doc::atom(call)))
        .write_line(out, head, 4, " := by");
    if deps.is_empty() {
        out.push_str("  repeat constructor\n");
        return;
    }
    let mut cs: Vec<_> = deps
        .iter()
        .map(|&(k, w)| format!("| exact agree_t{k}{}", if w { " w" } else { "" }))
        .collect();
    cs.push("| constructor".into());
    let prefix = "  repeat first";
    let len = prefix.len() + cs.iter().map(|c| c.len() + 1).sum::<usize>();
    let sep = if len <= MAX_COL { " " } else { "\n    " };
    let _ = writeln!(out, "{prefix}{sep}{}", cs.join(sep));
}

struct LivePlan<'a> {
    size: usize,
    cut: bool,
    uses_w: bool,
    known_target: bool,
    middle: Option<&'a Final>,
}

fn plan_live<'a>(nodes: &'a [Node<'a>]) -> (Vec<LivePlan<'a>>, TyTable) {
    let (n, root) = (nodes.len(), nodes.len() - 1);
    let mut uses = vec![0; n];
    for node in nodes {
        node.kind.kids().for_each(|c| uses[c] += 1);
    }
    let (mut plan, mut tys) = (Vec::<LivePlan<'a>>::with_capacity(n), TyTable::default());
    for (i, node) in nodes.iter().enumerate() {
        let k = &node.kind;
        let size = k.weight(|c| plan[c].size, false);
        let cut = i != root && uses[i] >= 2 && size >= 8;
        let uses_w = matches!(k, Kind::Witness(_)) || k.kids().any(|c| plan[c].uses_w);
        let fixed =
            |j: usize| plan[j].cut || matches!(nodes[j].kind, Kind::Word(..) | Kind::Jet(_));
        // Lean elaborates `.comp l r` left-to-right; annotate `B` whenever neither `l`
        // (from its source) nor a fixed-type `r` pins the middle type.
        let middle = match *k {
            Kind::Binary(".comp", Some(l), Some(r)) if !plan[l].known_target && !fixed(r) => {
                Some(nodes[l].raw.arrow().target.as_ref())
            }
            _ => None,
        };
        let known_target = cut
            || match *k {
                Kind::Leaf(".iden" | ".unit") | Kind::Word(..) | Kind::Jet(_) => true,
                Kind::Unary(".take" | ".drop", c) => plan[c].known_target,
                Kind::Binary(".pair", Some(l), Some(r)) => {
                    plan[l].known_target && plan[r].known_target
                }
                Kind::Binary(".case", l, r) => {
                    l.is_some_and(|c| plan[c].known_target)
                        || r.is_some_and(|c| plan[c].known_target)
                }
                Kind::Binary(".comp", _, Some(r)) => plan[r].known_target,
                _ => false,
            };
        let arrow = node.raw.arrow();
        if let Some(mid) = middle {
            tys.comp_mids.insert(mid.tmr());
            tys.visit(mid);
        }
        if cut {
            tys.visit(&arrow.source);
        }
        if cut || matches!(k, Kind::Witness(_)) {
            tys.visit(&arrow.target);
        }
        plan.push(LivePlan {
            size: if cut { 1 } else { size },
            cut,
            uses_w,
            known_target,
            middle,
        });
    }
    (plan, tys)
}

fn emit_witness(out: &mut String, nodes: &[Node<'_>], tys: &TyTable) {
    out.push_str("structure Witness where\n");
    let suffix = " : Ty).Sem";
    for node in nodes {
        if let Kind::Witness(idx) = node.kind {
            let prefix = format!("  w{idx} : (");
            out.push_str(&prefix);
            tys.doc(&node.raw.arrow().target).render(
                out,
                4,
                prefix.len(),
                suffix.len(),
                false,
                false,
            );
            let _ = writeln!(out, "{suffix}");
        }
    }
    out.push('\n');
}

fn emit_live(nodes: &[Node<'_>], skel_refs: &[Rc<Doc>], module: &str, ns: &str) -> String {
    let (plan, mut tys) = plan_live(nodes);
    let mut out =
        format!("import {module}.Skel\nopen Simplicity Simplicity2Lean\nnamespace {ns}\n\n");
    tys.emit_abbrevs(&mut out);
    emit_witness(&mut out, nodes, &tys);

    let (mut rendered, mut next_id) =
        (Vec::<(Rc<Doc>, BTreeSet<_>)>::with_capacity(nodes.len()), 0);
    for (i, (node, p)) in nodes.iter().zip(&plan).enumerate() {
        let comp = p
            .middle
            .map(|mid| format!(".comp (B := {})", tys.doc(mid).flat()));
        let mut expr = node.kind.doc(
            |c| Rc::clone(&rendered[c].0),
            |idx| format!(".witness w.w{idx}"),
            comp.as_deref().unwrap_or(".comp"),
        );
        let mut deps = BTreeSet::new();
        for c in node.kind.kids() {
            deps.extend(&rendered[c].1);
        }
        if p.cut {
            let (k, arrow) = (next_id, node.raw.arrow());
            next_id += 1;
            let (src, tgt) = (tys.doc(&arrow.source), tys.doc(&arrow.target));
            let sig = Doc::app("Term ElementsJet", src, Some(tgt));
            let (param, call) = if p.uses_w {
                (" (w : Witness)", format!("t{k} w"))
            } else {
                ("", format!("t{k}"))
            };
            let mut hdr = String::new();
            sig.write_line(&mut hdr, &format!("private def t{k}{param} :"), 4, " :=");
            expr.def(&mut out, hdr.trim_end_matches('\n'));
            let head = format!("private theorem agree_t{k}{param} :");
            write_agree(&mut out, &head, Rc::clone(&skel_refs[i]), &call, &deps);
            (expr, deps) = (Doc::atom(call), BTreeSet::from([(k, p.uses_w)]));
        }
        rendered.push((expr, deps));
    }
    if next_id > 0 {
        out.push('\n');
    }
    let root = nodes.len() - 1;
    let binder = if plan[root].uses_w { "w" } else { "_w" };
    let head = format!("def prog ({binder} : Witness) : Term ElementsJet .unit .unit :=");
    rendered[root].0.def(&mut out, &head);
    out.push('\n');
    let head = "theorem prog_agree (w : Witness) :";
    write_agree(
        &mut out,
        head,
        Doc::atom("skel"),
        "prog w",
        &rendered[root].1,
    );
    let _ = writeln!(out, "\nend {ns}");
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
