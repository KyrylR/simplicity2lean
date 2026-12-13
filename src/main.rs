#![forbid(unsafe_code)]

use std::collections::{BTreeSet, HashMap, HashSet};
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;

use simplicity::base64::{engine::general_purpose::STANDARD, Engine};
use simplicity::dag::{DagLike, InternalSharing};
use simplicity::jet::Elements;
use simplicity::node::Inner::*;
use simplicity::types::{CompleteBound, Final};
use simplicity::{BitIter, Cmr, CommitNode, FailEntropy, Tmr};

mod proof;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const MAX_COL: usize = 104;

const USAGE: &str = "\
Usage:
  simplicity2lean cmr <program>
  simplicity2lean extract <program> --module <module> --out-dir <dir>
  simplicity2lean verify <module> --proof <file> [--policy <Policy.lean>]
      [--program <program>] [--cmr <hex>]

Programs are base64 or plain-text simc output. Use - for stdin.
Extract writes Program.base64, Skel.lean and Live.lean. Verification uses a reviewed Lean policy.
For Examples.Demo the defaults are lean/Examples/Demo/{Program.base64,Policy.lean}.
With --cmr alone, no program is read. With --program and --cmr, they must match.
Verification needs Bash, Git, tar, Elan with Lean 4.35.0, and sha256sum or shasum.
Only run reviewed policies in a trusted directory. Supply third-party proofs as data.";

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
        [_, f] if f == "--help" || f == "-h" => println!("{USAGE}"),
        [f] if f == "--version" || f == "-V" => {
            println!("simplicity2lean {}", env!("CARGO_PKG_VERSION"));
        }
        [sub, input] if sub == "cmr" => println!("{}", read_program(Path::new(input))?.root.cmr()),
        [sub, module, flags @ ..] if sub == "verify" => {
            let module = module.to_str().ok_or("module name must be valid UTF-8")?;
            proof::verify(module, flags)?;
        }
        [sub, input, mf, module, of, dir]
            if sub == "extract" && mf == "--module" && of == "--out-dir" && !dir.is_empty() =>
        {
            let module = module.to_str().ok_or("module name must be valid UTF-8")?;
            let program = read_program(Path::new(input))?;
            let (skel, live, stats) = extract(&program.root, module)?;

            write_outputs(Path::new(dir), &skel, &live, &program.encoded)?;
            eprintln!("{stats}");
        }
        _ => return Err(USAGE.into()),
    }

    Ok(())
}

fn extract(root: &CommitNode, module: &str) -> Result<(String, String, String)> {
    let ns = validate_module(module)?;
    let (nodes, summary) = build_dag(root)?;

    let (skel, skel_refs) = emit_skel(&nodes, &ns);
    let live = emit_live(&nodes, &skel_refs, module, &ns);

    Ok((skel, live, summary))
}

fn validate_module(module: &str) -> Result<String> {
    let ok = module.split('.').all(|s| {
        s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && s != "_"
            && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    });

    match (ok, module.split('.').next()) {
        (false, _) => Err(format!("invalid Lean module name: {module}").into()),
        (
            _,
            Some(
                "Init" | "Std" | "Lean" | "Lake" | "Simplicity" | "SimplicityCore"
                | "Simplicity2Lean",
            ),
        ) => Err(format!("reserved Lean module prefix: {module}").into()),
        _ if module.contains('.') => Ok(module.to_owned()),
        _ => Ok(format!("«{module}»")),
    }
}

struct Program {
    root: Arc<CommitNode>,
    encoded: String,
}

fn read_program(path: &Path) -> Result<Program> {
    let data = if path == Path::new("-") {
        io::read_to_string(io::stdin())?
    } else {
        fs::read_to_string(path)
            .map_err(|e| format!("cannot read program {}: {e}", path.display()))?
    };
    parse_program(&data)
}

fn parse_program(data: &str) -> Result<Program> {
    let section = |hdr: &str| -> Result<Option<&str>> {
        let mut lines = data.lines().map(str::trim);
        if !lines.any(|l| l == hdr) {
            return Ok(None);
        }

        let payload = lines
            .next()
            .filter(|s| !s.is_empty() && !s.ends_with(':'))
            .ok_or_else(|| format!("missing payload after {hdr}"))?;

        if lines.any(|l| l == hdr) {
            return Err(format!("multiple {hdr} blocks").into());
        }

        Ok(Some(payload))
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

    Ok(Program {
        root,
        encoded: format!("{b64}\n"),
    })
}

// Stage a complete extraction. Preserve the previous set on a failed rename.
fn write_outputs(dir: &Path, skel: &str, live: &str, program: &str) -> Result<()> {
    let files = [
        ("Skel.lean", skel),
        ("Live.lean", live),
        ("Program.base64", program),
    ];
    fs::create_dir_all(dir)?;
    let stage = dir.join(".simplicity2lean.tmp");
    fs::create_dir(&stage)?;

    let mut undo = Vec::new();
    let mut install = || -> io::Result<()> {
        for (name, data) in files {
            fs::write(stage.join(name), data)?;
        }
        for (name, _) in files {
            let dest = dir.join(name);
            if dest.is_dir() {
                return Err(io::Error::other(format!("{name} target is a directory")));
            }
            let backup = stage.join(format!("{name}.old"));
            let prior = match fs::rename(&dest, &backup) {
                Ok(()) => Some(backup),
                Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                Err(e) => return Err(e),
            };
            undo.push((dest.clone(), prior));
            fs::rename(stage.join(name), &dest)?;
        }
        Ok(())
    };

    if let Err(err) = install() {
        for (dest, prior) in undo.into_iter().rev() {
            let result = match prior {
                Some(backup) => fs::rename(backup, dest),
                None if dest.try_exists()? => fs::remove_file(dest),
                None => Ok(()),
            };
            result.map_err(|e| {
                format!(
                    "{err} (rollback failed: {e}, backups in {})",
                    stage.display()
                )
            })?;
        }
        fs::remove_dir_all(stage)?;
        return Err(err.into());
    }
    fs::remove_dir_all(stage)?;
    Ok(())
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
                    match hex.len() {
                        ..=64 => Doc::atom(format!("0x{hex}#256")),
                        len => {
                            let (hi, lo) = hex.split_at(len / 2);
                            Doc::app("BitVec.append", chunk_word(hi), Some(chunk_word(lo)))
                        }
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
                let head = match *op {
                    ".comp" => comp,
                    op => op,
                };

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

fn jet(name: &str) -> Result<String> {
    let mut parts = name.split('_');
    let family = parts.next().unwrap();
    let op = parts.fold(family.to_owned(), |mut acc, p| {
        let mut ch = p.chars();
        if let Some(c) = ch.next() {
            acc.push(c.to_ascii_uppercase());
            acc.push_str(ch.as_str());
        }
        acc
    });

    let core = match (family, name) {
        ("broken", _) => return Err(format!("deprecated jet {name}").into()),
        ("div", "div_mod_128_64") => ".scalar .divMod128_64".into(),
        ("parse", _) => format!(".scalar .{op}"),
        ("sha" | "verify" | "tapdata", _) => match name.strip_prefix("sha_256_ctx_8_add_") {
            Some(n) if !n.starts_with("buffer") => format!(".sha256Ctx8Add .b{n}"),
            _ => format!(".{op}"),
        },
        ("eq", "eq_256") => ".eq256".into(),
        ("fe" | "scalar", _) => format!(".secp .{op}"),
        (
            "ge" | "gej" | "decompress" | "scale" | "generate" | "swu" | "hash" | "linear"
            | "point" | "bip",
            _,
        )
        | ("check", "check_sig_verify") => format!(".curve .{op}"),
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

    // Reserve `tail_width` columns on the last line to keep the result within `MAX_COL`.
    // `par` wraps compound terms in parentheses and `chain` aligns right-nested `.comp` calls.
    fn render(
        &self,
        out: &mut String,
        ind: usize,
        mut col: usize,
        mut tail_width: usize,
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
        if wrap {
            out.push('(');
            col += 1;
            tail_width += 1;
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

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum CmrDep {
    Word(usize),
    Skel(usize),
}

struct SkelNode {
    size: usize,
    expr: Rc<Doc>,
    deps: BTreeSet<CmrDep>,
}

// Merge subtrees with the same CMR to erase types and witnesses.
// Give shared or large nodes and wide words their own `s{k}` definitions and `cmr_s{k}` proofs.
// Prove `cmr_w{k}` separately for inline words to limit the work of `decide +kernel`.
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

        let rhs = || format!(".ofBitVec 0x{}#256", node.raw.cmr());
        match &node.kind {
            kind if i != root && ((uses[i] >= 2 && size >= 8) || size >= 24) => {
                let (k, name) = (next_s, format!("s{next_s}"));
                next_s += 1;

                expr.def(&mut out, &format!("def {name} : Skel ElementsJet :="));

                let head = format!("private theorem cmr_{name} : {name}.cmr ElementsJet.jetRoot =");
                let base: &[&str] = match kind {
                    Kind::Word(..) => &[&name, "Skel.cmr", "wordCmr_eq_fast"],
                    _ => &[&name, "Skel.cmr"],
                };
                write_cmr(&mut proofs, &head, &rhs(), base, &deps);

                (size, expr, deps) = (1, Doc::atom(name), BTreeSet::from([CmrDep::Skel(k)]));
            }
            Kind::Word(w, lit) => {
                let head = format!("private theorem cmr_w{next_w} : Merkle.wordCmr {w} {lit} =");
                write_cmr(&mut proofs, &head, &rhs(), &["wordCmr_eq_fast"], &deps);

                deps.insert(CmrDep::Word(next_w));
                next_w += 1;
            }
            _ => {}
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

#[derive(Default)]
struct TyTable {
    uses: HashMap<Tmr, usize>,
    order: Vec<Final>,
    names: HashMap<Tmr, String>,
    comp_mids: HashSet<Tmr>,
}

impl TyTable {
    fn visit(&mut self, t: &Final) {
        if t.as_word().is_some() || t.is_unit() {
            return;
        }

        let count = self.uses.entry(t.tmr()).or_default();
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
            let id = t.tmr();
            let shared = self.uses[&id] >= 2;
            if !shared && !self.comp_mids.contains(&id) {
                continue;
            }

            let doc = self.doc(&t);
            if shared || doc.flat().len() + 24 > MAX_COL {
                let name = format!("a{}", self.names.len());
                doc.def(out, &format!("private abbrev {name} : Ty :="));
                self.names.insert(id, name);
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
        // Lean elaborates `.comp l r` from left to right.
        // Annotate `B` when neither the source of `l` nor a fixed type for `r` determines it.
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
                Kind::Binary(".case", ..) => k.kids().any(|c| plan[c].known_target),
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

fn emit_witness(out: &mut String, nodes: &[Node<'_>], tys: &TyTable) {
    out.push_str("structure Witness where\n");
    let suffix = " : Ty).Sem";

    for node in nodes {
        let Kind::Witness(idx) = node.kind else {
            continue;
        };

        let prefix = format!("  w{idx} : (");
        out.push_str(&prefix);
        tys.doc(&node.raw.arrow().target)
            .render(out, 4, prefix.len(), suffix.len(), false, false);
        let _ = writeln!(out, "{suffix}");
    }

    out.push('\n');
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

#[cfg(test)]
mod tests;
