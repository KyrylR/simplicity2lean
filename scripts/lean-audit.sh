#!/usr/bin/env bash
# The audit reads data only. Lake builds still execute build-time code, and
# .olean deserialization assumes well-formed binaries. For untrusted contract
# proofs, build the contract in an isolated sandbox (with this repo, scripts,
# toolchain, and kernel read-only), copy only the untrusted contract .olean
# files (never Policy.olean) into a clean workspace holding the reviewed
# Policy.lean, and invoke this script with --no-build.
set -euo pipefail
export LC_ALL=C
export LEAN_ABORT_ON_PANIC=1
export LAKE_ARTIFACT_CACHE=false
unset LAKE_CACHE_DIR

# Pinned SHA-256 over the sorted on-disk digests of all simplicity-spec Lean
# sources and spec manifests at c4b055fff75c9042ac90f344a38965d16e0813b0.
SPEC_REV="c4b055fff75c9042ac90f344a38965d16e0813b0"
SPEC_TREE_SHA256="d2a0bbf900778c8e6cf99f1a5a429d6f7ed757b6effc654725ff2240d40af5be"
DIGEST=(sha256sum); command -v sha256sum >/dev/null || DIGEST=(shasum -a 256)

die() { printf 'error: %s\n' "$*" >&2; exit 1; }

usage() {
    printf '%s\n' "usage: lean-audit.sh [--no-build] <lean-dir>" \
        "       lean-audit.sh verify [--no-build] <lean-dir> <theorem> <cmr-hex>" >&2
    exit 1
}

assert_empty() {
    local msg=$1 hit; shift
    hit=$(find "$@" -print -quit)
    [[ -z $hit ]] || die "$msg: $hit"
}

check_rel_no_symlink() {
    local rel cur
    for rel in "$@"; do
        cur=$PWD
        while [[ $rel == */* ]]; do
            cur+="/${rel%%/*}"; rel=${rel#*/}
            [[ ! -L "$cur" ]] || die "forbidden symlink: $cur"
        done
        [[ ! -L "$cur/$rel" ]] || die "forbidden symlink: $cur/$rel"
    done
}

check_spec_checkout() {
    local manifest_rev sha f files=()
    manifest_rev=$(sed -n 's/.*"rev":[[:space:]]*"\([0-9a-f]\{40\}\)".*/\1/p' "$PWD/lake-manifest.json")
    [[ $manifest_rev == "$SPEC_REV" ]] ||
        die "lake-manifest.json rev ($manifest_rev) does not match pinned SPEC_REV ($SPEC_REV)"
    [[ ! -L "$spec_repo" && -d "$spec_src" && -d "$spec_pkg" ]] ||
        die "missing or invalid simplicity-spec checkout: $spec_repo"
    assert_empty "forbidden symlink in simplicity-spec sources" "$spec_src" -type l
    assert_empty "forbidden symlink in simplicity-spec package" "$spec_pkg" -maxdepth 1 -type l
    while IFS= read -r f; do files+=("$f"); done < <(
        cd -- "$spec_repo" && find rust/crates/core/proofs/lean -type f -name '*.lean' | sort
    )
    [[ ${#files[@]} -gt 0 ]] || die "no simplicity-spec source files found"
    files+=(rust/crates/core/proofs/spec/{lake-manifest.json,lakefile.toml,lean-toolchain})
    sha=$(cd -- "$spec_repo" && "${DIGEST[@]}" "${files[@]}" | "${DIGEST[@]}") ||
        die "failed to hash simplicity-spec sources"
    [[ ${sha%% *} == "$SPEC_TREE_SHA256" ]] ||
        die "simplicity-spec sources do not match pinned SHA-256 (${sha%% *} != $SPEC_TREE_SHA256)"
}

snapshot_trusted_artifacts() {
    local tc_lib f files=(
        "$script_path" "$lean_bin" "$lake_bin" "$checker_bin"
        "$PWD/lakefile.toml" "$PWD/lake-manifest.json" "$PWD/lean-toolchain"
        "$PWD/Simplicity2Lean.lean" "$spec_pkg/lakefile.toml" "$spec_src/SimplicityCore/Spec.lean"
        "$lib/Simplicity2Lean.olean" "$spec/SimplicityCore/Spec.olean"
        "$init_dir/Init.olean" "$init_dir/Std.olean" "$init_dir/Lean.olean"
        ${policy_rel:+"$PWD/${policy_rel}.lean" "$lib/${policy_rel}.olean"}
    )
    for f in "${files[@]}"; do [[ -f "$f" ]] || die "missing trusted file: $f"; done
    tc_lib=$(dirname -- "$init_dir") || return 1
    for f in "$init_dir"/{Init,Std,Lean}{.olean.server,.olean.private,.ir}; do
        if [[ -f "$f" || -L "$f" ]]; then files+=("$f"); fi
    done
    {
        "${DIGEST[@]}" "${files[@]}" &&
        find "$tc_lib" -maxdepth 2 \( -type f -o -type l \) \
            \( -name '*.dylib' -o -name '*.so' -o -name '*.so.*' \) -exec "${DIGEST[@]}" {} + &&
        find "$PWD/Simplicity2Lean" "$spec_src/SimplicityCore/Spec" \
            \( -type f -o -type l \) -name '*.lean' -exec "${DIGEST[@]}" {} + &&
        find "$lib/Simplicity2Lean" "$spec/SimplicityCore/Spec" "$init_dir"/{Init,Std,Lean} \
            \( -type f -o -type l \) \
            \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \) \
            -exec "${DIGEST[@]}" {} +
    } | sort
}

check_workspace_hygiene() {
    local sr=".lake/packages/simplicity-spec/rust/crates/core/proofs" d p
    check_rel_no_symlink .lake/build/lib/lean .lake/build/ir \
        "$sr/spec/.lake/build/lib/lean" "$sr/spec/.lake/build/ir" "$sr/spec/lakefile.toml" \
        "$sr/lean/SimplicityCore/Spec.lean" "$sr/lean/SimplicityCore/Spec" \
        lakefile.toml lake-manifest.json lean-toolchain Simplicity2Lean.lean Simplicity2Lean \
        ${policy_rel:+"$policy_rel" "${policy_rel}.lean"}
    for d in "$lib" "$spec"; do
        for p in "$d"/{Init,Std,Lean,Lake}{,.olean,.olean.server,.olean.private,.ir,.ilean,.trace,.ltar}; do
            [[ ! -L "$p" && ! -e "$p" ]] || die "forbidden shadowing artifact: $p"
        done
        if [[ -d "$d" ]]; then
            assert_empty "forbidden extra olean/ir part" "$d" \
                \( -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \)
        fi
    done
    for d in "$lib" "$ir" "$spec" "$spec_ir" "$PWD/Simplicity2Lean" "$spec_src/SimplicityCore"; do
        if [[ -d "$d" ]]; then assert_empty "forbidden symlink in lean workspace" "$d" -type l; fi
    done
}

discover_modules() {
    local root
    for root in Simplicity2Lean Examples; do
        if [[ -f "$root.lean" ]]; then echo "$root"; fi
        if [[ -d "$root" ]]; then find "$root" -type f -name '*.lean' | sed 's/\.lean$//;s|/|.|g' | sort; fi
    done
}

# Keep the heredoc in a top-level function for stock macOS Bash 3.2 compatibility
# while ensuring bash parses the entire script into memory before Phase 2 runs.
run_audit() {
    lake env lean -DwarningAsError=true --stdin --run - "$lib" "$spec" "$mods" "$thm" "$cmr" <<'LEAN'
import Lean
open Lean

local macro "ensure " c:term ", " msg:term : doElem =>
  `(doElem| unless $c do throw (IO.userError $msg))

private def trustedPrefix (m : Name) : Bool := [`Init, `SimplicityCore, `Simplicity2Lean].any (·.isPrefixOf m)
private def isPrintableAscii (c : Char) : Bool := 32 ≤ c.val && c.val ≤ 126
-- Single-line printable ASCII only so embedded newlines cannot forge verdict lines on stderr.
private def sanitizeErr (s : String) : String :=
  String.ofList (s.toList.map fun c => if isPrintableAscii c then c else '?')
private def sanitizeLine (s : String) : IO String := do
  ensure s.all isPrintableAscii, "forbidden non-ASCII or control character in audit output"
  return s
private def emitLine (tag line : String) : IO Unit := do IO.println s!"{tag} {← sanitizeLine line}"

-- Require strict ASCII identifier components (rejecting guillemets, _hyg unescaping,
-- dots inside components, and control characters) and return relative path segments.
private def plainModuleParts (n : Name) : Option (List String) := go n []
where
  go : Name → List String → Option (List String)
    | .anonymous, acc => some acc
    | .str p s, acc => match s.toList with
      | c :: cs =>
        if s != "_" && ((c.isAlpha && c.val < 128) || c == '_') &&
           cs.all (fun x => (x.isAlphanum && x.val < 128) || x == '_')
        then go p (s :: acc) else none
      | [] => none
    | .num _ _, _ => none

-- Canonical primitive & AST reconstruction:
-- 1. Every Nat, String, UInt32, Bool, BinderInfo, DefinitionSafety, and ReducibilityHints
--    is canonicalized through fresh values (closing non-canonical GMP bignums, invalid UTF-8,
--    and non-canonical enum tags).
-- 2. Leaf nodes (.anonymous, .zero, .bvar, .lit) are never memoized, and cached Name.hash,
--    Level.data, and Expr.data words are verified against freshly built nodes before replay.
@[noinline] private def canonNat (n : Nat) : IO Nat := do
  let s := toString n
  let some n' := s.toNat? | throw <| IO.userError "non-canonical Nat"
  ensure n' == n && n' ≤ n && n ≤ n' && n - n' == 0 && n' - n == 0 && toString n' == s, "non-canonical Nat"
  return n'

@[noinline] private def canonString (s : String) : IO String := do
  let bytes := s.toUTF8
  let some s' := String.fromUTF8? bytes | throw <| IO.userError "invalid UTF-8 String"
  ensure s' == s && s'.toUTF8 == bytes, "non-canonical String"
  return s'

@[noinline] private def canonUInt32 (u : UInt32) : IO UInt32 := do
  let n ← canonNat u.toNat
  ensure n < 4294967296, "non-canonical UInt32"
  return UInt32.ofNat n

@[noinline] private def canonBool (b : Bool) : IO Bool :=
  match b.toNat with
  | 0 => pure false
  | 1 => pure true
  | _ => throw <| IO.userError "non-canonical Bool"

private def canonIsUnsafe (b : Bool) : IO Bool := do
  let b' ← canonBool b; ensure !b', "forbidden unsafe declaration"; return b'

@[noinline] private def canonBinderInfo (bi : BinderInfo) : IO BinderInfo :=
  match bi.toUInt64 with
  | 0 => pure .default
  | 1 => pure .implicit
  | 2 => pure .strictImplicit
  | 3 => pure .instImplicit
  | _ => throw <| IO.userError "non-canonical BinderInfo"

@[noinline] private def canonSafety (s : DefinitionSafety) : IO DefinitionSafety :=
  match s.ctorIdx with
  | 1 => pure .safe
  | 2 => pure .partial
  | _ => throw <| IO.userError "forbidden unsafe DefinitionSafety"

@[noinline] private def canonHints : ReducibilityHints → IO ReducibilityHints
  | .regular h => return .regular (← canonUInt32 h)
  | h => match h.ctorIdx with
    | 0 => pure .opaque
    | 1 => pure .abbrev
    | _ => throw <| IO.userError "non-canonical ReducibilityHints"

@[noinline] private def freshAnon (_ : Unit) : Name := .anonymous
@[noinline] private def freshLevelZero (_ : Unit) : Level := .zero

private def exprEq (a b : Expr) : Bool := a.data == b.data && Expr.equal a b

private structure Raw (α : Type) where val : α
private instance : Hashable (Raw Name) where hash k := k.val.hash
private instance : BEq (Raw Name) where beq a b := a.val.hash == b.val.hash && a.val == b.val
private instance : Hashable (Raw Level) where hash k := k.val.data.hash
private instance : BEq (Raw Level) where beq a b := a.val.data == b.val.data && a.val == b.val
private instance : Hashable (Raw Expr) where hash k := k.val.data.hash
private instance : BEq (Raw Expr) where beq a b := exprEq a.val b.val

private structure RebuildState where
  names : Std.HashMap (Raw Name) Name := {}
  levels : Std.HashMap (Raw Level) Level := {}
  exprs : Std.HashMap (Raw Expr) Expr := {}

private abbrev RebuildM := StateT RebuildState IO

@[inline] private def memoCheck (lookup : RebuildState → Raw α → Option α)
    (insert : Raw α → α → RebuildM Unit) (ok : α → α → Bool) (msg : α → String)
    (x : α) (build : Unit → RebuildM α) : RebuildM α := do
  let k : Raw α := ⟨x⟩
  if let some r := lookup (← get) k then return r
  let r ← build ()
  ensure ok r x, msg r
  insert k r
  return r

private partial def rebuildName : Name → RebuildM Name
  | n@(.anonymous) => do
    let r := freshAnon (); ensure r.hash == n.hash, "forged Name.anonymous hash"; return r
  | n => memoCheck (·.names.get? ·) (fun k v => modify fun st => { st with names := st.names.insert k v })
      (·.hash == ·.hash) (s!"forged Name.hash in {·}") n fun () => match n with
      | .str p s => return .str (← rebuildName p) (← canonString s)
      | .num p i => return .num (← rebuildName p) (← canonNat i)
      | _ => throw <| IO.userError "unreachable"

private partial def rebuildLevel : Level → RebuildM Level
  | u@(.zero) => do
    let r := freshLevelZero (); ensure r.data == u.data, "forged Level.zero data"; return r
  | .mvar _ => throw <| IO.userError "forbidden Level.mvar in declaration"
  | u => memoCheck (·.levels.get? ·) (fun k v => modify fun st => { st with levels := st.levels.insert k v })
      (·.data == ·.data) (s!"forged Level.data in {·}") u fun () => match u with
      | .succ v => return .succ (← rebuildLevel v)
      | .max v w => return .max (← rebuildLevel v) (← rebuildLevel w)
      | .imax v w => return .imax (← rebuildLevel v) (← rebuildLevel w)
      | .param n => return .param (← rebuildName n)
      | _ => throw <| IO.userError "unreachable"

private partial def rebuildExpr : Expr → RebuildM Expr
  | e@(.bvar i) => do checkLeaf (.bvar (← canonNat i)) e "forged Expr.bvar data"
  | e@(.lit (.natVal v)) => do checkLeaf (.lit (.natVal (← canonNat v))) e "forged Expr.lit data"
  | e@(.lit (.strVal s)) => do checkLeaf (.lit (.strVal (← canonString s))) e "forged Expr.lit data"
  | .fvar _ => throw <| IO.userError "forbidden Expr.fvar in declaration"
  | .mvar _ => throw <| IO.userError "forbidden Expr.mvar in declaration"
  | e => memoCheck (·.exprs.get? ·) (fun k v => modify fun st => { st with exprs := st.exprs.insert k v })
      (·.data == ·.data) (fun _ => "forged Expr.data in declaration") e fun () => match e with
      | .sort u => return .sort (← rebuildLevel u)
      | .const n us => return .const (← rebuildName n) (← us.mapM rebuildLevel)
      | .app f a => return .app (← rebuildExpr f) (← rebuildExpr a)
      | .lam n t b bi =>
        return .lam (← rebuildName n) (← rebuildExpr t) (← rebuildExpr b) (← canonBinderInfo bi)
      | .forallE n t b bi =>
        return .forallE (← rebuildName n) (← rebuildExpr t) (← rebuildExpr b) (← canonBinderInfo bi)
      | .letE n t v b nd =>
        return .letE (← rebuildName n) (← rebuildExpr t) (← rebuildExpr v)
          (← rebuildExpr b) (← canonBool nd)
      | .mdata _ b => return .mdata MData.empty (← rebuildExpr b)
      | .proj s i b => return .proj (← rebuildName s) (← canonNat i) (← rebuildExpr b)
      | _ => throw <| IO.userError "unreachable"
where
  @[inline] checkLeaf (r e : Expr) (msg : String) : RebuildM Expr := do
    ensure r.data == e.data, msg; return r

private def rebuildVal (v : ConstantVal) : RebuildM ConstantVal := do
  return { name := ← rebuildName v.name, levelParams := ← v.levelParams.mapM rebuildName
           type := ← rebuildExpr v.type }

private def rebuildConstantInfo : ConstantInfo → RebuildM ConstantInfo
  | .thmInfo v => return .thmInfo {
      toConstantVal := ← rebuildVal v.toConstantVal, value := ← rebuildExpr v.value
      all := ← v.all.mapM rebuildName }
  | .defnInfo v => return .defnInfo {
      toConstantVal := ← rebuildVal v.toConstantVal, value := ← rebuildExpr v.value
      hints := ← canonHints v.hints, safety := ← canonSafety v.safety, all := ← v.all.mapM rebuildName }
  | .inductInfo v => return .inductInfo {
      toConstantVal := ← rebuildVal v.toConstantVal
      numParams := ← canonNat v.numParams, numIndices := ← canonNat v.numIndices
      all := ← v.all.mapM rebuildName, ctors := ← v.ctors.mapM rebuildName
      numNested := ← canonNat v.numNested, isRec := ← canonBool v.isRec
      isUnsafe := ← canonIsUnsafe v.isUnsafe, isReflexive := ← canonBool v.isReflexive }
  | .ctorInfo v => return .ctorInfo {
      toConstantVal := ← rebuildVal v.toConstantVal, induct := ← rebuildName v.induct
      cidx := ← canonNat v.cidx, numParams := ← canonNat v.numParams
      numFields := ← canonNat v.numFields, isUnsafe := ← canonIsUnsafe v.isUnsafe }
  | .recInfo v => do
    let rules ← v.rules.mapM fun r => do
      return { ctor := ← rebuildName r.ctor, nfields := ← canonNat r.nfields, rhs := ← rebuildExpr r.rhs }
    return .recInfo {
      toConstantVal := ← rebuildVal v.toConstantVal, all := ← v.all.mapM rebuildName
      numParams := ← canonNat v.numParams, numIndices := ← canonNat v.numIndices
      numMotives := ← canonNat v.numMotives, numMinors := ← canonNat v.numMinors
      rules, k := ← canonBool v.k, isUnsafe := ← canonIsUnsafe v.isUnsafe }
  | ci => throw <| IO.userError s!"forbidden declaration kind for {ci.name}"

-- Compare every field of a rebuilt ConstantInfo against the C++ kernel's replayed one,
-- using exact Expr.equal + cached Expr.data equality without redundant Expr.eqv passes.
private def valEq (a b : ConstantVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && exprEq a.type b.type

private def constantInfoEq : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => valEq a.toConstantVal b.toConstantVal && exprEq a.value b.value && a.all == b.all
  | .defnInfo a, .defnInfo b =>
    valEq a.toConstantVal b.toConstantVal && exprEq a.value b.value &&
    a.hints == b.hints && a.safety == b.safety && a.all == b.all
  | .inductInfo a, .inductInfo b =>
    valEq a.toConstantVal b.toConstantVal && a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
    a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    valEq a.toConstantVal b.toConstantVal && a.induct == b.induct && a.cidx == b.cidx &&
    a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
    valEq a.toConstantVal b.toConstantVal && a.all == b.all && a.numParams == b.numParams &&
    a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
    a.k == b.k && a.isUnsafe == b.isUnsafe &&
    a.rules.isEqv b.rules fun x y => x.ctor == y.ctor && x.nfields == y.nfields && exprEq x.rhs y.rhs
  | _, _ => false

private abbrev DeclTable := Std.HashMap Name (Name × ConstantInfo)

private def ownerOf (decls : DeclTable) (c : Name) : IO Name := do
  let some (m, _) := decls.get? c | throw <| IO.userError s!"missing owner for {c}"
  return m

-- Lean emits a partial _unsafe_rec helper for safe recursive definitions.
private def isAllowedPartial (kenv : Kernel.Environment) (c : Name) : Bool :=
  (c matches .str _ "_unsafe_rec") &&
    match kenv.find? c.getPrefix with | some (.defnInfo d) => d.safety == .safe | _ => false

private def constDeps (info : ConstantInfo) : Array Name :=
  let base := info.getUsedConstantsAsSet.toArray
  match info with
  | .recInfo r => r.rules.foldl (fun acc rule => acc ++ rule.rhs.getUsedConstants) base
  | _ => base

private def checkInfo (kenv : Kernel.Environment) (m c : Name) (info : ConstantInfo) : IO (Array Name) := do
  if info matches .axiomInfo _ then
    ensure (`Init).isPrefixOf m && [``propext, ``Classical.choice, ``Quot.sound].contains c,
      s!"{m}: forbidden axiom {c}"
  unless (`Init).isPrefixOf m do
    ensure !info.isUnsafe, s!"{m}: forbidden unsafe declaration {c}"
    ensure !(info matches .opaqueInfo _), s!"{m}: forbidden opaque {c}"
    ensure !(info matches .quotInfo _), s!"{m}: forbidden quotInfo outside Init {c}"
    if info.isPartial then ensure isAllowedPartial kenv c, s!"{m}: forbidden partial definition {c}"
  return constDeps info

private def walkDecls (roots : Array Name) (init : α) (visit : α → Name → IO (α × Array Name)) : IO α := do
  let mut work := roots; let mut seen : NameHashSet := {}; let mut acc := init
  while !work.isEmpty do
    let c := work.back!; work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let (acc', deps) ← visit acc c; acc := acc'
    for dep in deps do unless seen.contains dep do work := work.push dep
  return acc

private def auditDecls (decls : DeclTable) (kenv : Kernel.Environment) (roots : Array Name) : IO Nat :=
  walkDecls roots 0 fun n c => do
    let some info := kenv.find? c | throw <| IO.userError s!"missing replayed declaration {c}"
    return (n + 1, ← checkInfo kenv (← ownerOf decls c) c info)

-- Match src/main.rs hash() literally, including nat_lit widths and big-endian word order.
private def expectedHash (cmr : String) : IO Expr := do
  let some n := Syntax.decodeNatLitVal? ("0x" ++ cmr) | throw <| IO.userError "invalid CMR"
  return (List.range 8).foldl (init := mkConst `Simplicity.Hash256.mk) fun h i =>
    let word := (n >>> (32 * (7 - i))) % 2^32
    mkApp h (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit word))

private def checkContract (env : Environment) (decls : DeclTable) (kenv : Kernel.Environment)
    (trusted : NameHashSet) (spec policy thm : Name) (cmr : String) : IO (Array String) := do
  ensure !(trustedPrefix spec || trustedPrefix policy), s!"contract module may not use a trusted prefix: {spec}"
  let some (.thmInfo tv) := kenv.find? thm | throw <| IO.userError s!"expected theorem {thm}"
  ensure tv.levelParams.isEmpty && (← ownerOf decls thm) == spec,
    s!"{thm}: expected a monomorphic theorem in {spec}"
  -- The certificate itself binds the skeleton to H. Do not reduce or constrain k.
  let .app (.app (.app (.const `Simplicity2Lean.ElementsCertified []) (.const h [])) _) (.const p []) :=
    tv.type | throw <| IO.userError s!"{thm}: expected ElementsCertified H k P with named H and P"
  ensure (← ownerOf decls `Simplicity2Lean.ElementsCertified) == `Simplicity2Lean.Elements,
    "untrusted ElementsCertified"
  let some (.defnInfo hv) := kenv.find? h | throw <| IO.userError s!"expected CMR definition {h}"
  ensure hv.safety == .safe && hv.levelParams.isEmpty && exprEq hv.value (← expectedHash cmr),
    s!"{h}: expected canonical CMR {cmr}"
  ensure p == policy && (← ownerOf decls p) == policy, s!"{p}: policy must be {policy} declared in {policy}"
  let some i := env.getModuleIdx? policy | throw <| IO.userError s!"missing module {policy}"
  for imp in env.header.moduleData[i.toNat]!.imports do
    ensure trusted.contains imp.module, s!"{policy}: forbidden import {imp.module}"
  let pdecls ← walkDecls #[p] #[] fun owned c => do
    let some info := kenv.find? c | throw <| IO.userError s!"missing replayed declaration {c}"
    if (← ownerOf decls c) != policy then return (owned, #[])
    return (owned.push c, constDeps info)
  let names := (pdecls.qsort (·.toString < ·.toString)).toList.map toString
  return #[
    s!"verified: {thm} : ElementsCertified {h} _ {p}",
    s!"policy declarations ({policy}): {String.intercalate ", " names}"
  ]

private def loadEnv (verify : Bool) (mods : Array Name) : IO (Environment × Environment × NameHashSet) := do
  let imp (ms : Array Name) := importModules (ms.map ({ module := · })) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  -- Compute exact trusted closure from the two Phase-1 roots (never trust by prefix alone).
  let trustedEnv ← imp #[`SimplicityCore.Spec, `Simplicity2Lean]
  let trusted := trustedEnv.header.moduleNames.foldl (·.insert ·) {}
  let env ← imp (if verify then #[mods[0]!, `Simplicity2Lean] else mods.push `SimplicityCore.Spec)
  return (trustedEnv, env, trusted)

private def checkModule (verify : Bool) (mods : Array Name) (trusted : NameHashSet)
    (sysroot buildLib specLib : System.FilePath) (m : Name) (md : ModuleData) : RebuildM Unit := do
  let isInit := (`Init).isPrefixOf m; let isSpec := (`SimplicityCore.Spec).isPrefixOf m
  let isTrusted := trusted.contains m
  ensure !(trustedPrefix m && !isTrusted), s!"planted module under trusted prefix: {m}"
  ensure verify || isTrusted || mods.contains m, s!"forbidden module in transitive closure: {m}"
  let dir := if isInit then sysroot else if isSpec then specLib else buildLib
  let rawPath ← findOLean m; let path ← IO.FS.realPath rawPath
  ensure path.toString.startsWith (dir.toString ++ "/"), s!"{m}: resolved outside {dir} ({path})"
  ensure md.constNames.size == md.constants.size, s!"{m}: mismatched constNames/constants table"
  if isInit then return
  let _ ← rebuildName m
  -- Require exact ASCII module components and exact case-sensitive canonical .olean path
  -- so leanchecker replays the exact file audited here (closing symlink/_hyg/case decoys).
  let some parts := plainModuleParts m | throw <| IO.userError s!"{m}: non-canonical module name forbidden"
  ensure !parts.isEmpty, s!"{m}: empty module name forbidden"
  let expected := s!"{dir}/{String.intercalate "/" parts}.olean"
  ensure path.toString == expected, s!"{m}: non-canonical olean path ({path} != {expected})"
  ensure !md.isModule, s!"{m}: module system forbidden"
  for p in #[rawPath, path] do
    for q in #[⟨p.toString ++ ".server"⟩, ⟨p.toString ++ ".private"⟩, p.withExtension "ir"] do
      ensure !(← System.FilePath.pathExists q), s!"{m}: forbidden extra olean/ir file {q}"
  if isTrusted then
    for imp in md.imports do ensure trusted.contains imp.module, s!"{m}: forbidden import {imp.module}"

private def replayAndCheck (trustedEnv : Environment) (decls : DeclTable)
    (untrustedMap : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  -- Replay every canonically rebuilt untrusted constant through the C++ Lean kernel
  -- and verify every ConstantInfo matches field-for-field with exact Expr.equal + data.
  let kenv := (← trustedEnv.replay untrustedMap).toKernelEnv
  for (c, rebuilt) in untrustedMap do
    let m ← ownerOf decls c
    if rebuilt.isPartial then ensure isAllowedPartial kenv c, s!"{m}: forbidden partial definition {c}"
    else
      let some kci := kenv.find? c | throw <| IO.userError s!"{m}: constant {c} missing after kernel replay"
      ensure constantInfoEq rebuilt kci, s!"{m}: stored constant {c} disagrees with kernel replay"
  return kenv

private def runMain (args : List String) : RebuildM Unit := do
  let [lib, spec, names, thm, cmr] := args | throw <| IO.userError "invalid audit arguments"
  let mods := (names.splitOn "\n").toArray.map String.toName
  let verify := !thm.isEmpty; let specMod := mods[0]!; let policyMod := specMod.getPrefix ++ `Policy
  let (trustedEnv, env, trusted) ← loadEnv verify mods
  let sysroot ← IO.FS.realPath (← getLibDir (← findSysroot))
  let buildLib ← IO.FS.realPath lib; let specLib ← IO.FS.realPath spec
  let envK := env.toKernelEnv
  let mut decls : DeclTable := {}
  let mut untrustedMap : Std.HashMap Name ConstantInfo := {}
  let mut untrusted : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut declCount := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    checkModule verify mods trusted sysroot buildLib specLib m md
    let isInit := (`Init).isPrefixOf m; let isTrusted := trusted.contains m
    if !isInit then
      declCount := declCount + md.constNames.size
      if !isTrusted then untrusted := untrusted.push m
    let mut modSeen : NameHashSet := {}
    for c in md.constNames, ci in md.constants do
      ensure ci.name == c, s!"{m}: constant table name mismatch ({c} vs {ci.name})"
      if !isInit then
        ensure !modSeen.contains c, s!"{m}: duplicate constant within module {c}"
        modSeen := modSeen.insert c
      if let some (prevMod, prev) := decls.get? c then
        -- Never allow any duplicate involving an untrusted module regardless of import order.
        ensure trusted.contains prevMod && isTrusted,
          s!"{m}: duplicate constant declaration involving untrusted module {c}"
        if !isInit then match prev, ci with
          | .thmInfo p, .thmInfo q =>
            ensure p.levelParams == q.levelParams && exprEq p.type q.type && p.all == q.all,
              s!"{m}: conflicting duplicate theorem {c}"
          | _, _ => throw <| IO.userError s!"{m}: duplicate constant declaration {c}"
      else if isTrusted then decls := decls.insert c (m, ci)
      if !isInit then
        if isTrusted then
          roots := (roots ++ (← checkInfo envK m c ci)).push c
        else
          let rc ← rebuildName c; let rci ← rebuildConstantInfo ci
          ensure rc == rci.name && rc.hash == c.hash && rc == c,
            s!"{m}: rebuilt constant name mismatch ({rc} vs {rci.name})"
          ensure !decls.contains rc, s!"{m}: duplicate constant declaration involving untrusted module {rc}"
          decls := decls.insert rc (m, rci)
          untrustedMap := untrustedMap.insert rc rci
          roots := (roots ++ (← checkInfo envK m rc rci)).push rc
  let kenv ← replayAndCheck trustedEnv decls untrustedMap
  let mut msgs := #[]
  if verify then msgs := msgs ++ (← checkContract env decls kenv trusted specMod policyMod thm.toName cmr)
  let safeRoots := roots.filter fun c => (kenv.find? c).isSome || !isAllowedPartial kenv c
  let reachable ← auditDecls decls kenv safeRoots
  msgs := msgs.push s!"kernel audit passed: {declCount} declarations, {reachable} reachable"
  if verify then
    let replayed := String.intercalate ", " (untrusted.toList.map toString)
    msgs := msgs.push s!"untrusted modules replayed: {replayed}"
    for m in untrusted do if m != specMod then emitLine "MOD" m.toString
  for msg in msgs do emitLine "MSG" msg

def main (args : List String) : IO Unit := do
  try (runMain args).run' {}
  catch e => IO.eprintln (sanitizeErr s!"error: {e}"); IO.Process.exit 1
LEAN
}

# Wrap execution in main() so bash parses the entire script into memory before
# Phase 2 runs, preventing build-time code from rewriting the script tail on disk.
main() {
    local script_path verify=0 no_build=0 thm= cmr= target= policy_target= policy_rel= mods=
    script_path="$(cd -- "$(dirname -- "$0")" && pwd)/$(basename -- "$0")"
    local replay=(SimplicityCore.Spec Simplicity2Lean)

    if [[ $# -ge 1 && $1 == verify ]]; then verify=1; shift; fi
    if [[ $# -ge 1 && $1 == --no-build ]]; then no_build=1; shift; fi
    if [[ $verify == 1 ]]; then
        [[ $# == 3 ]] || usage
        thm=$2 cmr=$3
        local ident='[a-zA-Z_][a-zA-Z0-9_]*' contract=${thm%.*}
        [[ $thm =~ ^$ident(\.$ident)+$ && .$thm. != *._.* ]] || die "invalid theorem name: $thm"
        [[ $cmr =~ ^[0-9a-fA-F]{64}$ ]] || die "expected exactly 64 hexadecimal CMR digits"
        [[ $contract != Spec ]] || die "missing contract prefix before Spec"
        target=${contract%.Spec}.Spec
        policy_target=${target%.Spec}.Policy
        case $policy_target in
            Init|Init.*|SimplicityCore|SimplicityCore.*|Simplicity2Lean|Simplicity2Lean.*)
                die "contract module may not use a trusted prefix: $target" ;;
        esac
        policy_rel=${policy_target//.//} mods=$target
        replay+=("$target")
        cd -- "$1"
    else
        [[ $# == 1 && $1 != verify ]] || usage
        cd -- "$1"
        mods=$(discover_modules)
        [[ $mods == Simplicity2Lean* ]] || die "no Simplicity2Lean modules found"
        if [[ $mods == *$'\n'Examples* ]]; then replay+=(Examples); fi
    fi

    local lib="$PWD/.lake/build/lib/lean" ir="$PWD/.lake/build/ir"
    local spec_repo="$PWD/.lake/packages/simplicity-spec"
    local spec_pkg="$spec_repo/rust/crates/core/proofs/spec" spec_src="$spec_repo/rust/crates/core/proofs/lean"
    local spec="$spec_pkg/.lake/build/lib/lean" spec_ir="$spec_pkg/.lake/build/ir"

    # 0. Pre-build workspace hygiene and pinned simplicity-spec verification.
    check_workspace_hygiene
    if [[ -e "$spec_repo" ]]; then check_spec_checkout; fi

    # 1. Discard all pre-existing trusted outputs and rebuild cleanly with cache disabled.
    rm -rf "$lib/Simplicity2Lean" "$ir/Simplicity2Lean" "$spec/SimplicityCore" "$spec_ir/SimplicityCore"
    rm -f "$lib/Simplicity2Lean".* "$ir/Simplicity2Lean".* "$spec/SimplicityCore".* "$spec_ir/SimplicityCore".*
    if [[ -n $policy_rel ]]; then rm -f "$lib/${policy_rel}".* "$ir/${policy_rel}".*; fi
    lake --rehash --no-cache build --wfail SimplicityCore.Spec Simplicity2Lean ${policy_target:+"$policy_target"}
    check_spec_checkout
    check_workspace_hygiene

    # 2. Build untrusted targets (skipped in --no-build mode); sequential *.Skel caps peak RAM.
    if [[ $no_build == 0 ]]; then
        local lean_bin lake_bin checker_bin init_dir before after m
        lean_bin=$(lake env which lean); lake_bin=$(lake env which lake)
        checker_bin=$(lake env which leanchecker); init_dir=$(lake env lean --print-libdir)
        before=$(snapshot_trusted_artifacts) || die "failed to snapshot trusted artifacts"
        [[ -n $before ]] || die "no trusted Lean artifacts"
        if [[ -z $target ]]; then
            while IFS= read -r m; do
                if [[ $m == *.Skel && $m != Simplicity2Lean.Skel ]]; then lake build --wfail "$m"; fi
            done <<< "$mods"
        fi
        lake build --wfail ${target:+"$target"}
        check_spec_checkout
        check_workspace_hygiene
        after=$(snapshot_trusted_artifacts) || die "failed to snapshot trusted artifacts"
        [[ $before == "$after" ]] || die "trusted Lean sources, artifacts, or toolchain changed during build"
    fi

    # 3. Data-only import + canonical AST rebuild + C++ kernel replay + exact field comparison.
    local out line summary=()
    out=$(run_audit) || { [[ -n $out ]] && printf '%s\n' "$out" >&2; exit 1; }

    # 4. Defense-in-depth leanchecker replay; print verdicts only after both replays succeed.
    while IFS= read -r line; do
        case $line in
            "MOD "*) replay+=("${line#MOD }") ;;
            "MSG "*) summary+=("${line#MSG }") ;;
        esac
    done <<< "$out"
    lake env leanchecker "${replay[@]}"
    [[ ${#summary[@]} -gt 0 ]] || die "audit produced no verdict"
    printf '%s\n' "${summary[@]}" >&2
}

main "$@"; exit $?
