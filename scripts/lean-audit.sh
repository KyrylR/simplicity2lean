#!/usr/bin/env bash
# This audit reads data only, while Lake builds still execute build-time code and .olean deserialization assumes well-formed binaries.
# Build untrusted contract proofs in an isolated sandbox with this repo, scripts, toolchain, and kernel mounted read-only.
# Copy only untrusted .olean files (never Policy.olean) into a clean workspace holding the reviewed Policy.lean and run this script with --no-build.
set -euo pipefail
export LC_ALL=C
export LEAN_ABORT_ON_PANIC=1
export LAKE_ARTIFACT_CACHE=false
unset LAKE_CACHE_DIR

# Pinned SHA-256 over all simplicity-spec Lean sources in sorted path order plus the three spec manifests.
SPEC_REV="c4b055fff75c9042ac90f344a38965d16e0813b0"
SPEC_TREE_SHA256="d2a0bbf900778c8e6cf99f1a5a429d6f7ed757b6effc654725ff2240d40af5be"
DIGEST=(sha256sum)
command -v sha256sum >/dev/null || DIGEST=(shasum -a 256)

die() { printf 'error: %s\n' "$*" >&2; exit 1; }

usage() {
    printf '%s\n' "usage: lean-audit.sh [--no-build] <lean-dir>" \
        "       lean-audit.sh verify [--no-build] <lean-dir> <theorem> <cmr-hex>" >&2
    exit 1
}

assert_empty() {
    local msg=$1 hit
    shift
    hit=$(find "$@" -print -quit)
    [[ -z $hit ]] || die "$msg: $hit"
}

# Override simplicity-spec as a local path package so Lake makes zero git calls.
audit_lake() {
    lake --packages=/dev/fd/3 "$@" 3<<'JSON'
{"version": "1.2.0", "packages": [{"type": "path", "name": "«simplicity-spec»", "inherited": false,
  "dir": ".lake/packages/simplicity-spec/rust/crates/core/proofs/spec", "configFile": "lakefile.toml"}]}
JSON
}

check_rel_no_symlink() {
    local rel cur seg
    for rel in "$@"; do
        cur=$PWD
        rel+=/
        while [[ $rel == */* ]]; do
            seg=${rel%%/*}
            rel=${rel#*/}
            [[ -n $seg ]] || continue
            cur+="/$seg"
            [[ ! -L "$cur" ]] || die "forbidden symlink: $cur"
        done
    done
}

check_spec_checkout() {
    local manifest_rev sources sha f files=()
    manifest_rev=$(sed -n 's/.*"rev":[[:space:]]*"\([0-9a-f]\{40\}\)".*/\1/p' "$PWD/lake-manifest.json")
    [[ $manifest_rev == "$SPEC_REV" ]] ||
        die "lake-manifest.json rev ($manifest_rev) does not match pinned SPEC_REV ($SPEC_REV)"
    if [[ ${1:-} == --allow-missing && ! -L "$spec_repo" && ! -e "$spec_repo" ]]; then return 0; fi
    [[ ! -L "$spec_repo" && -d "$spec_src" && -d "$spec_pkg" ]] ||
        die "missing or invalid simplicity-spec checkout: $spec_repo"
    assert_empty "forbidden symlink in simplicity-spec sources" "$spec_src" -type l
    assert_empty "forbidden symlink in simplicity-spec package" "$spec_pkg" -maxdepth 1 -type l
    sources=$(cd -- "$spec_repo" && find rust/crates/core/proofs/lean -type f -name '*.lean' | sort) ||
        die "failed to list simplicity-spec sources"
    [[ -n $sources ]] || die "no simplicity-spec source files found"
    while IFS= read -r f; do files+=("$f"); done <<< "$sources"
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
        "$PWD/Simplicity2Lean.lean" "$lib/Simplicity2Lean.olean" "$spec/SimplicityCore/Spec.olean"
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
        find "$PWD/Simplicity2Lean" \( -type f -o -type l \) -name '*.lean' -exec "${DIGEST[@]}" {} + &&
        find "$lib/Simplicity2Lean" "$spec/SimplicityCore/Spec" "$init_dir"/{Init,Std,Lean} \
            \( -type f -o -type l \) \
            \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \) \
            -exec "${DIGEST[@]}" {} +
    } | sort
}

check_workspace_hygiene() {
    local d p
    check_rel_no_symlink .lake/build/lib/lean .lake/build/ir \
        "$spec_rel/spec/.lake/build/lib/lean" "$spec_rel/spec/.lake/build/ir" \
        "$spec_rel/spec/lakefile.toml" "$spec_rel/lean/SimplicityCore/Spec.lean" \
        "$spec_rel/lean/SimplicityCore/Spec" \
        lakefile.toml lake-manifest.json lean-toolchain Simplicity2Lean.lean Simplicity2Lean \
        ${policy_rel:+"$policy_rel" "${policy_rel}.lean"}
    for p in "$lib"/{Init,Std,Lean,Lake,SimplicityCore}{,.olean,.olean.server,.olean.private,.ir,.ilean,.trace,.ltar}; do
        [[ ! -L "$p" && ! -e "$p" ]] || die "forbidden shadowing artifact: $p"
    done
    [[ ! -d "$spec" ]] || assert_empty "forbidden artifact in simplicity-spec build" "$spec" \
        -mindepth 1 -maxdepth 1 ! -name SimplicityCore
    for d in "$lib" "$spec"; do
        [[ ! -d "$d" ]] || assert_empty "forbidden extra olean/ir part" "$d" \
            \( -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \)
    done
    for d in "$lib" "$ir" "$spec" "$spec_ir" "$PWD/Simplicity2Lean" "$spec_src/SimplicityCore"; do
        [[ ! -d "$d" ]] || assert_empty "forbidden symlink in lean workspace" "$d" -type l
    done
}

discover_modules() {
    local root
    for root in Simplicity2Lean Examples; do
        [[ ! -f "$root.lean" ]] || echo "$root"
        [[ ! -d "$root" ]] || find "$root" -type f -name '*.lean' |
            sed 's/\.lean$//;s|/|.|g' | sort || return 1
    done
}

# Keep the Lean heredoc in a top-level function for stock macOS Bash 3.2 compatibility.
run_audit() {
    audit_lake env lean -DwarningAsError=true --stdin --run - "$lib" "$spec" "$mods" "$thm" "$cmr" <<'LEAN'
import Lean
open Lean

private def fail [Monad m] [MonadLiftT IO m] (msg : String) : m α :=
  liftM (m := IO) (throw <| IO.userError msg)
local macro "ensure " c:term ", " msg:term : doElem => `(doElem| unless $c do fail $msg)

private def trustedPrefix (m : Name) : Bool :=
  [`Init, `SimplicityCore, `Simplicity2Lean].any (·.isPrefixOf m)
private def reservedConstPrefix (c : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake, `Simplicity, `SimplicityCore, `Simplicity2Lean].any (·.isPrefixOf c)
private def isPrintableAscii (c : Char) : Bool := 32 ≤ c.val && c.val ≤ 126
-- Single-line printable ASCII only so embedded newlines cannot forge verdict lines on stderr.
private def sanitizeErr (s : String) : String :=
  String.ofList (s.toList.map fun c => if isPrintableAscii c then c else '?')
private def emitLine (tag line : String) : IO Unit := do
  ensure line.all isPrintableAscii, "forbidden non-ASCII or control character in audit output"
  IO.println s!"{tag} {line}"

-- Require strict non-empty ASCII identifier components (no guillemets, _hyg unescaping, embedded dots, or control characters) and return relative path segments.
private def plainModuleParts (n : Name) : Option (List String) := go n []
where
  go : Name → List String → Option (List String)
    | .anonymous, [] => none
    | .anonymous, acc => some acc
    | .str p s, acc => match s.toList with
      | c :: cs =>
        if s != "_" && ((c.isAlpha && c.val < 128) || c == '_') &&
           cs.all (fun x => (x.isAlphanum && x.val < 128) || x == '_')
        then go p (s :: acc) else none
      | [] => none
    | .num _ _, _ => none

-- Rebuild primitives into fresh values so Nat, String, Bool, and BinderInfo reject non-canonical GMP bignums, invalid UTF-8, and out-of-range tags.
-- Dispatch DefinitionSafety and ReducibilityHints on ctorIdx so Lean 4.31 emits fresh canonical tags instead of boxing raw bytes.
-- Never memoize leaf nodes (.anonymous, .zero, .bvar, .lit), and verify cached Name.hash, Level.data, and Expr.data words against freshly built nodes before replay.
@[noinline] private def canonNat (n : Nat) : IO Nat := do
  let s := toString n
  let some n' := s.toNat? | fail "non-canonical Nat"
  ensure n' == n && n' ≤ n && n ≤ n' && n - n' == 0 && n' - n == 0 && toString n' == s,
    "non-canonical Nat"
  return n'
@[noinline] private def canonString (s : String) : IO String := do
  let bytes := s.toUTF8
  let some s' := String.fromUTF8? bytes | fail "invalid UTF-8 String"
  ensure s' == s && s'.toUTF8 == bytes, "non-canonical String"
  return s'

@[noinline] private def canonBool (b : Bool) : IO Bool :=
  match b.toUInt8 with
  | 0 => pure false | 1 => pure true | _ => fail "non-canonical Bool"
private def canonIsUnsafe (b : Bool) : IO Bool := do
  let b' ← canonBool b
  ensure !b', "forbidden unsafe declaration"
  return b'

@[noinline] private def canonBinderInfo (bi : BinderInfo) : IO BinderInfo :=
  match bi.toUInt64 with
  | 0 => pure .default | 1 => pure .implicit
  | 2 => pure .strictImplicit | 3 => pure .instImplicit
  | _ => fail "non-canonical BinderInfo"
-- Keep ctorIdx dispatch (pattern matching collapses to `box x_1` in Lean 4.31).
@[noinline] private def canonSafety (s : DefinitionSafety) : IO DefinitionSafety :=
  match s.ctorIdx with
  | 1 => pure .safe | 2 => pure .partial | _ => fail "forbidden unsafe DefinitionSafety"
@[noinline] private def canonHints : ReducibilityHints → IO ReducibilityHints
  | .regular h => do
    let n ← canonNat h.toNat
    ensure n < 4294967296, "non-canonical UInt32"
    return .regular (UInt32.ofNat n)
  | h => match h.ctorIdx with
    | 0 => pure .opaque | 1 => pure .abbrev | _ => fail "non-canonical ReducibilityHints"

@[noinline] private def freshAnon (_ : Unit) : Name := .anonymous
@[noinline] private def freshLevelZero (_ : Unit) : Level := .zero
private def exprEq (a b : Expr) : Bool := a.data == b.data && Expr.equal a b

private structure Raw (α : Type) where val : α
private instance [Hashable α] : Hashable (Raw α) where hash k := hash k.val
private instance : BEq (Raw Name) where beq a b := a.val.hash == b.val.hash && a.val == b.val
private instance : BEq (Raw Level) where beq a b := a.val.data == b.val.data && a.val == b.val
private instance : BEq (Raw Expr) where beq a b := exprEq a.val b.val

private structure RebuildState where
  names : Std.HashMap (Raw Name) Name := {}
  levels : Std.HashMap (Raw Level) Level := {}
  exprs : Std.HashMap (Raw Expr) Expr := {}

private abbrev RebuildM := StateT RebuildState IO

@[inline] private def checkLeaf (tag : α → UInt64) (r x : α) (msg : String) : RebuildM α := do
  ensure tag r == tag x, msg
  return r

@[inline] private def memoCheck [BEq (Raw α)] [Hashable (Raw α)]
    (cache : RebuildState → Std.HashMap (Raw α) α)
    (put : RebuildState → Std.HashMap (Raw α) α → RebuildState)
    (tag : α → UInt64) (msg : α → String) (x : α) (build : Unit → RebuildM α) : RebuildM α := do
  let k : Raw α := ⟨x⟩
  if let some r := (cache (← get)).get? k then return r
  let r ← build ()
  ensure tag r == tag x, msg r
  modify fun s => put s ((cache s).insert k r)
  return r

private partial def rebuildName : Name → RebuildM Name
  | n@(.anonymous) => checkLeaf (·.hash) (freshAnon ()) n "forged Name.anonymous hash"
  | n => memoCheck (·.names) (fun s m => { s with names := m })
      (·.hash) (s!"forged Name.hash in {·}") n fun () => match n with
      | .str p s => return .str (← rebuildName p) (← canonString s)
      | .num p i => return .num (← rebuildName p) (← canonNat i)
      | _ => fail "unreachable"

private partial def rebuildLevel : Level → RebuildM Level
  | u@(.zero) => checkLeaf (·.data) (freshLevelZero ()) u "forged Level.zero data"
  | .mvar _ => fail "forbidden Level.mvar in declaration"
  | u => memoCheck (·.levels) (fun s m => { s with levels := m })
      (·.data) (s!"forged Level.data in {·}") u fun () => match u with
      | .succ v => return .succ (← rebuildLevel v)
      | .max v w => return .max (← rebuildLevel v) (← rebuildLevel w)
      | .imax v w => return .imax (← rebuildLevel v) (← rebuildLevel w)
      | .param n => return .param (← rebuildName n)
      | _ => fail "unreachable"

private partial def rebuildExpr : Expr → RebuildM Expr
  | e@(.bvar i) => do checkLeaf (·.data) (.bvar (← canonNat i)) e "forged Expr.bvar data"
  | e@(.lit l) => do
    let l' ← match l with
      | .natVal v => pure (.natVal (← canonNat v))
      | .strVal s => pure (.strVal (← canonString s))
    checkLeaf (·.data) (.lit l') e "forged Expr.lit data"
  | .fvar _ => fail "forbidden Expr.fvar in declaration"
  | .mvar _ => fail "forbidden Expr.mvar in declaration"
  | e => memoCheck (·.exprs) (fun s m => { s with exprs := m })
      (·.data) (fun _ => "forged Expr.data in declaration") e fun () => match e with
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
      | _ => fail "unreachable"

private def rebuildVal (v : ConstantVal) : RebuildM ConstantVal := do
  return { name := ← rebuildName v.name, levelParams := ← v.levelParams.mapM rebuildName
           type := ← rebuildExpr v.type }
private def rebuildConstantInfo : ConstantInfo → RebuildM ConstantInfo
  | .thmInfo v => return .thmInfo {
      toConstantVal := ← rebuildVal v.toConstantVal, value := ← rebuildExpr v.value
      all := ← v.all.mapM rebuildName }
  | .defnInfo v => return .defnInfo {
      toConstantVal := ← rebuildVal v.toConstantVal, value := ← rebuildExpr v.value
      hints := ← canonHints v.hints, safety := ← canonSafety v.safety
      all := ← v.all.mapM rebuildName }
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
      return { ctor := ← rebuildName r.ctor, nfields := ← canonNat r.nfields
               rhs := ← rebuildExpr r.rhs }
    return .recInfo {
      toConstantVal := ← rebuildVal v.toConstantVal, all := ← v.all.mapM rebuildName
      numParams := ← canonNat v.numParams, numIndices := ← canonNat v.numIndices
      numMotives := ← canonNat v.numMotives, numMinors := ← canonNat v.numMinors
      rules, k := ← canonBool v.k, isUnsafe := ← canonIsUnsafe v.isUnsafe }
  | ci => fail s!"forbidden declaration kind for {ci.name}"

-- Compare every field of a rebuilt ConstantInfo against the C++ kernel replay using exact Expr.equal and cached Expr.data equality.
private def constantInfoEq (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && exprEq a.type b.type &&
  match a, b with
  | .thmInfo a, .thmInfo b => exprEq a.value b.value && a.all == b.all
  | .defnInfo a, .defnInfo b =>
    exprEq a.value b.value && a.hints == b.hints && a.safety == b.safety && a.all == b.all
  | .inductInfo a, .inductInfo b =>
    a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all &&
    a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
    a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
    a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
    a.k == b.k && a.isUnsafe == b.isUnsafe &&
    a.rules.isEqv b.rules fun x y => x.ctor == y.ctor && x.nfields == y.nfields && exprEq x.rhs y.rhs
  | _, _ => false

private abbrev DeclTable := Std.HashMap Name (Name × ConstantInfo)
private def ownerOf (decls : DeclTable) (c : Name) : IO Name :=
  match decls.get? c with | some (m, _) => pure m | none => fail s!"missing owner for {c}"

-- Lean emits a partial _unsafe_rec helper in the same module as a safe recursive definition.
private def isAllowedPartial (kenv : Kernel.Environment) (decls : DeclTable) (m c : Name) : Bool :=
  (c matches .str _ "_unsafe_rec") && match decls.get? c.getPrefix, kenv.find? c.getPrefix with
    | some (pm, _), some (.defnInfo d) => pm == m && d.safety == .safe
    | _, _ => false

private def constDeps (info : ConstantInfo) : Array Name :=
  let base := info.getUsedConstantsAsSet.toArray
  match info with
  | .recInfo r => r.rules.foldl (fun acc rule => acc ++ rule.rhs.getUsedConstants) base
  | _ => base

private def checkInfo (kenv : Kernel.Environment) (decls : DeclTable)
    (m c : Name) (info : ConstantInfo) : IO (Array Name) := do
  match (`Init).isPrefixOf m, info with
  | true, .axiomInfo _ =>
    ensure [``propext, ``Classical.choice, ``Quot.sound].contains c, s!"{m}: forbidden axiom {c}"
  | true, _ => pure ()
  | false, .axiomInfo _ => fail s!"{m}: forbidden axiom {c}"
  | false, info =>
    ensure !info.isUnsafe, s!"{m}: forbidden unsafe declaration {c}"
    match info with
    | .opaqueInfo _ => fail s!"{m}: forbidden opaque {c}"
    | .quotInfo _ => fail s!"{m}: forbidden quotInfo outside Init {c}"
    | _ =>
      if info.isPartial then ensure isAllowedPartial kenv decls m c, s!"{m}: forbidden partial definition {c}"
  return constDeps info

private def walkDecls (roots : Array Name) (init : α)
    (visit : α → Name → IO (α × Array Name)) : IO α := do
  let mut work := roots
  let mut seen : NameHashSet := {}
  let mut acc := init
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let (acc', deps) ← visit acc c
    acc := acc'
    for dep in deps do unless seen.contains dep do work := work.push dep
  return acc

private def auditDecls (decls : DeclTable) (kenv : Kernel.Environment) (roots : Array Name) : IO Nat :=
  walkDecls roots 0 fun n c => do
    let some info := kenv.find? c | fail s!"missing replayed declaration {c}"
    return (n + 1, ← checkInfo kenv decls (← ownerOf decls c) c info)

-- Match src/main.rs hash() literally, including nat_lit widths and big-endian word order.
private def expectedHash (cmr : String) : IO Expr := do
  let some n := Syntax.decodeNatLitVal? ("0x" ++ cmr) | fail "invalid CMR"
  return (List.range 8).foldl (init := mkConst `Simplicity.Hash256.mk) fun h i =>
    let word := (n >>> (32 * (7 - i))) % 2^32
    mkApp h (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit word))

private def checkContract (env : Environment) (decls : DeclTable) (kenv : Kernel.Environment)
    (trusted : NameHashSet) (specMod thm : Name) (cmr : String) : IO (Array String) := do
  let policy := specMod.getPrefix ++ `Policy
  ensure !(trustedPrefix specMod || trustedPrefix policy),
    s!"contract module may not use a trusted prefix: {specMod}"
  let some (.thmInfo tv) := kenv.find? thm | fail s!"expected theorem {thm}"
  ensure tv.levelParams.isEmpty && (← ownerOf decls thm) == specMod,
    s!"{thm}: expected a monomorphic theorem in {specMod}"
  -- The certificate itself binds the skeleton to H. Do not reduce or constrain k.
  let .app (.app (.app (.const `Simplicity2Lean.ElementsCertified []) (.const h [])) _) (.const p []) :=
    tv.type | fail s!"{thm}: expected ElementsCertified H k P with named H and P"
  ensure (← ownerOf decls `Simplicity2Lean.ElementsCertified) == `Simplicity2Lean.Elements,
    "untrusted ElementsCertified"
  let some (.defnInfo hv) := kenv.find? h | fail s!"expected CMR definition {h}"
  ensure hv.safety == .safe && hv.levelParams.isEmpty && exprEq hv.value (← expectedHash cmr),
    s!"{h}: expected canonical CMR {cmr}"
  ensure p == policy && (← ownerOf decls p) == policy,
    s!"{p}: policy must be {policy} declared in {policy}"
  let some i := env.getModuleIdx? policy | fail s!"missing module {policy}"
  for imp in env.header.moduleData[i.toNat]!.imports do
    ensure trusted.contains imp.module, s!"{policy}: forbidden import {imp.module}"
  let pdecls ← walkDecls #[p] #[] fun owned c => do
    let some info := kenv.find? c | fail s!"missing replayed declaration {c}"
    if (← ownerOf decls c) != policy then return (owned, #[])
    return (owned.push c, constDeps info)
  let certAxioms ← walkDecls #[thm, `Simplicity2Lean.elements_certified_sound] #[] fun axs c => do
    let some info := kenv.find? c | fail s!"missing replayed declaration {c}"
    let axs' := match info with | .axiomInfo _ => axs.push c | _ => axs
    return (axs', constDeps info)
  ensure !certAxioms.contains ``Classical.choice,
    s!"{thm}: forbidden Classical.choice in certificate closure"
  let axNames := (certAxioms.qsort (·.toString < ·.toString)).toList.map toString
  let axText := if axNames.isEmpty then "none" else String.intercalate ", " axNames
  let names := (pdecls.qsort (·.toString < ·.toString)).toList.map toString
  return #[
    s!"verified: {thm} : ElementsCertified {h} k {p}",
    s!"cmr: {cmr.toLower}",
    "premises: ElementsEnv.WF, env.scriptCmr = cmr, Merkle.cmr t = cmr, eval t () = some ()",
    s!"guarantee: {p} env (evalTrace ...) or Collision k t",
    s!"axioms: {axText}",
    s!"policy declarations ({policy}): {String.intercalate ", " names}"
  ]

private def loadEnv (mods : Array Name) : IO (Environment × Environment × NameHashSet) := do
  let imp (ms : Array Name) := importModules (ms.map ({ module := · })) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let roots := #[`SimplicityCore.Spec, `Simplicity2Lean]
  -- Compute exact trusted closure from the two base trusted roots (excluding Policy).
  let trustedEnv ← imp roots
  let trusted := trustedEnv.header.moduleNames.foldl (·.insert ·) {}
  let env ← imp (mods ++ roots)
  return (trustedEnv, env, trusted)

private def checkModule (verify : Bool) (mods : Array Name) (trusted : NameHashSet)
    (sysroot buildLib specLib : System.FilePath) (m : Name) (md : ModuleData) : RebuildM Unit := do
  let isInit := (`Init).isPrefixOf m
  let isSpec := (`SimplicityCore.Spec).isPrefixOf m
  let isTrusted := trusted.contains m
  ensure !(trustedPrefix m && !isTrusted), s!"planted module under trusted prefix: {m}"
  ensure verify || isTrusted || mods.contains m, s!"forbidden module in transitive closure: {m}"
  let dir := match isInit, isSpec with
    | true, _ => sysroot
    | false, true => specLib
    | false, false => buildLib
  let rawPath ← findOLean m
  let path ← IO.FS.realPath rawPath
  ensure path.toString.startsWith (dir.toString ++ "/"), s!"{m}: resolved outside {dir} ({path})"
  ensure md.constNames.size == md.constants.size, s!"{m}: mismatched constNames/constants table"
  if isInit then return
  let _ ← rebuildName m
  -- Require exact ASCII module components and a case-sensitive canonical .olean path so leanchecker replays the exact file audited here.
  let some parts := plainModuleParts m | fail s!"{m}: non-canonical module name forbidden"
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
  -- Replay rebuilt non-partial declarations and compare every ConstantInfo field.
  -- Lean skips partial definitions, so validate their safe-parent exception separately.
  let kenv := (← trustedEnv.replay untrustedMap).toKernelEnv
  for (c, rebuilt) in untrustedMap do
    let m ← ownerOf decls c
    if rebuilt.isPartial then
      ensure isAllowedPartial kenv decls m c, s!"{m}: forbidden partial definition {c}"
      continue
    let some kci := kenv.find? c | fail s!"{m}: constant {c} missing after kernel replay"
    ensure constantInfoEq rebuilt kci, s!"{m}: stored constant {c} disagrees with kernel replay"
  return kenv

private def runMain (args : List String) : RebuildM Unit := do
  let [lib, spec, names, thm, cmr] := args | fail "invalid audit arguments"
  let mods := (names.splitOn "\n").toArray.map String.toName
  let verify := !thm.isEmpty
  let specMod := mods[0]!
  let (trustedEnv, env, trusted) ← loadEnv mods
  let sysroot ← IO.FS.realPath (← getLibDir (← findSysroot))
  let buildLib ← IO.FS.realPath lib
  let specLib ← IO.FS.realPath spec
  let mut decls : DeclTable := {}
  let mut untrustedMap : Std.HashMap Name ConstantInfo := {}
  let mut untrusted : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut declCount := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    checkModule verify mods trusted sysroot buildLib specLib m md
    let isInit := (`Init).isPrefixOf m
    let isTrusted := trusted.contains m
    if !isInit then
      declCount := declCount + md.constNames.size
      if !isTrusted then untrusted := untrusted.push m
    let mut modSeen : NameHashSet := {}
    for c in md.constNames, ci in md.constants do
      ensure ci.name == c, s!"{m}: constant table name mismatch ({c} vs {ci.name})"
      if !isInit then
        ensure !modSeen.contains c, s!"{m}: duplicate constant within module {c}"
        modSeen := modSeen.insert c
      match decls.get? c, isTrusted with
      | some (prevMod, prev), true =>
        -- Never allow any duplicate involving an untrusted module regardless of import order.
        ensure trusted.contains prevMod,
          s!"{m}: duplicate constant declaration involving untrusted module {c}"
        if !isInit then
          match prev, ci with
          | .thmInfo p, .thmInfo q =>
            ensure p.levelParams == q.levelParams && exprEq p.type q.type && p.all == q.all,
              s!"{m}: conflicting duplicate theorem {c}"
            roots := (roots ++ constDeps ci).push c
          | _, _ => fail s!"{m}: duplicate constant declaration {c}"
      | some _, false =>
        fail s!"{m}: duplicate constant declaration involving untrusted module {c}"
      | none, true =>
        decls := decls.insert c (m, ci)
        if !isInit then roots := roots.push c
      | none, false =>
        let rc ← rebuildName c
        let rci ← rebuildConstantInfo ci
        ensure rc == rci.name && rc.hash == c.hash && rc == c,
          s!"{m}: rebuilt constant name mismatch ({rc} vs {rci.name})"
        ensure !reservedConstPrefix rc,
          s!"{m}: untrusted module may not declare {rc}"
        ensure !decls.contains rc,
          s!"{m}: duplicate constant declaration involving untrusted module {rc}"
        decls := decls.insert rc (m, rci)
        untrustedMap := untrustedMap.insert rc rci
        roots := if rci.isPartial then roots ++ constDeps rci else roots.push rc
  let kenv ← replayAndCheck trustedEnv decls untrustedMap
  let mut msgs := #[]
  if verify then msgs := ← checkContract env decls kenv trusted specMod thm.toName cmr
  -- A partial helper can reference itself among its dependencies; replay omits it.
  -- Drop only permitted missing helpers so auditDecls still rejects every other missing name.
  let safeRoots := roots.filter fun c =>
    (kenv.find? c).isSome || match decls.get? c with
      | some (m, ci) => !(ci.isPartial && isAllowedPartial kenv decls m c)
      | none => true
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

# Parse the entire audit flow before invoking build-time code so later edits cannot alter the running function.
main() {
    local script_path verify=0 no_build=0 lean_dir= thm= cmr= target= policy_target= policy_rel= mods=
    script_path="$(cd -- "$(dirname -- "$0")" && pwd)/$(basename -- "$0")"
    local replay=(SimplicityCore.Spec Simplicity2Lean)

    case ${1-} in verify) verify=1; shift ;; esac
    case ${1-} in --no-build) no_build=1; shift ;; esac
    case "$verify/$#" in
        1/3)
            lean_dir=$1 thm=$2 cmr=$3
            local ident='[a-zA-Z_][a-zA-Z0-9_]*' contract=${thm%.*}
            [[ $thm =~ ^$ident(\.$ident)+$ && .$thm. != *._.* ]] || die "invalid theorem name: $thm"
            [[ $cmr =~ ^[0-9a-fA-F]{64}$ ]] || die "expected exactly 64 hexadecimal CMR digits"
            [[ $contract != Spec ]] || die "missing contract prefix before Spec"
            target=${contract%.Spec}.Spec
            policy_target=${target%.Spec}.Policy
            case ${target%%.*} in
                Init|Std|Lean|Lake|Simplicity|SimplicityCore|Simplicity2Lean)
                    die "contract module may not use a trusted prefix: $target" ;;
            esac
            policy_rel=${policy_target//.//} mods=$target
            replay+=("$target")
            cd -- "$1"
            ;;
        0/1)
            [[ $1 != verify ]] || usage
            cd -- "$1"
            mods=$(discover_modules)
            [[ $mods == Simplicity2Lean* ]] || die "no Simplicity2Lean modules found"
            [[ $mods != *$'\n'Examples* ]] || replay+=(Examples)
            ;;
        *) usage ;;
    esac

    local lib="$PWD/.lake/build/lib/lean" ir="$PWD/.lake/build/ir"
    local spec_rel=".lake/packages/simplicity-spec/rust/crates/core/proofs"
    local spec_repo="$PWD/.lake/packages/simplicity-spec"
    local spec_pkg="$PWD/$spec_rel/spec" spec_src="$PWD/$spec_rel/lean"
    local spec="$spec_pkg/.lake/build/lib/lean" spec_ir="$spec_pkg/.lake/build/ir"

    # Check workspace hygiene and the pinned simplicity-spec checkout before building.
    check_workspace_hygiene
    check_spec_checkout --allow-missing

    # Discard pre-existing trusted outputs and rebuild cleanly with cache disabled.
    local phase1_lake=lake
    [[ ! -d "$spec_repo" ]] || phase1_lake=audit_lake
    rm -rf "$lib"/Simplicity2Lean{,.*} "$ir"/Simplicity2Lean{,.*} \
           "$spec"/SimplicityCore{,.*} "$spec_ir"/SimplicityCore{,.*}
    [[ -z $policy_rel ]] || rm -f "$lib/${policy_rel}".* "$ir/${policy_rel}".*
    "$phase1_lake" --rehash --no-cache build --wfail \
        SimplicityCore.Spec Simplicity2Lean ${policy_target:+"$policy_target"}
    check_spec_checkout
    check_workspace_hygiene

    # Build untrusted targets sequentially across *.Skel modules to cap peak RAM unless --no-build is set.
    if [[ $no_build == 0 ]]; then
        local lean_bin lake_bin checker_bin init_dir before after m
        lean_bin=$(audit_lake env which lean)
        lake_bin=$(audit_lake env which lake)
        checker_bin=$(audit_lake env which leanchecker)
        init_dir=$(audit_lake env lean --print-libdir)
        before=$(snapshot_trusted_artifacts) || die "failed to snapshot trusted artifacts"
        [[ -n $before ]] || die "no trusted Lean artifacts"
        if [[ -z $target ]]; then
            while IFS= read -r m; do
                case $m in
                    Simplicity2Lean.Skel) ;;
                    *.Skel) audit_lake build --wfail "$m" ;;
                esac
            done <<< "$mods"
        fi
        audit_lake build --wfail ${target:+"$target"}
        check_spec_checkout
        check_workspace_hygiene
        after=$(snapshot_trusted_artifacts) || die "failed to snapshot trusted artifacts"
        [[ $before == "$after" ]] ||
            die "trusted Lean sources, artifacts, or toolchain changed during build"
    fi

    # Import data only, rebuild ASTs canonically, replay in the C++ kernel, and compare every field.
    local out line summary=()
    out=$(run_audit) || { [[ -n $out ]] && printf '%s\n' "$out" >&2; exit 1; }

    # Replay every non-Init module in leanchecker and emit verdicts only after both replays succeed.
    while IFS= read -r line; do
        case $line in
            "MOD "*) replay+=("${line#MOD }") ;;
            "MSG "*) summary+=("${line#MSG }") ;;
            "") ;;
            *) die "unexpected audit output: $line" ;;
        esac
    done <<< "$out"
    audit_lake env leanchecker "${replay[@]}"
    [[ ${#summary[@]} -gt 0 ]] || die "audit produced no verdict"
    if [[ $verify == 1 ]]; then
        local no_build_flag= quoted_dir= cmr_lc=
        [[ $no_build == 0 ]] || no_build_flag=" --no-build"
        printf -v quoted_dir '%q' "$lean_dir"
        cmr_lc=$(printf '%s' "$cmr" | tr 'A-F' 'a-f')
        summary+=("replay: ./scripts/lean-audit.sh verify${no_build_flag} ${quoted_dir} ${thm} ${cmr_lc}")
    fi
    printf '%s\n' "${summary[@]}" >&2
}

main "$@"; exit $?
