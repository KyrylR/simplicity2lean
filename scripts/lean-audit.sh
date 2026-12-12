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

die() { echo "error: $*" >&2; exit 1; }

check_no_symlink() {
    local p
    for p in "$@"; do
        [[ ! -L "$p" ]] || die "forbidden symlink: $p"
    done
}

check_spec_checkout() {
    [[ ! -L "$spec_repo" && -d "$spec_repo/.git" && ! -L "$spec_repo/.git" ]] ||
        die "missing or invalid simplicity-spec git checkout: $spec_repo"
    local expected_rev actual_rev dirty flagged
    expected_rev=$(sed -n 's/.*"rev":[[:space:]]*"\([0-9a-f]\{40\}\)".*/\1/p' "$PWD/lake-manifest.json")
    [[ $expected_rev =~ ^[0-9a-f]{40}$ ]] ||
        die "could not determine unique pinned simplicity-spec rev from lake-manifest.json"
    actual_rev=$(git -C "$spec_repo" rev-parse --verify HEAD) ||
        die "failed to read simplicity-spec HEAD"
    [[ $actual_rev == "$expected_rev" ]] ||
        die "simplicity-spec HEAD ($actual_rev) does not match manifest ($expected_rev)"
    # Reject skip-worktree / assume-unchanged index flags before checking status.
    flagged=$(git -C "$spec_repo" ls-files -v | grep -v '^H ' || true)
    [[ -z $flagged ]] || die "simplicity-spec git index contains flagged entries"
    dirty=$(git -C "$spec_repo" status --porcelain --untracked-files=all) ||
        die "failed to inspect simplicity-spec working tree"
    [[ -z $dirty ]] || die "simplicity-spec checkout has local modifications"
    dirty=$(git -C "$spec_repo" status --porcelain --untracked-files=all --ignored -- \
        rust/crates/core/proofs/lean \
        rust/crates/core/proofs/spec/lakefile.toml \
        rust/crates/core/proofs/spec/lake-manifest.json \
        rust/crates/core/proofs/spec/lean-toolchain) ||
        die "failed to inspect simplicity-spec proofs tree"
    [[ -z $dirty ]] || die "simplicity-spec proofs tree contains ignored or untracked files"
    # Independently hash every spec/manifest file on disk against the immutable commit tree.
    local meta path blob actual_blob count=0
    while IFS=$'\t' read -r meta path; do
        blob=${meta##* }
        [[ -f "$spec_repo/$path" && ! -L "$spec_repo/$path" ]] ||
            die "missing or symlinked simplicity-spec file: $path"
        actual_blob=$(git -C "$spec_repo" hash-object -- "$spec_repo/$path") ||
            die "failed to hash simplicity-spec file: $path"
        [[ $actual_blob == "$blob" ]] ||
            die "simplicity-spec file differs from pinned commit $expected_rev: $path"
        count=$((count + 1))
    done < <(git -C "$spec_repo" ls-tree -r "$expected_rev" -- \
        rust/crates/core/proofs/lean/SimplicityCore/Spec.lean \
        rust/crates/core/proofs/lean/SimplicityCore/Spec \
        rust/crates/core/proofs/spec)
    [[ $count -gt 0 ]] || die "no tracked simplicity-spec files found at $expected_rev"
    local expected_files actual_files
    expected_files=$(git -C "$spec_repo" ls-tree -r --name-only "$expected_rev" -- \
        rust/crates/core/proofs/lean/SimplicityCore/Spec | sort)
    actual_files=$(cd -- "$spec_repo" && find rust/crates/core/proofs/lean/SimplicityCore/Spec -type f | sort)
    [[ $expected_files == "$actual_files" ]] ||
        die "simplicity-spec Spec directory file list differs from $expected_rev"
}

snapshot_trusted_artifacts() {
    local digest=(sha256sum)
    command -v sha256sum >/dev/null || digest=(shasum -a 256)
    [[ -f "$lib/Simplicity2Lean.olean" && -f "$spec/SimplicityCore/Spec.olean" && \
       -f "$init_dir/Init.olean" && -f "$init_dir/Std.olean" && -f "$init_dir/Lean.olean" ]] ||
        die "missing Simplicity2Lean, SimplicityCore.Spec, Init, Std, or Lean .olean build"
    if [[ -n $policy_rel ]]; then
        [[ -f "$PWD/${policy_rel}.lean" && -f "$lib/${policy_rel}.olean" ]] ||
            die "missing audited Policy source or olean for $policy_target"
    fi
    local tc_lib part out=""
    tc_lib="$(dirname -- "$init_dir")"
    part=$("${digest[@]}" \
        "$script_path" "$lean_bin" "$lake_bin" "$checker_bin" \
        "$PWD/lakefile.toml" "$PWD/lake-manifest.json" "$PWD/lean-toolchain" \
        "$PWD/Simplicity2Lean.lean" \
        "$spec_pkg/lakefile.toml" "$spec_src/SimplicityCore/Spec.lean" \
        "$lib/Simplicity2Lean.olean" "$spec/SimplicityCore/Spec.olean" \
        "$init_dir/Init.olean" "$init_dir/Std.olean" "$init_dir/Lean.olean") || return 1
    out+="$part"$'\n'
    local tc_mod extra_tc
    for tc_mod in Init Std Lean; do
        for extra_tc in "$init_dir/$tc_mod.olean.server" "$init_dir/$tc_mod.olean.private" "$init_dir/$tc_mod.ir"; do
            if [[ -f "$extra_tc" || -L "$extra_tc" ]]; then
                part=$("${digest[@]}" "$extra_tc") || return 1
                out+="$part"$'\n'
            fi
        done
    done
    if [[ -n $policy_rel ]]; then
        part=$("${digest[@]}" "$PWD/${policy_rel}.lean" "$lib/${policy_rel}.olean") || return 1
        out+="$part"$'\n'
    fi
    part=$(find "$tc_lib" -maxdepth 2 \( -type f -o -type l \) \
        \( -name '*.dylib' -o -name '*.so' -o -name '*.so.*' \) \
        -exec "${digest[@]}" {} +) || return 1
    out+="$part"$'\n'
    part=$(find "$PWD/Simplicity2Lean" "$spec_src/SimplicityCore/Spec" \
        \( -type f -o -type l \) -name '*.lean' \
        -exec "${digest[@]}" {} +) || return 1
    out+="$part"$'\n'
    part=$(find "$lib/Simplicity2Lean" "$spec/SimplicityCore/Spec" \
        "$init_dir/Init" "$init_dir/Std" "$init_dir/Lean" \( -type f -o -type l \) \
        \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \) \
        -exec "${digest[@]}" {} +) || return 1
    out+="$part"
    printf '%s\n' "$out" | sort
}

check_workspace_hygiene() {
    check_no_symlink \
        "$PWD/.lake" "$PWD/.lake/build" "$PWD/.lake/build/lib" "$lib" "$PWD/.lake/build/ir" \
        "$PWD/.lake/packages" "$spec_repo" \
        "$spec_pkg/.lake" "$spec_pkg/.lake/build" "$spec_pkg/.lake/build/lib" "$spec" "$spec_pkg/.lake/build/ir" \
        "$PWD/lakefile.toml" "$PWD/lake-manifest.json" "$PWD/lean-toolchain" \
        "$PWD/Simplicity2Lean.lean" "$PWD/Simplicity2Lean" \
        "$spec_pkg/lakefile.toml" "$spec_src/SimplicityCore" \
        "$spec_src/SimplicityCore/Spec.lean" "$spec_src/SimplicityCore/Spec"
    if [[ -n $policy_rel ]]; then
        local cur="$PWD" rest="$policy_rel" seg
        while [[ $rest == */* ]]; do
            seg=${rest%%/*}
            cur="$cur/$seg"
            check_no_symlink "$cur"
            rest=${rest#*/}
        done
        check_no_symlink "$cur/$rest" "$PWD/${policy_rel}.lean"
    fi
    local d p ext bad
    for d in "$lib" "$spec"; do
        for p in Init Std Lean Lake; do
            for ext in "" ".olean" ".olean.server" ".olean.private" ".ir" ".ilean" ".trace" ".ltar"; do
                if [[ -L "$d/$p$ext" || -e "$d/$p$ext" ]]; then
                    die "forbidden shadowing artifact for $p under $d"
                fi
            done
        done
        if [[ -d "$d" ]]; then
            bad=$(find "$d" \( -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \) -print -quit)
            [[ -z $bad ]] || die "forbidden extra olean/ir part: $bad"
        fi
    done
    for d in "$lib" "$PWD/.lake/build/ir" "$spec" "$spec_pkg/.lake/build/ir" \
             "$PWD/Simplicity2Lean" "$spec_src/SimplicityCore"; do
        if [[ -d "$d" ]]; then
            bad=$(find "$d" -type l -print -quit)
            [[ -z $bad ]] || die "forbidden symlink in lean workspace: $bad"
        fi
    done
}

discover_modules() {
    local root
    for root in Simplicity2Lean Examples; do
        if [[ -f "$root.lean" ]]; then echo "$root"; fi
        if [[ -d "$root" ]]; then
            find "$root" -type f -name '*.lean' | sed 's/\.lean$//;s|/|.|g' | sort
        fi
    done
}

# Keep the heredoc in a top-level function for stock macOS Bash 3.2 compatibility
# while ensuring bash parses the entire script into memory before Phase 2 runs.
run_audit() {
    lake env lean -DwarningAsError=true --stdin --run - "$lib" "$spec" "$mods" "$thm" "$cmr" <<'LEAN'
import Lean
open Lean

private def trustedPrefix (m : Name) : Bool :=
  [`Init, `SimplicityCore, `Simplicity2Lean].any (·.isPrefixOf m)

private def isIdentStart (c : Char) : Bool := (c.isAlpha && c.val < 128) || c == '_'
private def isIdentCont (c : Char) : Bool := (c.isAlphanum && c.val < 128) || c == '_'

private def plainComponent (s : String) : Bool :=
  !s.isEmpty && s != "_" &&
    match s.toList with
    | c :: cs => isIdentStart c && cs.all isIdentCont
    | [] => false

-- Require strict ASCII identifier components (rejecting guillemets, _hyg unescaping,
-- dots inside components, and control characters) and return relative path segments.
private def plainModuleParts : Name → Option (List String)
  | .anonymous => some []
  | .str p s =>
    if plainComponent s then (plainModuleParts p).map (· ++ [s]) else none
  | .num _ _ => none

private def isPrintableAscii (c : Char) : Bool := 32 ≤ c.val && c.val ≤ 126

private def sanitizeLine (s : String) : IO String := do
  if s.any (!isPrintableAscii ·) then
    throw <| IO.userError "forbidden non-ASCII or control character in audit output"
  return s

-- Single-line printable ASCII only so embedded newlines cannot forge verdict lines on stderr.
private def sanitizeErr (s : String) : String :=
  String.ofList (s.toList.map fun c => if isPrintableAscii c then c else '?')

private def owner (declOwner : Std.HashMap Name Name) (c : Name) : IO Name := do
  let some m := declOwner.get? c | throw <| IO.userError s!"missing owner for {c}"
  return m

-- Canonical primitive & AST reconstruction:
-- 1. Every Nat, String, UInt32, and Bool is canonicalized through fresh values
--    (closing non-canonical GMP bignum Nat representations and invalid UTF-8).
-- 2. Every Name, Level, and Expr constructor goes through a @[noinline] helper
--    so the compiler cannot optimize leaf reconstruction into the identity, and
--    leaf nodes are never memoized.
-- 3. Cached Name.hash, Level.data, and Expr.data words are verified against the
--    freshly constructed nodes before anything reaches the C++ kernel.
@[noinline] private def canonNat (n : Nat) : IO Nat := do
  let s := toString n
  let some n' := s.toNat? | throw <| IO.userError "non-canonical Nat"
  unless n' == n && n' ≤ n && n ≤ n' && n - n' == 0 && n' - n == 0 && toString n' == s do
    throw <| IO.userError "non-canonical Nat"
  return n'

@[noinline] private def canonString (s : String) : IO String := do
  let bytes := s.toUTF8
  let some s' := String.fromUTF8? bytes | throw <| IO.userError "invalid UTF-8 String"
  unless s' == s && s'.toUTF8 == bytes do
    throw <| IO.userError "non-canonical String"
  return s'

@[noinline] private def canonUInt32 (u : UInt32) : IO UInt32 := do
  let n ← canonNat u.toNat
  unless n < 4294967296 do throw <| IO.userError "non-canonical UInt32"
  return UInt32.ofNat n

@[noinline] private def canonBool : Bool → Bool
  | true => true
  | false => false

@[noinline] private def canonBinderInfo : BinderInfo → BinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

@[noinline] private def freshAnon (_ : Unit) : Name := .anonymous
@[noinline] private def freshNameStr (p : Name) (s : String) : Name := .str p s
@[noinline] private def freshNameNum (p : Name) (i : Nat) : Name := .num p i

@[noinline] private def freshLevelZero (_ : Unit) : Level := .zero
@[noinline] private def freshLevelSucc (v : Level) : Level := .succ v
@[noinline] private def freshLevelMax (v w : Level) : Level := .max v w
@[noinline] private def freshLevelIMax (v w : Level) : Level := .imax v w
@[noinline] private def freshLevelParam (n : Name) : Level := .param n

@[noinline] private def freshBVar (i : Nat) : Expr := .bvar i
@[noinline] private def freshSort (u : Level) : Expr := .sort u
@[noinline] private def freshConst (n : Name) (us : List Level) : Expr := .const n us
@[noinline] private def freshApp (f a : Expr) : Expr := .app f a
@[noinline] private def freshLam (n : Name) (t b : Expr) (bi : BinderInfo) : Expr := .lam n t b bi
@[noinline] private def freshForall (n : Name) (t b : Expr) (bi : BinderInfo) : Expr := .forallE n t b bi
@[noinline] private def freshLet (n : Name) (t v b : Expr) (nd : Bool) : Expr := .letE n t v b nd
@[noinline] private def freshNatLit (v : Nat) : Expr := .lit (.natVal v)
@[noinline] private def freshStrLit (s : String) : Expr := .lit (.strVal s)
@[noinline] private def freshMData (b : Expr) : Expr := .mdata MData.empty b
@[noinline] private def freshProj (s : Name) (i : Nat) (b : Expr) : Expr := .proj s i b

private structure RawNameKey where n : Name
private instance : Hashable RawNameKey where hash k := k.n.hash
private instance : BEq RawNameKey where beq a b := a.n.hash == b.n.hash && a.n == b.n

private structure RawLevelKey where u : Level
private instance : Hashable RawLevelKey where hash k := k.u.data.hash
private instance : BEq RawLevelKey where beq a b := a.u.data == b.u.data && a.u == b.u

private structure RawExprKey where e : Expr
private instance : Hashable RawExprKey where hash k := k.e.data.hash
private instance : BEq RawExprKey where beq a b := a.e.data == b.e.data && Expr.equal a.e b.e

private structure RebuildState where
  names : Std.HashMap RawNameKey Name := {}
  levels : Std.HashMap RawLevelKey Level := {}
  exprs : Std.HashMap RawExprKey Expr := {}

private abbrev RebuildM := StateT RebuildState IO

private partial def rebuildName (n : Name) : RebuildM Name := do
  match n with
  | .anonymous =>
    let r := freshAnon ()
    unless r.hash == n.hash do
      throw <| IO.userError "forged Name.anonymous hash"
    return r
  | _ =>
    let key : RawNameKey := ⟨n⟩
    if let some r := (← get).names.get? key then
      return r
    let r ← match n with
      | .anonymous => pure (freshAnon ())
      | .str p s => pure (freshNameStr (← rebuildName p) (← liftM (canonString s)))
      | .num p i => pure (freshNameNum (← rebuildName p) (← liftM (canonNat i)))
    unless r.hash == n.hash do
      throw <| IO.userError s!"forged Name.hash in {r}"
    modify fun st => { st with names := st.names.insert key r }
    return r

private partial def rebuildLevel (u : Level) : RebuildM Level := do
  match u with
  | .zero =>
    let r := freshLevelZero ()
    unless r.data == u.data do
      throw <| IO.userError "forged Level.zero data"
    return r
  | .mvar _ =>
    throw <| IO.userError "forbidden Level.mvar in declaration"
  | _ =>
    let key : RawLevelKey := ⟨u⟩
    if let some r := (← get).levels.get? key then
      return r
    let r ← match u with
      | .zero => pure (freshLevelZero ())
      | .succ v => pure (freshLevelSucc (← rebuildLevel v))
      | .max v w => pure (freshLevelMax (← rebuildLevel v) (← rebuildLevel w))
      | .imax v w => pure (freshLevelIMax (← rebuildLevel v) (← rebuildLevel w))
      | .param n => pure (freshLevelParam (← rebuildName n))
      | .mvar _ => throw <| IO.userError "forbidden Level.mvar in declaration"
    unless r.data == u.data do
      throw <| IO.userError s!"forged Level.data in {r}"
    modify fun st => { st with levels := st.levels.insert key r }
    return r

private partial def rebuildExpr (e : Expr) : RebuildM Expr := do
  match e with
  | .bvar i =>
    let r := freshBVar (← liftM (canonNat i))
    unless r.data == e.data do
      throw <| IO.userError "forged Expr.bvar data"
    return r
  | .lit (.natVal v) =>
    let r := freshNatLit (← liftM (canonNat v))
    unless r.data == e.data do
      throw <| IO.userError "forged Expr.lit data"
    return r
  | .lit (.strVal s) =>
    let r := freshStrLit (← liftM (canonString s))
    unless r.data == e.data do
      throw <| IO.userError "forged Expr.lit data"
    return r
  | .fvar _ => throw <| IO.userError "forbidden Expr.fvar in declaration"
  | .mvar _ => throw <| IO.userError "forbidden Expr.mvar in declaration"
  | _ =>
    let key : RawExprKey := ⟨e⟩
    if let some r := (← get).exprs.get? key then
      return r
    let r ← match e with
      | .sort u => pure (freshSort (← rebuildLevel u))
      | .const n us => pure (freshConst (← rebuildName n) (← us.mapM rebuildLevel))
      | .app f a => pure (freshApp (← rebuildExpr f) (← rebuildExpr a))
      | .lam n t b bi =>
        pure (freshLam (← rebuildName n) (← rebuildExpr t) (← rebuildExpr b) (canonBinderInfo bi))
      | .forallE n t b bi =>
        pure (freshForall (← rebuildName n) (← rebuildExpr t) (← rebuildExpr b) (canonBinderInfo bi))
      | .letE n t v b nd =>
        pure (freshLet (← rebuildName n) (← rebuildExpr t) (← rebuildExpr v) (← rebuildExpr b) (canonBool nd))
      | .mdata _ b => pure (freshMData (← rebuildExpr b))
      | .proj s i b => pure (freshProj (← rebuildName s) (← liftM (canonNat i)) (← rebuildExpr b))
      | _ => throw <| IO.userError "unexpected Expr leaf"
    unless r.data == e.data do
      throw <| IO.userError "forged Expr.data in declaration"
    modify fun st => { st with exprs := st.exprs.insert key r }
    return r

private def rebuildHints : ReducibilityHints → IO ReducibilityHints
  | .opaque => pure .opaque
  | .abbrev => pure .abbrev
  | .regular h => do pure (.regular (← canonUInt32 h))

private def rebuildSafety : DefinitionSafety → DefinitionSafety
  | .unsafe => .unsafe
  | .safe => .safe
  | .partial => .partial

private def rebuildConstantInfo (ci : ConstantInfo) : RebuildM ConstantInfo := do
  match ci with
  | .thmInfo v =>
    return .thmInfo {
      name := ← rebuildName v.name
      levelParams := ← v.levelParams.mapM rebuildName
      type := ← rebuildExpr v.type
      value := ← rebuildExpr v.value
      all := ← v.all.mapM rebuildName
    }
  | .defnInfo v =>
    return .defnInfo {
      name := ← rebuildName v.name
      levelParams := ← v.levelParams.mapM rebuildName
      type := ← rebuildExpr v.type
      value := ← rebuildExpr v.value
      hints := ← liftM (rebuildHints v.hints)
      safety := rebuildSafety v.safety
      all := ← v.all.mapM rebuildName
    }
  | .inductInfo v =>
    return .inductInfo {
      name := ← rebuildName v.name
      levelParams := ← v.levelParams.mapM rebuildName
      type := ← rebuildExpr v.type
      numParams := ← liftM (canonNat v.numParams)
      numIndices := ← liftM (canonNat v.numIndices)
      all := ← v.all.mapM rebuildName
      ctors := ← v.ctors.mapM rebuildName
      numNested := ← liftM (canonNat v.numNested)
      isRec := canonBool v.isRec
      isUnsafe := canonBool v.isUnsafe
      isReflexive := canonBool v.isReflexive
    }
  | .ctorInfo v =>
    return .ctorInfo {
      name := ← rebuildName v.name
      levelParams := ← v.levelParams.mapM rebuildName
      type := ← rebuildExpr v.type
      induct := ← rebuildName v.induct
      cidx := ← liftM (canonNat v.cidx)
      numParams := ← liftM (canonNat v.numParams)
      numFields := ← liftM (canonNat v.numFields)
      isUnsafe := canonBool v.isUnsafe
    }
  | .recInfo v =>
    let rules ← v.rules.mapM fun r => do
      pure { ctor := ← rebuildName r.ctor, nfields := ← liftM (canonNat r.nfields), rhs := ← rebuildExpr r.rhs }
    return .recInfo {
      name := ← rebuildName v.name
      levelParams := ← v.levelParams.mapM rebuildName
      type := ← rebuildExpr v.type
      all := ← v.all.mapM rebuildName
      numParams := ← liftM (canonNat v.numParams)
      numIndices := ← liftM (canonNat v.numIndices)
      numMotives := ← liftM (canonNat v.numMotives)
      numMinors := ← liftM (canonNat v.numMinors)
      rules
      k := canonBool v.k
      isUnsafe := canonBool v.isUnsafe
    }
  | _ => throw <| IO.userError s!"forbidden declaration kind for {ci.name}"

private def exprEq (a b : Expr) : Bool :=
  a.data == b.data && Expr.equal a b

private def hintsEq : ReducibilityHints → ReducibilityHints → Bool
  | .opaque, .opaque => true
  | .abbrev, .abbrev => true
  | .regular a, .regular b => a == b
  | _, _ => false

private def ruleEq (a b : RecursorRule) : Bool :=
  a.ctor == b.ctor && a.nfields == b.nfields && exprEq a.rhs b.rhs

private def rulesEq : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | a :: as, b :: bs => ruleEq a b && rulesEq as bs
  | _, _ => false

-- Compare every field of a canonically normalized ConstantInfo against the C++ kernel's
-- freshly replayed ConstantInfo using exact Expr.equal + data equality.
private def constantInfoEq : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && exprEq a.type b.type &&
      exprEq a.value b.value && a.all == b.all
  | .defnInfo a, .defnInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && exprEq a.type b.type &&
      exprEq a.value b.value && hintsEq a.hints b.hints && a.safety == b.safety && a.all == b.all
  | .inductInfo a, .inductInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && exprEq a.type b.type &&
      a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
      a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && exprEq a.type b.type &&
      a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
      a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && exprEq a.type b.type &&
      a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
      rulesEq a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

private def checkPolicyImports (env : Environment) (trusted : NameHashSet) (policy : Name) : IO Unit := do
  let mut queue := Std.Queue.empty.enqueue policy
  let mut seen := NameHashSet.empty.insert policy
  while let some (m, rest) := queue.dequeue? do
    queue := rest
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"missing module {m}"
    for imp in env.header.moduleData[i.toNat]!.imports do
      if seen.contains imp.module then continue
      unless trusted.contains imp.module do
        throw <| IO.userError s!"{policy}: forbidden import {imp.module} via {m}"
      seen := seen.insert imp.module
      queue := queue.enqueue imp.module

-- Match src/main.rs hash() literally, including nat_lit widths and big-endian word order.
private def expectedHash (cmr : String) : IO Expr := do
  let some n := Syntax.decodeNatLitVal? ("0x" ++ cmr) | throw <| IO.userError "invalid CMR"
  let mut hash := mkConst `Simplicity.Hash256.mk
  for i in [:8] do
    let w := (n >>> (32 * (7 - i))) % 2^32
    hash := mkApp hash (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit w))
  return hash

private def policyDecls (declOwner : Std.HashMap Name Name) (kenv : Kernel.Environment) (policyMod root : Name) : IO (Array Name) := do
  let mut work := #[root]
  let mut seen : NameHashSet := {}
  let mut owned := #[]
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := kenv.find? c | continue
    if (← owner declOwner c) == policyMod then
      owned := owned.push c
      for dep in info.getUsedConstantsAsSet do
        unless seen.contains dep do work := work.push dep
  return owned.qsort (·.toString < ·.toString)

private def checkContract (env : Environment) (declOwner : Std.HashMap Name Name)
    (kenv : Kernel.Environment) (trusted : NameHashSet)
    (spec policy thm : Name) (cmr : String) : IO (Array String) := do
  if trustedPrefix spec || trustedPrefix policy then
    throw <| IO.userError s!"contract module may not use a trusted prefix: {spec}"
  let some (.thmInfo tv) := kenv.find? thm | throw <| IO.userError s!"expected theorem {thm}"
  unless tv.levelParams.isEmpty && (← owner declOwner thm) == spec do
    throw <| IO.userError s!"{thm}: expected a monomorphic theorem in {spec}"
  -- The certificate itself binds the skeleton to H. Do not reduce or constrain k.
  let .app (.app (.app (.const `Simplicity2Lean.ElementsCertified []) (.const h [])) _) (.const p []) :=
      tv.type | throw <| IO.userError s!"{thm}: expected ElementsCertified H k P with named H and P"
  unless (← owner declOwner `Simplicity2Lean.ElementsCertified) == `Simplicity2Lean.Elements do
    throw <| IO.userError "untrusted ElementsCertified"
  let some (.defnInfo hv) := kenv.find? h | throw <| IO.userError s!"expected CMR definition {h}"
  unless hv.safety == .safe && hv.levelParams.isEmpty && exprEq hv.value (← expectedHash cmr) do
    throw <| IO.userError s!"{h}: expected canonical CMR {cmr}"
  unless p == policy && (← owner declOwner p) == policy do
    throw <| IO.userError s!"{p}: policy must be {policy} declared in {policy}"
  checkPolicyImports env trusted policy
  let pdecls ← policyDecls declOwner kenv policy p
  return #[
    ← sanitizeLine s!"verified: {thm} : ElementsCertified {h} _ {p}",
    ← sanitizeLine s!"policy declarations ({policy}): {String.intercalate ", " (pdecls.toList.map toString)}"
  ]

-- Check a single ConstantInfo directly (never relying solely on env.find?) and enqueue its deps.
private def checkInfo (isSafeDef : Name → Bool) (m c : Name) (info : ConstantInfo) : IO (Array Name) := do
  if info matches .axiomInfo _ then
    unless (`Init).isPrefixOf m && [``propext, ``Classical.choice, ``Quot.sound].contains c do
      throw <| IO.userError s!"{m}: forbidden axiom {c}"
  unless (`Init).isPrefixOf m do
    if info.isUnsafe then throw <| IO.userError s!"{m}: forbidden unsafe declaration {c}"
    if info matches .opaqueInfo _ then throw <| IO.userError s!"{m}: forbidden opaque {c}"
    if info matches .quotInfo _ then throw <| IO.userError s!"{m}: forbidden quotInfo outside Init {c}"
    if info.isPartial then
      -- Lean emits partial implementation helpers for safe recursive definitions.
      unless (c matches .str _ "_unsafe_rec") && isSafeDef c.getPrefix do
        throw <| IO.userError s!"{m}: forbidden partial definition {c}"
  let mut deps := info.getUsedConstantsAsSet.toArray
  if let .recInfo r := info then
    for rule in r.rules do deps := deps ++ rule.rhs.getUsedConstants
  return deps

private def isSafeDefK (kenv : Kernel.Environment) (c : Name) : Bool :=
  match kenv.find? c with
  | some (.defnInfo d) => d.safety == .safe
  | _ => false

-- Follow types, bodies and recursor rules directly in the kernel-replayed environment.
private def auditDecls (declOwner : Std.HashMap Name Name) (kenv : Kernel.Environment) (roots : Array Name) : IO Nat := do
  let mut work := roots
  let mut seen : NameHashSet := {}
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := kenv.find? c | throw <| IO.userError s!"missing replayed declaration {c}"
    let m ← owner declOwner c
    for dep in (← checkInfo (isSafeDefK kenv) m c info) do
      unless seen.contains dep do work := work.push dep
  return seen.size

private def runMain (args : List String) : IO Unit := do
  let [lib, spec, names, thm, cmr] := args | throw <| IO.userError "invalid audit arguments"
  let mods := (names.splitOn "\n").toArray.map String.toName
  let verify := !thm.isEmpty
  let specMod := mods[0]!
  let policyMod := specMod.getPrefix ++ `Policy
  -- Compute exact trusted closure from the two Phase-1 roots (never trust by prefix alone).
  let trustedEnv ← importModules #[{ module := `SimplicityCore.Spec }, { module := `Simplicity2Lean }] {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let mut trusted : NameHashSet := {}
  for m in trustedEnv.header.moduleNames do trusted := trusted.insert m
  let imports := if verify then #[specMod, `Simplicity2Lean] else mods.push `SimplicityCore.Spec
  let env ← importModules (imports.map ({ module := · })) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let sysroot ← IO.FS.realPath (← getLibDir (← findSysroot))
  let buildLibDir ← IO.FS.realPath lib
  let specLibDir ← IO.FS.realPath spec
  let mut declared : Std.HashMap Name (Bool × ConstantInfo) := {}
  let mut declOwner : Std.HashMap Name Name := {}
  let mut untrustedMap : Std.HashMap Name ConstantInfo := {}
  let mut untrustedChecks : Array (Name × Name × ConstantInfo) := #[]
  let mut rstate : RebuildState := {}
  let mut declCount := 0
  let mut roots := #[]
  let mut untrusted := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    let isInit := (`Init).isPrefixOf m
    let isSpec := (`SimplicityCore.Spec).isPrefixOf m
    let isTrusted := trusted.contains m
    if trustedPrefix m && !isTrusted then
      throw <| IO.userError s!"planted module under trusted prefix: {m}"
    unless verify || isTrusted || mods.contains m do
      throw <| IO.userError s!"forbidden module in transitive closure: {m}"
    let dir := if isInit then sysroot else if isSpec then specLibDir else buildLibDir
    let rawPath ← findOLean m
    let path ← IO.FS.realPath rawPath
    unless path.toString.startsWith (dir.toString ++ "/") do
      throw <| IO.userError s!"{m}: resolved outside {dir} ({path})"
    if md.constNames.size != md.constants.size then
      throw <| IO.userError s!"{m}: mismatched constNames/constants table"
    let mut modSeen : NameHashSet := {}
    for c in md.constNames, ci in md.constants do
      if ci.name != c then
        throw <| IO.userError s!"{m}: constant table name mismatch ({c} vs {ci.name})"
      if !isInit then
        if modSeen.contains c then
          throw <| IO.userError s!"{m}: duplicate constant within module {c}"
        modSeen := modSeen.insert c
      if let some (prevTrusted, prev) := declared.get? c then
        -- Never allow any duplicate involving an untrusted module regardless of import order.
        unless prevTrusted && isTrusted do
          throw <| IO.userError s!"{m}: duplicate constant declaration involving untrusted module {c}"
        if !isInit then
          match prev, ci with
          | .thmInfo p, .thmInfo q =>
            unless p.levelParams == q.levelParams && exprEq p.type q.type && p.all == q.all do
              throw <| IO.userError s!"{m}: conflicting duplicate theorem {c}"
          | _, _ =>
            throw <| IO.userError s!"{m}: duplicate constant declaration {c}"
      else
        declared := declared.insert c (isTrusted, ci)
        declOwner := declOwner.insert c m
      if !isInit then
        let deps ← checkInfo env.isSafeDefinition m c ci
        if isTrusted then
          roots := roots ++ deps
        else
          let (rc, rstate1) ← (rebuildName c).run rstate
          let (rci, rstate2) ← (rebuildConstantInfo ci).run rstate1
          rstate := rstate2
          unless rc == rci.name && rc.hash == c.hash do
            throw <| IO.userError s!"{m}: rebuilt constant name mismatch ({rc} vs {rci.name})"
          roots := roots ++ (← checkInfo env.isSafeDefinition m rc rci)
          untrustedMap := untrustedMap.insert rc rci
          untrustedChecks := untrustedChecks.push (m, rc, rci)
    if isInit then continue
    let (_, rstate') ← (rebuildName m).run rstate
    rstate := rstate'
    -- Require exact ASCII module components and exact case-sensitive canonical .olean path
    -- so leanchecker replays the exact file audited here (closing symlink/_hyg/case decoys).
    let some parts := plainModuleParts m |
      throw <| IO.userError s!"{m}: non-canonical module name forbidden"
    if parts.isEmpty then
      throw <| IO.userError s!"{m}: empty module name forbidden"
    let expected := s!"{dir}/{String.intercalate "/" parts}.olean"
    unless path.toString == expected do
      throw <| IO.userError s!"{m}: non-canonical olean path ({path} != {expected})"
    if md.isModule then throw <| IO.userError s!"{m}: module system forbidden"
    for p in #[rawPath, path] do
      for ext in #[".server", ".private"] do
        if ← System.FilePath.pathExists ⟨p.toString ++ ext⟩ then
          throw <| IO.userError s!"{m}: forbidden extra olean part {p}{ext}"
      let irPath := p.withExtension "ir"
      if ← System.FilePath.pathExists irPath then
        throw <| IO.userError s!"{m}: forbidden extra ir file {irPath}"
    if isTrusted then
      for imp in md.imports do
        unless trusted.contains imp.module do throw <| IO.userError s!"{m}: forbidden import {imp.module}"
    else
      untrusted := untrusted.push m
    declCount := declCount + md.constNames.size
    roots := roots ++ md.constNames
  -- Replay EVERY canonically rebuilt untrusted constant from the trusted Phase-1 closure
  -- through the C++ Lean kernel and verify every ConstantInfo matches the kernel-replayed
  -- one field-for-field with exact Expr.equal + data equality.
  let replayed ← trustedEnv.replay untrustedMap
  let kenv := replayed.toKernelEnv
  for (m, c, rebuilt) in untrustedChecks do
    if rebuilt.isPartial then
      -- Safe recursive defs emit a partial _unsafe_rec helper omitted by Environment.replay.
      unless (c matches .str _ "_unsafe_rec") && isSafeDefK kenv c.getPrefix do
        throw <| IO.userError s!"{m}: forbidden partial definition {c}"
      continue
    let some kci := kenv.find? c |
      throw <| IO.userError s!"{m}: constant {c} missing after kernel replay"
    unless constantInfoEq rebuilt kci do
      throw <| IO.userError s!"{m}: stored constant {c} disagrees with kernel replay"
  let mut msgs := #[]
  if verify then msgs := msgs ++ (← checkContract env declOwner kenv trusted specMod policyMod thm.toName cmr)
  let safeRoots := roots.filter (fun c =>
    match kenv.find? c with
    | some _ => true
    | none => !((c matches .str _ "_unsafe_rec") && isSafeDefK kenv c.getPrefix))
  let reachable ← auditDecls declOwner kenv safeRoots
  msgs := msgs.push (← sanitizeLine s!"kernel audit passed: {declCount} declarations, {reachable} reachable")
  if verify then
    msgs := msgs.push (← sanitizeLine s!"untrusted modules replayed: {String.intercalate ", " (untrusted.toList.map toString)}")
    for m in untrusted do
      if m != specMod then IO.println s!"MOD {← sanitizeLine m.toString}"
  for msg in msgs do IO.println s!"MSG {msg}"

def main (args : List String) : IO Unit := do
  try
    runMain args
  catch e =>
    IO.eprintln (sanitizeErr s!"error: {e}")
    IO.Process.exit 1
LEAN
}

# Wrap execution in main() so bash parses the entire script into memory before
# Phase 2 runs, preventing build-time code from rewriting the script tail on disk.
main() {
    local script_path no_build=0 thm= cmr= target= policy_target= policy_rel= mods=
    script_path="$(cd -- "$(dirname -- "$0")" && pwd)/$(basename -- "$0")"
    local replay=(SimplicityCore.Spec Simplicity2Lean)

    if [[ $# -ge 1 && $1 == verify ]]; then
        shift
        if [[ $# -ge 1 && $1 == --no-build ]]; then no_build=1; shift; fi
        [[ $# == 3 ]] || die "usage: $0 [--no-build] <lean-dir> | $0 verify [--no-build] <lean-dir> <Thm> <cmr-hex>"
        thm=$2 cmr=$3
        local ident='[a-zA-Z_][a-zA-Z0-9_]*'
        [[ $thm =~ ^$ident(\.$ident)+$ && .$thm. != *._.* ]] || die "invalid theorem name: $thm"
        [[ $cmr =~ ^[0-9a-fA-F]{64}$ ]] || die "expected exactly 64 hexadecimal CMR digits"
        local contract=${thm%.*}
        [[ $contract != Spec ]] || die "missing contract prefix before Spec"
        target=${contract%.Spec}.Spec
        policy_target=${target%.Spec}.Policy
        case $policy_target in
            Init|Init.*|SimplicityCore|SimplicityCore.*|Simplicity2Lean|Simplicity2Lean.*)
                die "contract module may not use a trusted prefix: $target" ;;
        esac
        policy_rel=${policy_target//./\/}
        mods=$target
        replay+=("$target")
        cd -- "$1"
    else
        if [[ $# -ge 1 && $1 == --no-build ]]; then no_build=1; shift; fi
        [[ $# == 1 && $1 != verify ]] || die "usage: $0 [--no-build] <lean-dir> | $0 verify [--no-build] <lean-dir> <Thm> <cmr-hex>"
        cd -- "$1"
        mods=$(discover_modules)
        [[ $mods == Simplicity2Lean* ]] || die "no Simplicity2Lean modules found"
        if [[ $mods == *$'\n'Examples* ]]; then replay+=(Examples); fi
    fi

    local lib="$PWD/.lake/build/lib/lean"
    local spec_repo="$PWD/.lake/packages/simplicity-spec"
    local spec_pkg="$spec_repo/rust/crates/core/proofs/spec"
    local spec_src="$spec_repo/rust/crates/core/proofs/lean"
    local spec="$spec_pkg/.lake/build/lib/lean"

    # 0. Check workspace hygiene (and pinned simplicity-spec checkout if present)
    # BEFORE Phase 1 runs so planted shadows or symlinks cannot be loaded or followed.
    check_workspace_hygiene
    if [[ -e "$spec_repo" ]]; then check_spec_checkout; fi

    # 1. Discard all pre-existing trusted outputs (SimplicityCore.Spec, Simplicity2Lean,
    # and in verify mode the audited <Contract>.Policy; in hygiene mode Examples.* are
    # audited as untrusted) and rebuild them cleanly from local source with the Lake
    # artifact cache disabled so reused workspaces cannot carry stale or poisoned oleans.
    rm -rf "$lib/Simplicity2Lean" "$PWD/.lake/build/ir/Simplicity2Lean" \
           "$spec/SimplicityCore" "$spec_pkg/.lake/build/ir/SimplicityCore"
    rm -f "$lib/Simplicity2Lean".* "$PWD/.lake/build/ir/Simplicity2Lean".* \
          "$spec/SimplicityCore".* "$spec_pkg/.lake/build/ir/SimplicityCore".*
    if [[ -n $policy_rel ]]; then
        rm -f "$lib/${policy_rel}".* "$PWD/.lake/build/ir/${policy_rel}".*
    fi
    lake --rehash --no-cache build --wfail SimplicityCore.Spec Simplicity2Lean ${policy_target:+"$policy_target"}
    check_spec_checkout
    local lean_bin lake_bin checker_bin init_dir
    lean_bin=$(lake env which lean)
    lake_bin=$(lake env which lake)
    checker_bin=$(lake env which leanchecker)
    init_dir=$(lake env lean --print-libdir)
    check_workspace_hygiene
    local before after
    before=$(snapshot_trusted_artifacts) || die "failed to snapshot trusted artifacts"
    [[ -n $before ]] || die "no trusted Lean artifacts"

    # 2. Build only the requested spec, or all default targets for hygiene
    # (skipped in --no-build mode for split-trust-domain verification).
    if [[ $no_build == 0 ]]; then
        lake build --wfail ${target:+"$target"}
        check_spec_checkout
        check_workspace_hygiene
        after=$(snapshot_trusted_artifacts) || die "failed to snapshot trusted artifacts"
        [[ $before == "$after" ]] || die "trusted Lean sources, artifacts, or toolchain changed during build"
    fi

    # 3. Data-only import + canonical AST rebuild + C++ kernel replay + exact field comparison.
    local out
    out=$(run_audit) || { [[ -n $out ]] && echo "$out" >&2; exit 1; }

    # 4. Independently replay declarations with leanchecker as defense-in-depth.
    local line summary=()
    while IFS= read -r line; do
        case $line in
            "MOD "*) replay+=("${line#MOD }") ;;
            "MSG "*) summary+=("${line#MSG }") ;;
        esac
    done <<< "$out"
    lake env leanchecker "${replay[@]}"
    # Print verdict lines only after both kernel replays succeed.
    for line in "${summary[@]}"; do echo "$line" >&2; done
}

main "$@"; exit $?
