import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean CoreJet

namespace Examples.Common

section
variable {env : ElementsEnv} {tr : ElementsTrace} {Q : UVal → ElementsTrace → Prop}

/-- A successful BIP-340 verification records a valid signature in the trace. -/
theorem wp_verify {pk : BitVec 256} {sig : UVal}
    (next : ∀ tr', SignedBy pk.toNat env tr' → Q .unit tr') :
    wp ElementsJet.jetSem env (.jet (.core (.curve .bip0340Verify))) Q
      (.pair (.pair (toU_word 8 pk) (toU (ofHash256 env.sigAllHash))) sig) tr := by
  rintro ⟨⟨key, msg⟩, r, s⟩ ⟨⟩ h he
  obtain ⟨hk, hm⟩ := UVal.pair.inj (UVal.pair.inj h).1

  have key_eq : toU key = toU (SecpJet.write pk.toNat) := by
    dsimp only [SecpJet.write]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hk
  cases toU_inj key_eq
  cases toU_inj hm

  change CurveJet.verify (Secp.bip0340Verify _ _ (SecpJet.read r) (SecpJet.read s)) = some () at he
  dsimp only [CurveJet.verify, SecpJet.read, SecpJet.write, ofHash256] at he
  simp only [Bijection.right_inv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pk.isLt] at he

  split at he
  next valid => exact next _ ⟨r, s, List.mem_cons_self, valid⟩
  · contradiction

/-- Both direct verification and SimplicityHL's `checksig` reduce to the same call on any preceding trace. -/
theorem jet_signed {pk : BitVec 256} {sig : UVal} {P : (Ty.prod geTy geTy).Sem → Ty.unit.Sem → Prop}
    (next : ∀ a, let call : JetCall ElementsJet := ⟨.core (.curve .bip0340Verify), a, ()⟩
      (∀ tr, SignedBy pk.toNat env (call :: tr)) → P a ()) :
    ∀ a b, toU a = .pair (.pair (toU_word 8 pk) (toU (ofHash256 env.sigAllHash))) sig →
      ElementsJet.jetSem.sem (.core (.curve .bip0340Verify)) env a = some b → P a b :=
  fun a b h he => next a fun _ =>
    wp_verify (Q := fun _ => SignedBy pk.toNat env) (fun _ signed => signed) a b h he

theorem wp_verify_bit : ∀ {b : Bool}, (∀ tr', tr ⊆ tr' → b = true → Q .unit tr') →
    wp ElementsJet.jetSem env (.jet (.core .verify)) Q (toU (ofBit b)) tr
  | false, _ => jet_wp_elim fun _ hv => nomatch hv
  | true, next => jet_wp_elim fun _ _ => next _ (List.subset_cons_self _ _) rfl

theorem wp_assert {A : Ty} (j : CoreJet A (.word 0)) (a : A.Sem) (b : Bool)
    (h : j.eval a = some (ofBit b)) (next : ∀ tr', tr ⊆ tr' → b = true → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core j)) (.jet (.core .verify))) Q (toU a) tr :=
  jet_wp_val h (wp_verify_bit fun tr' sub => next tr' ((List.subset_cons_self _ _).trans sub))

theorem wp_eq (w : BitWidth) {x y : BitVec (2 ^ w.exp)}
    (next : ∀ tr', tr ⊆ tr' → x = y → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.eq w)))) (.jet (.core .verify)))
      Q (.pair (toU (w.write x)) (toU (w.write y))) tr :=
  wp_assert (.scalar (.eq w)) (w.write x, w.write y) (x == y) (by
    dsimp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write]
    simp only [Bijection.right_inv]) fun tr' sub h => next tr' sub (eq_of_beq h)

theorem wp_le (w : WordWidth) {x y : BitVec (2 ^ w.bit.exp)}
    (next : ∀ tr', x.toNat ≤ y.toNat → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.le w)))) (.jet (.core .verify)))
      Q (.pair (toU (w.bit.write x)) (toU (w.bit.write y))) tr :=
  wp_assert (.scalar (.le w)) (w.bit.write x, w.bit.write y) (decide (x.toNat ≤ y.toNat)) (by
    dsimp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write]
    simp only [Bijection.right_inv]) fun tr' _ h => next tr' (of_decide_eq_true h)

theorem wp_eq256 {x y : Hash256} (next : ∀ tr', x = y → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core .eq256)) (.jet (.core .verify)))
      Q (.pair (toU (ofHash256 x)) (toU (ofHash256 y))) tr :=
  wp_assert .eq256 (ofHash256 x, ofHash256 y) (decide (x = y)) (by
    dsimp only [CoreJet.eval, toHash256, ofHash256]
    simp only [Bijection.right_inv, Hash256.ofBitVec_toBitVec])
    fun tr' _ h => next tr' (of_decide_eq_true h)

end

theorem jet_wp_map {α : Type} {B : Ty} {o : Option α} {f : α → B.Sem}
    {Q : Ty.unit.Sem → B.Sem → Prop} (h : ∀ x, o = some x → Q () (f x)) :
    ∀ a b, toU (A := .unit) a = .unit → o.map f = some b → Q a b :=
  fun () _ _ hm =>
    let ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hm
    e ▸ h x hx

theorem jet_wp_word_unary {env : ElementsEnv} {w : BitWidth} {B : Ty} {op : WordJet w .unary B}
    {x : BitVec (2 ^ w.exp)} {Q : w.word.Sem → B.Sem → Prop}
    (next : Q (w.write x) (op.eval false (x, 0, 0, 0))) :
    ∀ a b, toU a = toU (w.write x) →
      ElementsJet.jetSem.sem (.core (.scalar op)) env a = some b → Q a b :=
  jet_wp_val (by
    change CoreJet.eval (.scalar op) (w.write x) = some _
    dsimp only [CoreJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write]
    simp only [Bijection.right_inv]) next

theorem jet_lookup {α : Type} {A B : Ty} {g : A.Sem → Option (Tx.opt B).Sem} {a : A.Sem}
    {f : α → B.Sem} {o : Option α} {x : α} {Q : A.Sem → (Tx.opt B).Sem → Prop}
    (hj : g a = some (Tx.optional f o)) (ho : o = some x) (next : Q a (.inr (f x))) :
    ∀ a' b, toU a' = toU a → g a' = some b → Q a' b :=
  jet_wp_val (hj.trans (by
    rw [ho]
    rfl)) next

inductive DemoKey | one | two | three

/-- This signer uses the fixed nonce `k = 1` strictly for public test fixtures. -/
def testSig (env : ElementsEnv) (key : DemoKey) : (Ty.word 9).Sem :=
  let (d, pk) := match key with
    | .one => (1, Secp.G.1)
    | .two => (2, 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5)
    | .three => (3, 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9)

  let s := scAdd 1 (scMul (Secp.challenge Secp.G.1 pk env.sigAllHash.toBitVec.toNat) d)
  (SecpJet.write Secp.G.1, SecpJet.write s)

/-- Prepare a one-input Elements run committing to `cmr` with an optional fee output. -/
def sampleRun (cmr spent : Hash256) (value change : BitVec 64) (fee : Option (BitVec 64))
    (sequence : BitVec 32 := 0xffffffff) (lockTime : BitVec 32 := 0) : ElementsEnv :=
  let i := Elements.prepareInput ⟨.zero, 0, sequence, .zero, none, spent⟩ none
    (.explicit Elements.lbtcAsset) (.explicit value) ⟨.zero, .zero, .absent, .absent, [], []⟩

  let mkOut v s := Elements.prepareOutput (.explicit Elements.lbtcAsset) (.explicit v) .absent s [] []
  let outs := mkOut change [0x51] :: fee.toList.map (mkOut · [])

  Elements.run (Elements.prepareCache ⟨⟨2, lockTime, .zero⟩, [i], outs⟩)
    ⟨0xbe, .ofBitVec (BitVec.ofNat 256 Secp.G.1), cmr, []⟩ .zero 0

theorem sampleRun_wf (cmr spent : Hash256) (value change : BitVec 64) (fee : Option (BitVec 64))
    (sequence : BitVec 32 := 0xffffffff) (lockTime : BitVec 32 := 0) :
    (sampleRun cmr spent value change fee sequence lockTime).WF :=
  { inputs := fun _ hi => ⟨_, _, _, _, _, List.mem_singleton.mp hi⟩
    outputs := fun _ ho => by
      cases ho with
      | head => exact ⟨_, _, _, _, _, _, rfl⟩
      | tail _ ho => cases fee with
        | none => cases ho
        | some _ => exact ⟨_, _, _, _, _, _, List.mem_singleton.mp ho⟩
    counts := ⟨(by decide : 1 < 2 ^ 32),
      match fee with | none => (by decide : 1 < 2 ^ 32) | some _ => (by decide : 2 < 2 ^ 32)⟩
    hashes := rfl
    current := Nat.zero_lt_one
    path := Nat.zero_le _
    computed := rfl }

def testEnv (cmr : Hash256) : ElementsEnv := sampleRun cmr .zero 1 1 none

theorem testEnv_wf (cmr : Hash256) : (testEnv cmr).WF := sampleRun_wf cmr .zero 1 1 none

end Examples.Common
