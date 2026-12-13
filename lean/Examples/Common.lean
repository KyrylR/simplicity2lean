import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean CoreJet

namespace Examples.Common

/-- SimplicityHL's `checksig(pk, sig)` skeleton pattern: hashes the transaction
with `sig_all_hash` and runs `bip_0340_verify` on `(pk, msg, sig)`. -/
def checksigSkel : Skel ElementsJet :=
  .comp (.pair (.comp .unit (.jet .sigAllHash)) .iden)
    (.comp (.pair (.comp (.pair (.pair (.drop (.take .iden)) (.take .iden)) (.drop (.drop .iden)))
      (.jet (.core (.curve .bip0340Verify)))) .unit) (.drop .iden))

section
variable {env : ElementsEnv} {tr : ElementsTrace} {Q : UVal → ElementsTrace → Prop}

/-- On success `bip_0340_verify` records a valid BIP-340 signature in the trace. -/
theorem wp_verify {pk : BitVec 256} {sig : UVal}
    (next : ∀ tr', SignedBy pk.toNat env tr' → Q .unit tr') :
    wp ElementsJet.jetSem env (.jet (.core (.curve .bip0340Verify))) Q
      (.pair (.pair (toU_word 8 pk) (toU (ofHash256 env.sigAllHash))) sig) tr := by
  rintro ⟨⟨key, msg⟩, r, s⟩ ⟨⟩ h he
  obtain ⟨hk, hm⟩ := UVal.pair.inj (UVal.pair.inj h).1
  cases toU_inj (by simpa [SecpJet.write, toU_word] using hk : toU key = toU (SecpJet.write pk.toNat))
  cases toU_inj hm
  change CurveJet.verify (Secp.bip0340Verify _ _ (SecpJet.read r) (SecpJet.read s)) = some () at he
  simp [CurveJet.verify, SecpJet.read, SecpJet.write, ofHash256, Bijection.right_inv] at he
  exact next _ ⟨r, s, List.mem_cons_self, he⟩

theorem wp_checksig {pk : BitVec 256} {sig : UVal}
    (next : ∀ tr', SignedBy pk.toNat env tr' → Q .unit tr') :
    wp ElementsJet.jetSem env checksigSkel Q (.pair (toU_word 8 pk) sig) tr :=
  jet_wp_unit rfl (wp_verify next)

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
    simp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write,
      Bijection.right_inv]) fun tr' sub h => next tr' sub (eq_of_beq h)

theorem wp_le (w : WordWidth) {x y : BitVec (2 ^ w.bit.exp)}
    (next : ∀ tr', x.toNat ≤ y.toNat → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.le w)))) (.jet (.core .verify)))
      Q (.pair (toU (w.bit.write x)) (toU (w.bit.write y))) tr :=
  wp_assert (.scalar (.le w)) (w.bit.write x, w.bit.write y) (decide (x.toNat ≤ y.toNat)) (by
    simp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write,
      Bijection.right_inv]) fun tr' _ h => next tr' (of_decide_eq_true h)

theorem wp_eq256 {x y : Hash256} (next : ∀ tr', x = y → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core .eq256)) (.jet (.core .verify)))
      Q (.pair (toU (ofHash256 x)) (toU (ofHash256 y))) tr :=
  wp_assert .eq256 (ofHash256 x, ofHash256 y) (decide (x = y))
    (by simp only [CoreJet.eval, toHash256, ofHash256, Bijection.right_inv, Hash256.ofBitVec_toBitVec])
    fun tr' _ h => next tr' (of_decide_eq_true h)

end

theorem jet_wp_map {α : Type} {B : Ty} {o : Option α} {f : α → B.Sem}
    {Q : Ty.unit.Sem → B.Sem → Prop} (h : ∀ x, o = some x → Q () (f x)) :
    ∀ a b, toU (A := .unit) a = .unit → o.map f = some b → Q a b :=
  fun () _ _ hm => let ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hm; e ▸ h x hx

theorem jet_wp_word_unary {env : ElementsEnv} {w : BitWidth} {B : Ty} {op : WordJet w .unary B}
    {x : BitVec (2 ^ w.exp)} {Q : w.word.Sem → B.Sem → Prop}
    (next : Q (w.write x) (op.eval false (x, 0, 0, 0))) :
    ∀ a b, toU a = toU (w.write x) →
      ElementsJet.jetSem.sem (.core (.scalar op)) env a = some b → Q a b :=
  jet_wp_val (by
    change CoreJet.eval (.scalar op) (w.write x) = some _
    simp only [CoreJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write, Bijection.right_inv]) next

theorem jet_wp_output {env : ElementsEnv} {B : Ty} {j : ElementsJet (.word 5) (Tx.opt B)}
    {f : Elements.Output → B.Sem} {i : BitVec 32} {o : Elements.Output}
    {Q : (Ty.word 5).Sem → (Tx.opt B).Sem → Prop}
    (hj : ElementsJet.jetSem.sem j env (ofU32 i) = some (Tx.optional f env.cache.tx.outputs[i.toNat]?))
    (ho : env.cache.tx.outputs[i.toNat]? = some o) (next : Q (ofU32 i) (.inr (f o))) :
    ∀ a b, toU a = toU_word 5 i → ElementsJet.jetSem.sem j env a = some b → Q a b :=
  jet_wp_val (hj.trans (by rw [ho]; rfl)) next

/-- A prepared one-input Elements run committing to `cmr`, with an optional fee output. -/
def sampleRun (cmr spent : Hash256) (value change : BitVec 64) (fee : Option (BitVec 64)) :
    ElementsEnv :=
  let i := Elements.prepareInput ⟨.zero, 0, 0xffffffff, .zero, none, spent⟩ none
    (.explicit Elements.lbtcAsset) (.explicit value) ⟨.zero, .zero, .absent, .absent, [], []⟩
  let mkOut v s := Elements.prepareOutput (.explicit Elements.lbtcAsset) (.explicit v) .absent s [] []
  let outs := mkOut change [0x51] :: fee.toList.map (mkOut · [])
  Elements.run (Elements.prepareCache ⟨⟨2, 0, .zero⟩, [i], outs⟩)
    ⟨0xbe, .ofBitVec (BitVec.ofNat 256 Secp.G.1), cmr, []⟩ .zero 0

theorem sampleRun_wf (cmr spent : Hash256) (value change : BitVec 64) (fee : Option (BitVec 64)) :
    (sampleRun cmr spent value change fee).WF :=
  { inputs := fun _ hi => by cases hi with | head => exact ⟨_, _, _, _, _, rfl⟩ | tail _ h => cases h
    outputs := fun _ ho => by
      cases ho with
      | head => exact ⟨_, _, _, _, _, _, rfl⟩
      | tail _ ho => cases fee with | none => cases ho | some _ =>
        cases ho with | head => exact ⟨_, _, _, _, _, _, rfl⟩ | tail _ h => cases h
    counts := ⟨(by decide : 1 < 2 ^ 32),
      match fee with | none => (by decide : 1 < 2 ^ 32) | some _ => (by decide : 2 < 2 ^ 32)⟩
    hashes := rfl, current := Nat.zero_lt_one, path := Nat.zero_le _, computed := rfl }

def testEnv (cmr : Hash256) : ElementsEnv := sampleRun cmr .zero 1 1 none
theorem testEnv_wf (cmr : Hash256) : (testEnv cmr).WF := sampleRun_wf cmr .zero 1 1 none

end Examples.Common
