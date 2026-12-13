import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean CoreJet

namespace Examples.Common

/-- SimplicityHL's `checksig(pk, sig)` skeleton pattern: hashes the transaction
with `sig_all_hash` and runs `bip_0340_verify` on `(pk, msg, sig)`. -/
def checksigSkel : Skel ElementsJet :=
  .comp (.pair (.comp .unit (.jet .sigAllHash)) .iden)
    (.comp (.pair (.comp (.pair (.pair (.drop (.take .iden)) (.take .iden)) (.drop (.drop .iden)))
      (.jet (.core (.curve .bip0340Verify)))) .unit) (.drop .iden))

/-- On success `bip_0340_verify` records a valid BIP-340 signature in the trace. -/
theorem wp_verify (env : ElementsEnv) (pk : BitVec 256) (sig : UVal) (tr : ElementsTrace)
    {Q : UVal → ElementsTrace → Prop}
    (next : ∀ tr', SignedBy pk.toNat env tr' → Q .unit tr') :
    wp ElementsJet.jetSem env (.jet (.core (.curve .bip0340Verify))) Q
      (.pair (.pair (toU_word 8 pk) (toU (ofHash256 env.sigAllHash))) sig) tr := by
  rintro ⟨⟨key, msg⟩, r, s⟩ ⟨⟩ h he
  rw [← toU_word_eq] at h
  obtain ⟨hk, hm⟩ := UVal.pair.inj (UVal.pair.inj h).1
  cases toU_inj hk
  cases toU_inj hm
  change CurveJet.verify (Secp.bip0340Verify _ _ (SecpJet.read r) (SecpJet.read s)) = some () at he
  simp [CurveJet.verify, SecpJet.read, ofHash256, Bijection.right_inv] at he
  have hkey : (Ty.wordEquiv 8).invFun pk = SecpJet.write pk.toNat := by
    simp only [SecpJet.write, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine next _ ⟨r, s, ?_, he⟩
  rw [← hkey]
  exact List.mem_cons_self

theorem wp_checksig (env : ElementsEnv) (pk : BitVec 256) (sig : UVal) (tr : ElementsTrace)
    {Q : UVal → ElementsTrace → Prop}
    (next : ∀ tr', SignedBy pk.toNat env tr' → Q .unit tr') :
    wp ElementsJet.jetSem env checksigSkel Q (.pair (toU_word 8 pk) sig) tr := by
  intro _ _ _ he
  cases Option.some.inj he
  exact wp_verify env pk sig _ next

theorem toU_ofU32 (x : BitVec 32) : toU (ofU32 x) = toU_word 5 x := toU_word_eq 5 x

theorem toU_write (w : BitWidth) (x : BitVec (2 ^ w.exp)) :
    toU (w.write x) = toU_word w.exp x := toU_word_eq w.exp x

theorem wp_verify_bit (env : ElementsEnv) (b : Bool) (tr : ElementsTrace)
    {Q : UVal → ElementsTrace → Prop} (next : ∀ tr', b = true → Q .unit tr') :
    wp ElementsJet.jetSem env (.jet (.core .verify)) Q (toU (ofBit b)) tr :=
  jet_wp_elim fun _ hv => by
    cases b with
    | false => cases hv
    | true => exact next _ rfl

theorem wp_assert (env : ElementsEnv) {A : Ty} (j : CoreJet A (.word 0)) (a : A.Sem) (b : Bool)
    (tr : ElementsTrace) {Q : UVal → ElementsTrace → Prop} (h : j.eval a = some (ofBit b))
    (next : ∀ tr', b = true → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core j)) (.jet (.core .verify))) Q (toU a) tr :=
  jet_wp_val h (wp_verify_bit env b _ next)

theorem wp_eq (env : ElementsEnv) (w : BitWidth) (x y : BitVec (2 ^ w.exp)) (tr : ElementsTrace)
    {Q : UVal → ElementsTrace → Prop} (next : ∀ tr', x = y → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.eq w)))) (.jet (.core .verify)))
      Q (.pair (toU_word w.exp x) (toU_word w.exp y)) tr := by
  rw [← toU_word_eq, ← toU_word_eq]
  exact wp_assert env (.scalar (.eq w)) (w.write x, w.write y) (x == y) tr
    (by simp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write, Bijection.right_inv])
    fun tr' h => next tr' (eq_of_beq h)

theorem wp_le (env : ElementsEnv) (w : WordWidth) (x y : BitVec (2 ^ w.bit.exp)) (tr : ElementsTrace)
    {Q : UVal → ElementsTrace → Prop} (next : ∀ tr', x.toNat ≤ y.toNat → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.le w)))) (.jet (.core .verify)))
      Q (.pair (toU_word w.bit.exp x) (toU_word w.bit.exp y)) tr := by
  rw [← toU_word_eq, ← toU_word_eq]
  exact wp_assert env (.scalar (.le w)) (w.bit.write x, w.bit.write y) (decide (x.toNat ≤ y.toNat)) tr
    (by simp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write, Bijection.right_inv])
    fun tr' h => next tr' (of_decide_eq_true h)

theorem wp_eq256 (env : ElementsEnv) (x y : Hash256) (tr : ElementsTrace)
    {Q : UVal → ElementsTrace → Prop} (next : ∀ tr', x = y → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core .eq256)) (.jet (.core .verify)))
      Q (.pair (toU (ofHash256 x)) (toU (ofHash256 y))) tr :=
  wp_assert env .eq256 (ofHash256 x, ofHash256 y) (decide (x = y)) tr
    (by simp only [CoreJet.eval, toHash256, ofHash256, Bijection.right_inv, Hash256.ofBitVec_toBitVec])
    fun tr' h => next tr' (of_decide_eq_true h)

/-- A prepared one-input Elements run committing to `cmr`, with an optional fee output. -/
def sampleRun (cmr spent : Hash256) (value change : BitVec 64) (fee : Option (BitVec 64)) :
    ElementsEnv :=
  let i := Elements.prepareInput ⟨.zero, 0, 0xffffffff, .zero, none, spent⟩ none
    (.explicit Elements.lbtcAsset) (.explicit value) ⟨.zero, .zero, .absent, .absent, [], []⟩
  let o₀ := Elements.prepareOutput (.explicit Elements.lbtcAsset) (.explicit change) .absent
    [0x51] [] []
  let outs := match fee with
    | none => [o₀]
    | some f => [o₀, Elements.prepareOutput (.explicit Elements.lbtcAsset) (.explicit f) .absent [] [] []]
  Elements.run (Elements.prepareCache ⟨⟨2, 0, .zero⟩, [i], outs⟩)
    ⟨0xbe, .ofBitVec (BitVec.ofNat 256 Secp.G.1), cmr, []⟩ .zero 0

theorem sampleRun_wf (cmr spent : Hash256) (value change : BitVec 64) (fee : Option (BitVec 64)) :
    (sampleRun cmr spent value change fee).WF where
  inputs _ hi := by cases List.mem_singleton.mp hi; exact ⟨_, _, _, _, _, rfl⟩
  outputs _ ho := by
    cases fee with
    | none => cases List.mem_singleton.mp ho; exact ⟨_, _, _, _, _, _, rfl⟩
    | some _ =>
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨_, _, _, _, _, _, rfl⟩
      cases List.mem_singleton.mp ho; exact ⟨_, _, _, _, _, _, rfl⟩
  counts := by cases fee; exact (by decide : 1 < 2 ^ 32 ∧ 1 < 2 ^ 32); exact (by decide : 1 < 2 ^ 32 ∧ 2 < 2 ^ 32)
  hashes := rfl
  current := Nat.zero_lt_one
  path := Nat.zero_le _
  computed := rfl

/-- A one-input, one-output Elements run committing to this script. -/
def testEnv (cmr : Hash256) : ElementsEnv := sampleRun cmr .zero 1 1 none

theorem testEnv_wf (cmr : Hash256) : (testEnv cmr).WF := sampleRun_wf cmr .zero 1 1 none

end Examples.Common
