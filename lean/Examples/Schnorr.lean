import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean CoreJet

namespace Examples.Schnorr

/-- On success the jet supplies a signature, even for an untyped witness. -/
theorem wp_verify (env : ElementsEnv) (pk : BitVec 256) (sig : UVal) {Q : Prop}
    (next : (∃ r s, Secp.bip0340Verify pk.toNat env.sigAllHash.toBitVec.toNat r s = true) → Q) :
    wp ElementsJet.jetSem env (.jet (.core (.curve .bip0340Verify))) (fun _ => Q)
      (.pair (.pair (toU_word 8 pk) (toU (ofHash256 env.sigAllHash))) sig) := by
  rintro ⟨⟨key, msg⟩, r, s⟩ ⟨⟩ h he
  rw [← toU_word_eq] at h
  obtain ⟨hk, hm⟩ := UVal.pair.inj (UVal.pair.inj h).1
  cases toU_inj hk
  cases toU_inj hm
  change CurveJet.verify (Secp.bip0340Verify _ _ (SecpJet.read r) (SecpJet.read s)) = some () at he
  simp [CurveJet.verify, SecpJet.read, ofHash256, Bijection.right_inv] at he
  exact next ⟨_, _, he⟩

theorem wp_verify_bit (env : ElementsEnv) (b : Bool) {Q : UVal → Prop} (next : b = true → Q .unit) :
    wp ElementsJet.jetSem env (.jet (.core .verify)) Q (toU (ofBit b)) :=
  jet_wp_elim fun _ hv => by cases b with | false => cases hv | true => exact next rfl

theorem wp_assert (env : ElementsEnv) {A : Ty} (j : CoreJet A (.word 0)) (a : A.Sem) (b : Bool)
    {Q : UVal → Prop} (h : j.eval a = some (ofBit b)) (next : b = true → Q .unit) :
    wp ElementsJet.jetSem env (.comp (.jet (.core j)) (.jet (.core .verify))) Q (toU a) :=
  jet_wp_elim fun _ he => Option.some.inj (h.symm.trans he) ▸ wp_verify_bit env b next

theorem wp_eq (env : ElementsEnv) (w : BitWidth) (x y : BitVec (2 ^ w.exp)) {Q : UVal → Prop}
    (next : x = y → Q .unit) :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.eq w)))) (.jet (.core .verify)))
      Q (.pair (toU (w.write x)) (toU (w.write y))) :=
  wp_assert env (.scalar (.eq w)) (w.write x, w.write y) (x == y)
    (by simp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write, Bijection.right_inv])
    (fun h => next (eq_of_beq h))

theorem wp_le (env : ElementsEnv) (w : WordWidth) (x y : BitVec (2 ^ w.bit.exp)) {Q : UVal → Prop}
    (next : x.toNat ≤ y.toNat → Q .unit) :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.le w)))) (.jet (.core .verify)))
      Q (.pair (toU (w.bit.write x)) (toU (w.bit.write y))) :=
  wp_assert env (.scalar (.le w)) (w.bit.write x, w.bit.write y) (decide (x.toNat ≤ y.toNat))
    (by simp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write, Bijection.right_inv])
    (fun h => next (of_decide_eq_true h))

theorem wp_eq256 (env : ElementsEnv) (x y : Hash256) {Q : UVal → Prop} (next : x = y → Q .unit) :
    wp ElementsJet.jetSem env (.comp (.jet (.core .eq256)) (.jet (.core .verify)))
      Q (.pair (toU (ofHash256 x)) (toU (ofHash256 y))) :=
  wp_assert env .eq256 (ofHash256 x, ofHash256 y) (decide (x = y))
    (by simp only [CoreJet.eval, toHash256, ofHash256, Bijection.right_inv, Hash256.ofBitVec_toBitVec])
    (fun h => next (of_decide_eq_true h))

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

end Examples.Schnorr
