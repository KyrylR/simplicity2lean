import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean

namespace Examples.Schnorr

/-- On success the jet supplies a signature, even for an untyped witness. -/
theorem wp_verify (env : ElementsEnv) (pk : BitVec 256) (sig : UVal) {Q : Prop}
    (next : (∃ r s, Secp.bip0340Verify pk.toNat env.sigAllHash.toBitVec.toNat r s = true) → Q) :
    wp ElementsJet.jetSem env (.jet (.core (.curve .bip0340Verify))) (fun _ => Q)
      (.pair (.pair (toU_word 8 pk) (toU (CoreJet.ofHash256 env.sigAllHash))) sig) := by
  rintro ⟨⟨key, msg⟩, r, s⟩ ⟨⟩ h he
  rw [← toU_word_eq] at h
  obtain ⟨hk, hm⟩ := UVal.pair.inj (UVal.pair.inj h).1
  cases toU_inj hk
  cases toU_inj hm
  change CurveJet.verify (Secp.bip0340Verify _ _ (SecpJet.read r) (SecpJet.read s)) = some () at he
  simp [CurveJet.verify, SecpJet.read, CoreJet.ofHash256, Bijection.right_inv] at he
  exact next ⟨_, _, he⟩

/-- A one-input, one-output Elements run committing to this script. -/
def testEnv (cmr : Hash256) : ElementsEnv :=
  let i := Elements.prepareInput ⟨.zero, 0, 0xffffffff, .zero, none, .zero⟩ none
    (.explicit Elements.lbtcAsset) (.explicit 1) ⟨.zero, .zero, .absent, .absent, [], []⟩
  let o := Elements.prepareOutput (.explicit Elements.lbtcAsset) (.explicit 1) .absent [0x51] [] []
  Elements.run (Elements.prepareCache ⟨⟨2, 0, .zero⟩, [i], [o]⟩)
    ⟨0xbe, .ofBitVec (BitVec.ofNat 256 Secp.G.1), cmr, []⟩ .zero 0

theorem testEnv_wf (cmr : Hash256) : (testEnv cmr).WF where
  inputs := by
    intro i hi
    cases List.mem_singleton.mp hi
    exact ⟨_, _, _, _, _, rfl⟩
  outputs := by
    intro o ho
    cases List.mem_singleton.mp ho
    exact ⟨_, _, _, _, _, _, rfl⟩
  counts := by change 1 < 2^32 ∧ 1 < 2^32; decide +kernel
  hashes := rfl
  current := Nat.zero_lt_one
  path := Nat.zero_le _
  computed := rfl

end Examples.Schnorr
