import Simplicity2Lean.Foundation

open Simplicity Simplicity2Lean CoreJet

namespace Examples.Common

-- Keep existing qualified references working while authors migrate to the foundation.
export Simplicity2Lean (wp_verify jet_signed wp_verify_bit wp_assert wp_eq wp_le wp_eq256
  jet_wp_map jet_wp_word_unary jet_lookup)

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
