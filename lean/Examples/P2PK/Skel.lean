import Simplicity2Lean
open Simplicity Simplicity2Lean
namespace Examples.P2PK

def s0 : Skel ElementsJet := .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

private theorem cmr_s0 : s0.cmr ElementsJet.jetRoot =
    .ofBitVec 0xe56d6a389be8990b0737ef46b172d1fd30d7272d504e2aa5da591e4e5e5ec945#256 := by
  simp only [s0, Skel.cmr, wordCmr_eq_fast]; decide +kernel

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 448545341)) (BitVec.ofNat (nat_lit 32) (nat_lit 1953423615))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4122708690)) (BitVec.ofNat (nat_lit 32) (nat_lit 1505674168))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2637274888)) (BitVec.ofNat (nat_lit 32) (nat_lit 2753943224))
  (BitVec.ofNat (nat_lit 32) (nat_lit 154049564)) (BitVec.ofNat (nat_lit 32) (nat_lit 1590154341))

def skel : Skel ElementsJet :=
  .comp (.pair (.pair (.comp .unit s0) (.comp .unit (.jet .sigAllHash))) .witness)
    (.jet (.core (.curve .bip0340Verify)))

theorem skel_cmr : skel.cmr ElementsJet.jetRoot = cmr := by
  simp only [skel, Skel.cmr, cmr_s0]; decide +kernel

end Examples.P2PK
