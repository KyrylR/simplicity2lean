import Simplicity2Lean
open Simplicity Simplicity2Lean
namespace Examples.P2MS

def s0 : Skel ElementsJet :=
  .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private theorem cmr_s0 : s0.cmr ElementsJet.jetRoot = .ofBitVec 0xe56d6a389be8990b0737ef46b172d1fd30d7272d504e2aa5da591e4e5e5ec945#256 := by simp only [s0, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s1 : Skel ElementsJet :=
  .word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
private theorem cmr_s1 : s1.cmr ElementsJet.jetRoot = .ofBitVec 0xcbadb9ccfa7d27af6b32417b4201ec9094f90726790512e71e59a3eb160e84b5#256 := by simp only [s1, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s2 : Skel ElementsJet :=
  .word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9
private theorem cmr_s2 : s2.cmr ElementsJet.jetRoot = .ofBitVec 0xca657b14782c1328e63100f934c5ebf4e255ad7325eb3f9411cc62bf983056b3#256 := by simp only [s2, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s3 : Skel ElementsJet := .pair (.drop (.drop .iden)) .iden
private theorem cmr_s3 : s3.cmr ElementsJet.jetRoot = .ofBitVec 0xc8a30ca0eee58fd1e90fbaa9af96940e5ac471e5b697f7e047a18b7861c957e5#256 := by simp only [s3, Skel.cmr]; decide +kernel
def s4 : Skel ElementsJet := .pair (.drop (.take .iden)) (.take .iden)
private theorem cmr_s4 : s4.cmr ElementsJet.jetRoot = .ofBitVec 0x10eca0dc4bb42451520eddf6c11cc36f445fd160dcd92224391aa16cc8287e2f#256 := by simp only [s4, Skel.cmr]; decide +kernel
def s5 : Skel ElementsJet :=
  .comp (.pair (.drop (.drop (.take .iden))) (.take .iden))
    (.comp (.pair (.comp .unit (.jet .sigAllHash)) .iden)
    (.comp (.pair (.comp (.pair s4 (.drop (.drop .iden))) (.jet (.core (.curve .bip0340Verify)))) .unit)
    (.drop .iden)))
private theorem cmr_s5 : s5.cmr ElementsJet.jetRoot = .ofBitVec 0x4778b66e3528dfdd71b0510b3bfe87c3805dee0bb70f1e2687e14b185d6c0e7d#256 := by simp only [s5, Skel.cmr, cmr_s4]; decide +kernel
def s6 : Skel ElementsJet :=
  .comp (.pair (.comp (.drop (.take .iden)) (.jet (.core (.scalar (.increment .w8))))) .iden)
    (.comp (.pair (.comp (.comp (.take (.take .iden)) (.comp .iden (.jet (.core (.scalar (.complement .w1))))))
        (.jet (.core .verify))) (.take (.drop .iden))) (.drop .iden))
private theorem cmr_s6 : s6.cmr ElementsJet.jetRoot = .ofBitVec 0x7439e0d89ce4ce5551119ff9236c4b09b5249a350cb8e12d6b52893fca3f9f57#256 := by simp only [s6, Skel.cmr]; decide +kernel
def s7 : Skel ElementsJet :=
  .comp s3 (.case (.drop (.take .iden)) (.comp (.pair s5 s6) (.drop .iden)))
private theorem cmr_s7 : s7.cmr ElementsJet.jetRoot = .ofBitVec 0x71ef1729990b987cda4098d025257b0d3c1b47db43fd47b14fde2fd83c5f8be4#256 := by simp only [s7, Skel.cmr, cmr_s3, cmr_s5, cmr_s6]; decide +kernel
def s8 : Skel ElementsJet := .drop (.take (.drop (.take .iden)))
private theorem cmr_s8 : s8.cmr ElementsJet.jetRoot = .ofBitVec 0x0d5909bb4cfe1b86f3701a32e7b34d901fbae4d6109d3f90599a8b6d42c6c444#256 := by simp only [s8, Skel.cmr]; decide +kernel
def s9 : Skel ElementsJet := .drop (.drop (.take (.drop (.drop .iden))))
private theorem cmr_s9 : s9.cmr ElementsJet.jetRoot = .ofBitVec 0x4610f5fc087b1857bc581f3e7e898950d37fe31f5cb495ea808aec12ecb2912c#256 := by simp only [s9, Skel.cmr]; decide +kernel
def s10 : Skel ElementsJet :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop s9) s9)) s7) .iden)
    (.comp (.pair (.comp .unit (.word 3 0x02)) .iden)
    (.comp (.pair (.comp (.comp s4 (.jet (.core (.scalar (.eq .w8))))) (.jet (.core .verify))) .unit)
    (.drop .iden)))
private theorem cmr_s10 : s10.cmr ElementsJet.jetRoot = .ofBitVec 0x441caed7ee4ce9960c3c42842568a18dbad591bff3646b1370ef8ffee8db4ae5#256 := by simp only [s10, Skel.cmr, wordCmr_eq_fast, cmr_s4, cmr_s7, cmr_s9]; decide +kernel
def s11 : Skel ElementsJet :=
  .comp (.pair (.comp (.pair (.comp .unit (.word 3 0x00)) (.pair (.drop (.take (.take .iden))) (.take (.take .iden))))
        s7) .iden)
    (.comp (.pair (.comp (.pair (.take .iden) (.pair (.drop s8) s8)) s7) .iden) s10)
private theorem cmr_s11 : s11.cmr ElementsJet.jetRoot = .ofBitVec 0xd528a5fcdeb891644242dead8c56a73df50971dc2dd8c0b1b017df3e5d84e72f#256 := by simp only [s11, Skel.cmr, wordCmr_eq_fast, cmr_s7, cmr_s8, cmr_s10]; decide +kernel

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2942011774)) (BitVec.ofNat (nat_lit 32) (nat_lit 4290251270))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4195956259)) (BitVec.ofNat (nat_lit 32) (nat_lit 1203208317))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3236394218)) (BitVec.ofNat (nat_lit 32) (nat_lit 4096204133))
  (BitVec.ofNat (nat_lit 32) (nat_lit 643062117)) (BitVec.ofNat (nat_lit 32) (nat_lit 3025001534))
def skel : Skel ElementsJet :=
  .comp (.pair (.pair (.comp .unit s0) (.pair (.comp .unit s1) (.comp .unit s2))) .iden)
    (.comp (.pair (.comp (.pair (.take .iden) .witness) (.comp (.pair (.take .iden) .iden) (.comp s3 s11)))
      .unit) (.drop .iden))
theorem skel_cmr : skel.cmr ElementsJet.jetRoot = cmr := by simp only [skel, Skel.cmr, cmr_s0, cmr_s1, cmr_s2, cmr_s3, cmr_s11]; decide +kernel

end Examples.P2MS
