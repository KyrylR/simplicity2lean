import Simplicity2Lean
open Simplicity Simplicity2Lean
namespace Examples.HashLoop

def s0 : Skel ElementsJet := .pair (.take .iden) (.pair (.drop .iden) (.injl .unit))
private theorem cmr_s0 : s0.cmr ElementsJet.jetRoot = .ofBitVec 0xe42ff52fdb5e6f790aacefd8c20fa83838b8dc7090eecc522c6dc98ed1bdc659#256 := by simp only [s0, Skel.cmr]; decide +kernel
def s1 : Skel ElementsJet :=
  .pair (.take .iden)
    (.pair (.drop (.take (.take .iden))) (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))
private theorem cmr_s1 : s1.cmr ElementsJet.jetRoot = .ofBitVec 0x41c0a0b8cb5d27384e9ad22dc62af65a7a507190bfdeec0e0cfaec32f4c9e97a#256 := by simp only [s1, Skel.cmr]; decide +kernel
def s2 : Skel ElementsJet :=
  .comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden))) (.jet (.core (.sha256Ctx8Add .b1))))
      .iden)
    (.comp (.pair (.comp (.drop (.drop (.drop .iden))) (.jet (.core (.scalar (.all .w8))))) .iden)
    (.case (.injr (.drop (.take .iden)))
      (.injl (.comp (.drop (.take .iden)) (.jet (.core .sha256Ctx8Finalize))))))
private theorem cmr_s2 : s2.cmr ElementsJet.jetRoot = .ofBitVec 0x1dc06f86adf41a963599618acf10d580151edd9c354ad9406bf1cff9e41e19c6#256 := by simp only [s2, Skel.cmr]; decide +kernel
def s3 : Skel ElementsJet := .comp s1 (.comp s1 (.comp s1 s2))
private theorem cmr_s3 : s3.cmr ElementsJet.jetRoot = .ofBitVec 0x577899a793e7b883ade67382d75748e0c744407c7a5fa18dbf16bd2b3a8b78db#256 := by simp only [s3, Skel.cmr, cmr_s1, cmr_s2]; decide +kernel
def s4 : Skel ElementsJet := .pair (.take .iden) (.pair (.drop .iden) (.injr .unit))
private theorem cmr_s4 : s4.cmr ElementsJet.jetRoot = .ofBitVec 0x95790ebb45c89d58c5d581663bb79f31483a90759720982a738bfdfb7dfb8708#256 := by simp only [s4, Skel.cmr]; decide +kernel
def s5 : Skel ElementsJet :=
  .comp (.pair (.comp s0 s3) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s3))
private theorem cmr_s5 : s5.cmr ElementsJet.jetRoot = .ofBitVec 0x867328c79bd50f0fb861ff0c92ec21f6c3fe0cd591bb39be9e6b7ee7b013219a#256 := by simp only [s5, Skel.cmr, cmr_s0, cmr_s3, cmr_s4]; decide +kernel
def s6 : Skel ElementsJet :=
  .comp s1 (.comp (.pair (.comp s0 s5) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s5)))
private theorem cmr_s6 : s6.cmr ElementsJet.jetRoot = .ofBitVec 0xe9e5cb72cd15a064b65be2903651569bf76a2b7736b3b2cf928709cb607d62db#256 := by simp only [s6, Skel.cmr, cmr_s0, cmr_s1, cmr_s4, cmr_s5]; decide +kernel
def s7 : Skel ElementsJet :=
  .comp (.pair (.comp s0 s6) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s6))
private theorem cmr_s7 : s7.cmr ElementsJet.jetRoot = .ofBitVec 0xda067e0dc8859dbf558f55f529a3b323e70e24ee8ff1cc88618ca62b4fb9defe#256 := by simp only [s7, Skel.cmr, cmr_s0, cmr_s4, cmr_s6]; decide +kernel
def s8 : Skel ElementsJet :=
  .comp s1
    (.comp s1 (.comp (.pair (.comp s0 s7) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s7))))
private theorem cmr_s8 : s8.cmr ElementsJet.jetRoot = .ofBitVec 0xd795e51f88fa14235dc6a5b25fad03c08d1a62e546201a1f03c1a9b723230909#256 := by simp only [s8, Skel.cmr, cmr_s0, cmr_s1, cmr_s4, cmr_s7]; decide +kernel
def s9 : Skel ElementsJet :=
  .comp (.pair (.comp s0 s8) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s8))
private theorem cmr_s9 : s9.cmr ElementsJet.jetRoot = .ofBitVec 0x07146366fb4d2d13d171629041171cd90d0f44eb6bf26587fc51a36ec8e72051#256 := by simp only [s9, Skel.cmr, cmr_s0, cmr_s4, cmr_s8]; decide +kernel
def s10 : Skel ElementsJet :=
  .comp s1 (.comp (.pair (.comp s0 s9) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s9)))
private theorem cmr_s10 : s10.cmr ElementsJet.jetRoot = .ofBitVec 0x043e77c5f9b38ea40b70a5e976e6712a4bec5b47daf573e5f818ac4b4e0e96f2#256 := by simp only [s10, Skel.cmr, cmr_s0, cmr_s1, cmr_s4, cmr_s9]; decide +kernel
def s11 : Skel ElementsJet :=
  .comp (.pair (.comp s0 s10) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s10))
private theorem cmr_s11 : s11.cmr ElementsJet.jetRoot = .ofBitVec 0xe7cc6af4ae03f7c45b8660210ccc12b014fe14b19f9d5a241d20b72b82753145#256 := by simp only [s11, Skel.cmr, cmr_s0, cmr_s4, cmr_s10]; decide +kernel
def s12 : Skel ElementsJet :=
  .word 8 0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880
private theorem cmr_s12 : s12.cmr ElementsJet.jetRoot = .ofBitVec 0x868b7f991f86f6a96f45c305e8d47cd8508e47484006ce37cb96d973c0c46ddd#256 := by simp only [s12, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s13 : Skel ElementsJet :=
  .comp (.pair (.comp (.comp (.pair (.take .iden)
            (.comp (.drop (.take .iden))
              (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))))
          (.jet (.core .eq256))) (.jet (.core .verify))) .unit) (.drop .iden)
private theorem cmr_s13 : s13.cmr ElementsJet.jetRoot = .ofBitVec 0x2456c1862be65909565e81ff406eacc9ec7c2dd291cd9935adf707a1a1b486c0#256 := by simp only [s13, Skel.cmr]; decide +kernel
def s14 : Skel ElementsJet :=
  .comp (.pair (.comp (.pair (.take .iden) .unit)
        (.comp (.pair (.comp s0 s11) (.drop .iden)) (.case (.injl (.take .iden)) (.comp s4 s11))))
      .iden) (.comp (.pair (.comp .unit s12) .iden) s13)
private theorem cmr_s14 : s14.cmr ElementsJet.jetRoot = .ofBitVec 0x6ac8585b55377b3bf41efd5bdd3723197a80f5b3606a8f603b7809ead013b273#256 := by simp only [s14, Skel.cmr, cmr_s0, cmr_s4, cmr_s11, cmr_s12, cmr_s13]; decide +kernel

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2559339898)) (BitVec.ofNat (nat_lit 32) (nat_lit 475005216))
  (BitVec.ofNat (nat_lit 32) (nat_lit 676478443)) (BitVec.ofNat (nat_lit 32) (nat_lit 3370932060))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3915980996)) (BitVec.ofNat (nat_lit 32) (nat_lit 1782969955))
  (BitVec.ofNat (nat_lit 32) (nat_lit 85631792)) (BitVec.ofNat (nat_lit 32) (nat_lit 2674902329))
def skel : Skel ElementsJet := .comp (.pair (.comp .unit (.jet (.core .sha256Ctx8Init))) .iden) s14
theorem skel_cmr : skel.cmr ElementsJet.jetRoot = cmr := by simp only [skel, Skel.cmr, cmr_s14]; decide +kernel

end Examples.HashLoop
