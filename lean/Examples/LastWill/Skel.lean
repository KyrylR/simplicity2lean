import Simplicity2Lean
open Simplicity Simplicity2Lean
namespace Examples.LastWill

def s0 : Skel ElementsJet := .word 5 0x00000002
private theorem cmr_s0 : s0.cmr ElementsJet.jetRoot = .ofBitVec 0xb6a12130a01e61a3fe6f1a08438efe0f1dedc8e66896b3670bdbf3e914c8171f#256 := by simp only [s0, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s1 : Skel ElementsJet := .comp (.pair .iden .unit) (.case (.fail .zero .zero) (.take .iden))
private theorem cmr_s1 : s1.cmr ElementsJet.jetRoot = .ofBitVec 0xdd67fc7774adaf0519ee441bbe5649f2f55133564903721de4735f14d067ca2a#256 := by simp only [s1, Skel.cmr]; decide +kernel
def s2 : Skel ElementsJet :=
  .comp (.pair (.comp (.take .iden) (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero))))
      .iden)
    (.comp (.pair (.comp (.comp (.pair (.drop (.drop .iden)) (.take .iden)) (.jet (.core (.scalar (.le .w16)))))
        (.jet (.core .verify))) .unit) (.drop .iden))
private theorem cmr_s2 : s2.cmr ElementsJet.jetRoot = .ofBitVec 0x30bfcf6310aaf44977c178b8e4455727d4e74a91578ef62f35ca630fe2098818#256 := by simp only [s2, Skel.cmr]; decide +kernel
def s3 : Skel ElementsJet :=
  .comp (.pair (.comp (.comp (.pair (.comp .unit s0) (.comp .unit (.jet .version))) (.jet (.core (.scalar (.le .w32)))))
        (.jet (.core .verify)))
      (.comp (.pair (.comp (.comp (.comp .unit (.jet .currentSequence)) (.jet (.core (.scalar .parseSequence)))) s1)
          .iden) s2)) (.drop .iden)
private theorem cmr_s3 : s3.cmr ElementsJet.jetRoot = .ofBitVec 0x90062b5f322e65c1c03df7bb4577d77588fec38d9e130a6fa6a682c987ddee31#256 := by simp only [s3, Skel.cmr, cmr_s0, cmr_s1, cmr_s2]; decide +kernel
def s4 : Skel ElementsJet :=
  .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private theorem cmr_s4 : s4.cmr ElementsJet.jetRoot = .ofBitVec 0xe56d6a389be8990b0737ef46b172d1fd30d7272d504e2aa5da591e4e5e5ec945#256 := by simp only [s4, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s5 : Skel ElementsJet := .pair (.drop (.take .iden)) (.take .iden)
private theorem cmr_s5 : s5.cmr ElementsJet.jetRoot = .ofBitVec 0x10eca0dc4bb42451520eddf6c11cc36f445fd160dcd92224391aa16cc8287e2f#256 := by simp only [s5, Skel.cmr]; decide +kernel
def s6 : Skel ElementsJet :=
  .comp (.pair (.comp .unit (.jet .sigAllHash)) .iden)
    (.comp (.pair (.comp (.pair s5 (.drop (.drop .iden))) (.jet (.core (.curve .bip0340Verify)))) .unit)
    (.drop .iden))
private theorem cmr_s6 : s6.cmr ElementsJet.jetRoot = .ofBitVec 0x98b90ab13567b6b35a64ff54c0db2d086661c437c9a1861621ed8bf0bfbfdc18#256 := by simp only [s6, Skel.cmr, cmr_s5]; decide +kernel
def s7 : Skel ElementsJet :=
  .pair (.comp (.take .iden) s3)
    (.comp (.pair (.comp .unit s4) .iden)
      (.comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden))) s6) .unit) (.drop .iden)))
private theorem cmr_s7 : s7.cmr ElementsJet.jetRoot = .ofBitVec 0x27938f2ebf794e349e19a6a68639321dc75a7d79ff4a43e25ec0763df5b32c33#256 := by simp only [s7, Skel.cmr, cmr_s3, cmr_s4, cmr_s6]; decide +kernel
def s8 : Skel ElementsJet :=
  .word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
private theorem cmr_s8 : s8.cmr ElementsJet.jetRoot = .ofBitVec 0xcbadb9ccfa7d27af6b32417b4201ec9094f90726790512e71e59a3eb160e84b5#256 := by simp only [s8, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s9 : Skel ElementsJet := .comp (.pair (.take .iden) (.drop .iden)) s6
private theorem cmr_s9 : s9.cmr ElementsJet.jetRoot = .ofBitVec 0x28b71422bd54813df4250f0cd1580265a0366b8b0c33e29b33b91c9c4754e84b#256 := by simp only [s9, Skel.cmr, cmr_s6]; decide +kernel
def s10 : Skel ElementsJet :=
  .word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9
private theorem cmr_s10 : s10.cmr ElementsJet.jetRoot = .ofBitVec 0xca657b14782c1328e63100f934c5ebf4e255ad7325eb3f9411cc62bf983056b3#256 := by simp only [s10, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s11 : Skel ElementsJet := .word 5 0x00000000
private theorem cmr_s11 : s11.cmr ElementsJet.jetRoot = .ofBitVec 0xf9bfa626d025ff46f4571015bd6e42e6b68d834783bf6e638c56871b2ca081e2#256 := by simp only [s11, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s12 : Skel ElementsJet := .word 5 0x00000001
private theorem cmr_s12 : s12.cmr ElementsJet.jetRoot = .ofBitVec 0xaf8eb8dc524f44038d45c48d83dfcb8677ae7ee660bf4038290e8084378a50c1#256 := by simp only [s12, Skel.cmr, wordCmr_eq_fast]; decide +kernel
def s13 : Skel ElementsJet :=
  .comp (.pair (.comp (.comp (.comp .unit s11) (.jet .outputScriptHash)) s1) .iden)
    (.comp (.pair (.comp (.comp s5 (.jet (.core .eq256))) (.jet (.core .verify)))
      (.comp (.pair (.comp (.comp (.comp (.comp .unit s12) (.jet .outputIsFee)) s1) (.jet (.core .verify)))
          .unit) (.drop .iden))) (.drop .iden))
private theorem cmr_s13 : s13.cmr ElementsJet.jetRoot = .ofBitVec 0xb788901c286b3612962ac641402a2b5b72f3d3e7f8e8c2fa0d3cbbe63017b580#256 := by simp only [s13, Skel.cmr, cmr_s1, cmr_s5, cmr_s11, cmr_s12]; decide +kernel
def s14 : Skel ElementsJet :=
  .comp .unit
    (.comp (.pair (.comp (.comp (.pair (.comp .unit (.jet .numOutputs)) (.comp .unit s0))
          (.jet (.core (.scalar (.eq .w32))))) (.jet (.core .verify)))
      (.comp (.pair (.comp .unit (.jet .currentScriptHash)) .iden) s13)) (.drop .iden))
private theorem cmr_s14 : s14.cmr ElementsJet.jetRoot = .ofBitVec 0x50715bab6e76c4b61b82afda90429bcb643f78d3e5ad9b4ed20b97dcd84de45f#256 := by simp only [s14, Skel.cmr, cmr_s0, cmr_s13]; decide +kernel
def s15 : Skel ElementsJet :=
  .case (.comp (.take .iden)
      (.comp (.pair (.comp .unit s8) .iden) (.comp (.pair s9 .unit) (.drop .iden))))
    (.comp (.take .iden)
      (.comp (.pair (.comp .unit s10) .iden)
      (.comp (.pair s9 (.comp (.pair s14 .unit) (.drop .iden))) (.drop .iden))))
private theorem cmr_s15 : s15.cmr ElementsJet.jetRoot = .ofBitVec 0x64a80b6e2b6595420203a4596583ba61b187cd438804f07e5ebd6f9e18068287#256 := by simp only [s15, Skel.cmr, cmr_s8, cmr_s9, cmr_s10, cmr_s14]; decide +kernel

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 923078464)) (BitVec.ofNat (nat_lit 32) (nat_lit 1510725689))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2019867343)) (BitVec.ofNat (nat_lit 32) (nat_lit 2783595040))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1481442664)) (BitVec.ofNat (nat_lit 32) (nat_lit 633752190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2941614466)) (BitVec.ofNat (nat_lit 32) (nat_lit 3743344606))
def skel : Skel ElementsJet :=
  .comp (.pair .witness .iden)
    (.case (.comp (.take .iden)
        (.comp (.pair (.comp .unit (.word 4 0x6540)) .iden) (.comp s7 (.drop .iden)))) s15)
theorem skel_cmr : skel.cmr ElementsJet.jetRoot = cmr := by simp only [skel, Skel.cmr, wordCmr_eq_fast, cmr_s7, cmr_s15]; decide +kernel

end Examples.LastWill
