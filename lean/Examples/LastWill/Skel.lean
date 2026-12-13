import Simplicity2Lean
open Simplicity Simplicity2Lean
namespace Examples.LastWill

def s0 : Skel ElementsJet := .comp (.pair .iden .unit) (.case (.fail .zero .zero) (.take .iden))
def s1 : Skel ElementsJet :=
  .comp (.pair (.comp (.take .iden)
        (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))) .iden)
    (.comp (.pair (.comp (.comp (.pair (.drop (.drop .iden)) (.take .iden))
            (.jet (.core (.scalar (.le .w16)))))
          (.jet (.core .verify))) .unit)
    (.drop .iden))
def s2 : Skel ElementsJet :=
  .comp (.pair (.comp (.comp (.pair (.comp .unit (.word 5 0x00000002)) (.comp .unit (.jet .version)))
          (.jet (.core (.scalar (.le .w32)))))
        (.jet (.core .verify)))
      (.comp (.pair (.comp (.comp (.comp .unit (.jet .currentSequence))
              (.jet (.core (.scalar .parseSequence)))) s0) .iden) s1))
    (.drop .iden)
def s3 : Skel ElementsJet := .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def s4 : Skel ElementsJet :=
  .comp (.pair (.comp .unit (.jet .sigAllHash)) .iden)
    (.comp (.pair (.comp (.pair (.pair (.drop (.take .iden)) (.take .iden)) (.drop (.drop .iden)))
          (.jet (.core (.curve .bip0340Verify)))) .unit)
    (.drop .iden))
def s5 : Skel ElementsJet :=
  .pair (.comp (.take .iden) s2)
    (.comp (.pair (.comp .unit s3) .iden)
      (.comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden))) s4) .unit) (.drop .iden)))
def s6 : Skel ElementsJet := .word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
def s7 : Skel ElementsJet := .word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9
def s8 : Skel ElementsJet :=
  .pair (.comp (.comp (.pair (.drop (.take .iden)) (.take .iden)) (.jet (.core .eq256)))
      (.jet (.core .verify)))
    (.comp (.pair (.comp (.comp (.comp (.comp .unit (.word 5 0x00000001)) (.jet .outputIsFee)) s0)
          (.jet (.core .verify))) .unit)
      (.drop .iden))
def s9 : Skel ElementsJet :=
  .pair (.comp (.comp (.pair (.comp .unit (.jet .numOutputs)) (.comp .unit (.word 5 0x00000002)))
        (.jet (.core (.scalar (.eq .w32)))))
      (.jet (.core .verify)))
    (.comp (.pair (.comp .unit (.jet .currentScriptHash)) .iden)
      (.comp (.pair (.comp (.comp (.comp .unit (.word 5 0x00000000)) (.jet .outputScriptHash)) s0)
          .iden)
      (.comp s8 (.drop .iden))))
def s10 : Skel ElementsJet :=
  .comp (.pair (.comp .unit s7) .iden)
    (.comp (.pair (.comp (.pair (.take .iden) (.drop .iden)) s4)
        (.comp (.pair (.comp .unit (.comp s9 (.drop .iden))) .unit) (.drop .iden)))
    (.drop .iden))
def s11 : Skel ElementsJet :=
  .case (.comp (.take .iden)
      (.comp (.pair (.comp .unit s6) .iden)
      (.comp (.pair (.comp (.pair (.take .iden) (.drop .iden)) s4) .unit) (.drop .iden))))
    (.comp (.take .iden) s10)

private theorem cmr_w0 : Merkle.wordCmr 4 0x6540 =
    .ofBitVec 0xd962ef31487c34fbc28a86bfc91130b18aca65329c1101f95a2515c892252b71#256 := by
  simp only [wordCmr_eq_fast]; decide +kernel
private theorem cmr_w1 : Merkle.wordCmr 5 0x00000002 =
    .ofBitVec 0xb6a12130a01e61a3fe6f1a08438efe0f1dedc8e66896b3670bdbf3e914c8171f#256 := by
  simp only [wordCmr_eq_fast]; decide +kernel
private theorem cmr_s0 : s0.cmr ElementsJet.jetRoot =
    .ofBitVec 0xdd67fc7774adaf0519ee441bbe5649f2f55133564903721de4735f14d067ca2a#256 := by
  simp only [s0, Skel.cmr]; decide +kernel
private theorem cmr_s1 : s1.cmr ElementsJet.jetRoot =
    .ofBitVec 0x30bfcf6310aaf44977c178b8e4455727d4e74a91578ef62f35ca630fe2098818#256 := by
  simp only [s1, Skel.cmr]; decide +kernel
private theorem cmr_s2 : s2.cmr ElementsJet.jetRoot =
    .ofBitVec 0x90062b5f322e65c1c03df7bb4577d77588fec38d9e130a6fa6a682c987ddee31#256 := by
  simp only [s2, Skel.cmr, cmr_w1, cmr_s0, cmr_s1]; decide +kernel
private theorem cmr_s3 : s3.cmr ElementsJet.jetRoot =
    .ofBitVec 0xe56d6a389be8990b0737ef46b172d1fd30d7272d504e2aa5da591e4e5e5ec945#256 := by
  simp only [s3, Skel.cmr, wordCmr_eq_fast]; decide +kernel
private theorem cmr_s4 : s4.cmr ElementsJet.jetRoot =
    .ofBitVec 0x98b90ab13567b6b35a64ff54c0db2d086661c437c9a1861621ed8bf0bfbfdc18#256 := by
  simp only [s4, Skel.cmr]; decide +kernel
private theorem cmr_s5 : s5.cmr ElementsJet.jetRoot =
    .ofBitVec 0x27938f2ebf794e349e19a6a68639321dc75a7d79ff4a43e25ec0763df5b32c33#256 := by
  simp only [s5, Skel.cmr, cmr_s2, cmr_s3, cmr_s4]; decide +kernel
private theorem cmr_s6 : s6.cmr ElementsJet.jetRoot =
    .ofBitVec 0xcbadb9ccfa7d27af6b32417b4201ec9094f90726790512e71e59a3eb160e84b5#256 := by
  simp only [s6, Skel.cmr, wordCmr_eq_fast]; decide +kernel
private theorem cmr_s7 : s7.cmr ElementsJet.jetRoot =
    .ofBitVec 0xca657b14782c1328e63100f934c5ebf4e255ad7325eb3f9411cc62bf983056b3#256 := by
  simp only [s7, Skel.cmr, wordCmr_eq_fast]; decide +kernel
private theorem cmr_w2 : Merkle.wordCmr 5 0x00000000 =
    .ofBitVec 0xf9bfa626d025ff46f4571015bd6e42e6b68d834783bf6e638c56871b2ca081e2#256 := by
  simp only [wordCmr_eq_fast]; decide +kernel
private theorem cmr_w3 : Merkle.wordCmr 5 0x00000001 =
    .ofBitVec 0xaf8eb8dc524f44038d45c48d83dfcb8677ae7ee660bf4038290e8084378a50c1#256 := by
  simp only [wordCmr_eq_fast]; decide +kernel
private theorem cmr_s8 : s8.cmr ElementsJet.jetRoot =
    .ofBitVec 0x4f15b5ab955cff15fa7b3a6a581ed6120d0d53025dfc834d7f18816f9585070b#256 := by
  simp only [s8, Skel.cmr, cmr_w3, cmr_s0]; decide +kernel
private theorem cmr_s9 : s9.cmr ElementsJet.jetRoot =
    .ofBitVec 0x1c3e066ad1f04be6f0bc4eeb6618226f0153dd760928dba52b29dbcbbe5030b3#256 := by
  simp only [s9, Skel.cmr, cmr_w1, cmr_w2, cmr_s0, cmr_s8]; decide +kernel
private theorem cmr_s10 : s10.cmr ElementsJet.jetRoot =
    .ofBitVec 0xad42d137776bb8a4659d7d4b40382c688df556d79c63abd4de647f21be6937bd#256 := by
  simp only [s10, Skel.cmr, cmr_s4, cmr_s7, cmr_s9]; decide +kernel
private theorem cmr_s11 : s11.cmr ElementsJet.jetRoot =
    .ofBitVec 0x64a80b6e2b6595420203a4596583ba61b187cd438804f07e5ebd6f9e18068287#256 := by
  simp only [s11, Skel.cmr, cmr_s4, cmr_s6, cmr_s10]; decide +kernel

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 923078464)) (BitVec.ofNat (nat_lit 32) (nat_lit 1510725689))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2019867343)) (BitVec.ofNat (nat_lit 32) (nat_lit 2783595040))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1481442664)) (BitVec.ofNat (nat_lit 32) (nat_lit 633752190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2941614466)) (BitVec.ofNat (nat_lit 32) (nat_lit 3743344606))

def skel : Skel ElementsJet :=
  .comp (.pair .witness .iden)
    (.case (.comp (.take .iden)
        (.comp (.pair (.comp .unit (.word 4 0x6540)) .iden) (.comp s5 (.drop .iden)))) s11)

theorem skel_cmr : skel.cmr ElementsJet.jetRoot = cmr := by
  simp only [skel, Skel.cmr, cmr_w0, cmr_s5, cmr_s11]; decide +kernel

end Examples.LastWill
