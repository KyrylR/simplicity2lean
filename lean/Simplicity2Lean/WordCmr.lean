import SimplicityCore.Spec.MerkleRoot

open Simplicity

namespace Simplicity2Lean

/-! Precomputed nibble CMRs and word type Merkle roots for fast pure-kernel `Merkle.wordCmr` evaluation without expanding per-bit scribe trees. -/

-- Precomputed 2-bit and 4-bit scribe CMRs, where the wildcard row holds the final entry (`3` or `15`).
private def pairCmr : Nat → Hash256
  | 0 => .ofBitVec 0xd7fe8db34cbe07fbbbbe2dfb5f93f67835f28251c5699d697e5329b1098e557d#256
  | 1 => .ofBitVec 0xc8acfd1ec3362653d5116e841ed1c85656a1b1404b27285cd5583292869dbea0#256
  | 2 => .ofBitVec 0xc05e06a0597a5ca6380337fa9ee62e6c756b80b98e26ec2e4cd8854d53a53ce1#256
  | _ => .ofBitVec 0xcadff522ee374c329fa844807ac2d8e74034c5ef19a40043149fcc1d5e14c2cb#256

private def nibCmr : Nat → Hash256
  | 0 => .ofBitVec 0x93e415c1817571053d8603fe85585840e43c6af1699fbc63740187687793713f#256
  | 1 => .ofBitVec 0xa50f9ad32f7b99004c1d13541cb3202b20edcbbadf50d062f0b4a4ed0b741549#256
  | 2 => .ofBitVec 0x7a1223a28ac472d8c64f003f88d8a2d181045f4c32b95bd49f1df21f371d5ab0#256
  | 3 => .ofBitVec 0x04f7548fb4659eb8ce4e38da517cb5a919e9bb828abb2fa2eb5f5d0b7a09aa0b#256
  | 4 => .ofBitVec 0xc4a49fc4ceadccc234b9d2eaabdba05fee8627b5a93898fa1b7b5b5436dcdf25#256
  | 5 => .ofBitVec 0x60e08b908aac6e49242aeaad158831704da76a92c31971d4b8783db777bd9cd9#256
  | 6 => .ofBitVec 0x7b9d9624a92159e0c0240863041f3049130f6965a7f8e3b78037469bf9b0a971#256
  | 7 => .ofBitVec 0xd0018e788cec517693687f2742c86d09f7c7749fb15da6200871fbba88945e73#256
  | 8 => .ofBitVec 0xece5ca22e2b1a94bd10a64ae731a3223f42e5bbe5feb55cb453b5484db5837a0#256
  | 9 => .ofBitVec 0x7090ebfba23c088cd4b3050afa96246ebeda85c0700e3ae53b321f29647097f0#256
  | 10 => .ofBitVec 0x0513c250b0b5f8d83de6b1ecfed51b4ce57682a95a78c03d06de85d634213f8b#256
  | 11 => .ofBitVec 0x534b3c8be145a3347725f932141fcc0404f0aa5342ee18efa5fc9a4bc65a22c7#256
  | 12 => .ofBitVec 0xe64a6c69b1abc702a217faa9967f6059e884565fdcf472ffea8f5f4f9aa642d8#256
  | 13 => .ofBitVec 0xd5dd3331f2ff9417607ab98991218d15bb09575c02ecb7df1bfc1445146e2a90#256
  | 14 => .ofBitVec 0xb93d341919ae147d305b477a4b5a17282f9350141c3808ffc8df563364f6f456#256
  | _ => .ofBitVec 0x3a95256e380d2cb82c38d9403f3584786fef84a508dd1dda3eded3bc93e198bb#256

-- Cache word type roots through exponent 8 and derive larger roots by doubling.
private def wordTmr : Nat → Hash256
  | 0 => .ofBitVec 0x885a22de3edb3f40db0609c24023303fec6787be4d4921e45ee9d983acb5d89d#256
  | 1 => .ofBitVec 0x5522ba1c92894df25723cfeb5af259f4c55a5cfc8200d59bad0964997f9b2b04#256
  | 2 => .ofBitVec 0xfa28ba9f0f07b4fae4dd8623614112ff3bafabe29c415d2e0c1ed3c4135128e0#256
  | 3 => .ofBitVec 0xd343e4d5faa4cea44bb711ef4b1b96b7e0fb26cfa85a960439ba8458c0b6c5c3#256
  | 4 => .ofBitVec 0x628c361f09cb2e5baad9c6b726a9fa95d1da67797ee24ccf01410c9793399500#256
  | 5 => .ofBitVec 0xb1a9f9687833dc44bc8f17d3cbc255b7aa499a78fec85cc98a0c335c86ed26e9#256
  | 6 => .ofBitVec 0xfd75bcd8cb55a5e424e09288ac8eb42942534ec1099b72bece0ea2c5479bf3e7#256
  | 7 => .ofBitVec 0xe394d2a0516d738d6e0459b91bb0dd471d0daa779671a5313b62140ec70a226e#256
  | 8 => .ofBitVec 0xe4c4728d876749bebe4d6297dfadd42ce26844500d96c5e9146157508eb9098f#256
  | n + 9 => let h := wordTmr (n + 8); Merkle.tmrProd h h

private def fastScribe : (n : Nat) → BitVec (2 ^ n) → Hash256
  | 0, w => Merkle.scribeWordCmr 0 w
  | 1, w => pairCmr w.toNat
  | 2, w => nibCmr w.toNat
  | n + 3, w =>
    let width := 2 ^ (n + 2)
    let hi := w.extractLsb' width width
    let lo := w.extractLsb' 0 width
    let h := fastScribe (n + 2) hi

    match hi == lo with
    | true => Merkle.cmrPair h h
    | false => Merkle.cmrPair h (fastScribe (n + 2) lo)

def fastWordCmr (n : Nat) (w : BitVec (2 ^ n)) : Hash256 :=
  Merkle.cmrJet (BitVec.ofNat 64 (2 ^ n))
    (Merkle.ihrFinalize (fastScribe n w) Merkle.tmrUnit (wordTmr n))

private theorem pairCmr_eq : ∀ w : BitVec 2, Merkle.scribeWordCmr 1 w = pairCmr w.toNat
  | .ofFin i => by
    have h0 : Merkle.cmrInjl Merkle.cmrUnit = _ := Merkle.cmr_injl_unit
    have h1 : Merkle.cmrInjr Merkle.cmrUnit = _ := Merkle.cmr_injr_unit

    simp only [Merkle.scribeWordCmr, h0, h1]
    revert i
    decide +kernel

private theorem nibCmr_eq : ∀ w : BitVec 4, Merkle.scribeWordCmr 2 w = nibCmr w.toNat
  | .ofFin i => by
    rw [Merkle.scribeWordCmr, pairCmr_eq, pairCmr_eq]
    revert i
    decide +kernel

private theorem fastScribe_eq : (n : Nat) → (w : BitVec (2 ^ n)) →
    Merkle.scribeWordCmr n w = fastScribe n w
  | 0, _ => rfl
  | 1, w => pairCmr_eq w
  | 2, w => nibCmr_eq w
  | n + 3, w => by
    change Merkle.cmrPair _ _ = _
    unfold fastScribe
    dsimp only
    rw [fastScribe_eq (n + 2), fastScribe_eq (n + 2)]

    split
    · rename_i h
      rw [eq_of_beq h]
    · rfl

private theorem wordTmr_eq : (n : Nat) → Merkle.typeRoot (.word n) = wordTmr n
  | 0 => by decide +kernel
  | n + 1 => by
    change Merkle.tmrProd (Merkle.typeRoot (.word n)) (Merkle.typeRoot (.word n)) = _
    rw [wordTmr_eq n]

    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +kernel
    | _ + 8 => rfl

theorem wordCmr_eq_fast (n : Nat) (w : BitVec (2 ^ n)) :
    Merkle.wordCmr n w = fastWordCmr n w := by
  rw [Merkle.wordCmr, fastWordCmr, fastScribe_eq, wordTmr_eq]
  rfl

-- Generate equation lemmas here so downstream modules cannot acquire them.
private theorem eqns_owned : True :=
  let _ := @fastWordCmr.eq_1
  let _ := @fastWordCmr.eq_def
  trivial

end Simplicity2Lean
