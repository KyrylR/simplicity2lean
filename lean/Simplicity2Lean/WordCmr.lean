import SimplicityCore.Spec.MerkleRoot

open Simplicity

namespace Simplicity2Lean

/-! Precomputed nibble CMRs and word type Merkle roots for fast pure-kernel
`Merkle.wordCmr` evaluation without expanding per-bit scribe trees. -/

private def bitCmr : Nat → Hash256
  | 0 => ⟨0x8881aff5#32, 0x160cc0c9#32, 0xf8ecead8#32, 0xb401fa97#32, 0xeef5fc60#32, 0x752e98d2#32, 0x47561a4d#32, 0xa6ce965e#32⟩
  | _ => ⟨0xa0438b72#32, 0x3648727b#32, 0x3f2d185f#32, 0xcd9569e0#32, 0x22a4478e#32, 0xb25fdfa5#32, 0x38eac59d#32, 0x817c311c#32⟩

private def pairCmr : Nat → Hash256
  | 0 => ⟨0xd7fe8db3#32, 0x4cbe07fb#32, 0xbbbe2dfb#32, 0x5f93f678#32, 0x35f28251#32, 0xc5699d69#32, 0x7e5329b1#32, 0x098e557d#32⟩
  | 1 => ⟨0xc8acfd1e#32, 0xc3362653#32, 0xd5116e84#32, 0x1ed1c856#32, 0x56a1b140#32, 0x4b27285c#32, 0xd5583292#32, 0x869dbea0#32⟩
  | 2 => ⟨0xc05e06a0#32, 0x597a5ca6#32, 0x380337fa#32, 0x9ee62e6c#32, 0x756b80b9#32, 0x8e26ec2e#32, 0x4cd8854d#32, 0x53a53ce1#32⟩
  | _ => ⟨0xcadff522#32, 0xee374c32#32, 0x9fa84480#32, 0x7ac2d8e7#32, 0x4034c5ef#32, 0x19a40043#32, 0x149fcc1d#32, 0x5e14c2cb#32⟩

/-- Precomputed CMRs of all 16 4-bit scribe words (`Merkle.scribeWordCmr 2`). -/
def nibCmr : Nat → Hash256
  | 0  => ⟨0x93e415c1#32, 0x81757105#32, 0x3d8603fe#32, 0x85585840#32, 0xe43c6af1#32, 0x699fbc63#32, 0x74018768#32, 0x7793713f#32⟩
  | 1  => ⟨0xa50f9ad3#32, 0x2f7b9900#32, 0x4c1d1354#32, 0x1cb3202b#32, 0x20edcbba#32, 0xdf50d062#32, 0xf0b4a4ed#32, 0x0b741549#32⟩
  | 2  => ⟨0x7a1223a2#32, 0x8ac472d8#32, 0xc64f003f#32, 0x88d8a2d1#32, 0x81045f4c#32, 0x32b95bd4#32, 0x9f1df21f#32, 0x371d5ab0#32⟩
  | 3  => ⟨0x04f7548f#32, 0xb4659eb8#32, 0xce4e38da#32, 0x517cb5a9#32, 0x19e9bb82#32, 0x8abb2fa2#32, 0xeb5f5d0b#32, 0x7a09aa0b#32⟩
  | 4  => ⟨0xc4a49fc4#32, 0xceadccc2#32, 0x34b9d2ea#32, 0xabdba05f#32, 0xee8627b5#32, 0xa93898fa#32, 0x1b7b5b54#32, 0x36dcdf25#32⟩
  | 5  => ⟨0x60e08b90#32, 0x8aac6e49#32, 0x242aeaad#32, 0x15883170#32, 0x4da76a92#32, 0xc31971d4#32, 0xb8783db7#32, 0x77bd9cd9#32⟩
  | 6  => ⟨0x7b9d9624#32, 0xa92159e0#32, 0xc0240863#32, 0x041f3049#32, 0x130f6965#32, 0xa7f8e3b7#32, 0x8037469b#32, 0xf9b0a971#32⟩
  | 7  => ⟨0xd0018e78#32, 0x8cec5176#32, 0x93687f27#32, 0x42c86d09#32, 0xf7c7749f#32, 0xb15da620#32, 0x0871fbba#32, 0x88945e73#32⟩
  | 8  => ⟨0xece5ca22#32, 0xe2b1a94b#32, 0xd10a64ae#32, 0x731a3223#32, 0xf42e5bbe#32, 0x5feb55cb#32, 0x453b5484#32, 0xdb5837a0#32⟩
  | 9  => ⟨0x7090ebfb#32, 0xa23c088c#32, 0xd4b3050a#32, 0xfa96246e#32, 0xbeda85c0#32, 0x700e3ae5#32, 0x3b321f29#32, 0x647097f0#32⟩
  | 10 => ⟨0x0513c250#32, 0xb0b5f8d8#32, 0x3de6b1ec#32, 0xfed51b4c#32, 0xe57682a9#32, 0x5a78c03d#32, 0x06de85d6#32, 0x34213f8b#32⟩
  | 11 => ⟨0x534b3c8b#32, 0xe145a334#32, 0x7725f932#32, 0x141fcc04#32, 0x04f0aa53#32, 0x42ee18ef#32, 0xa5fc9a4b#32, 0xc65a22c7#32⟩
  | 12 => ⟨0xe64a6c69#32, 0xb1abc702#32, 0xa217faa9#32, 0x967f6059#32, 0xe884565f#32, 0xdcf472ff#32, 0xea8f5f4f#32, 0x9aa642d8#32⟩
  | 13 => ⟨0xd5dd3331#32, 0xf2ff9417#32, 0x607ab989#32, 0x91218d15#32, 0xbb09575c#32, 0x02ecb7df#32, 0x1bfc1445#32, 0x146e2a90#32⟩
  | 14 => ⟨0xb93d3419#32, 0x19ae147d#32, 0x305b477a#32, 0x4b5a1728#32, 0x2f935014#32, 0x1c3808ff#32, 0xc8df5633#32, 0x64f6f456#32⟩
  | _  => ⟨0x3a95256e#32, 0x380d2cb8#32, 0x2c38d940#32, 0x3f358478#32, 0x6fef84a5#32, 0x08dd1dda#32, 0x3eded3bc#32, 0x93e198bb#32⟩

/-- Precomputed Type Merkle Roots for `Ty.word n` (`n = 0..8`), with linear
doubling fallback for larger word widths. -/
def wordTmr : Nat → Hash256
  | 0 => ⟨0x885a22de#32, 0x3edb3f40#32, 0xdb0609c2#32, 0x4023303f#32, 0xec6787be#32, 0x4d4921e4#32, 0x5ee9d983#32, 0xacb5d89d#32⟩
  | 1 => ⟨0x5522ba1c#32, 0x92894df2#32, 0x5723cfeb#32, 0x5af259f4#32, 0xc55a5cfc#32, 0x8200d59b#32, 0xad096499#32, 0x7f9b2b04#32⟩
  | 2 => ⟨0xfa28ba9f#32, 0x0f07b4fa#32, 0xe4dd8623#32, 0x614112ff#32, 0x3bafabe2#32, 0x9c415d2e#32, 0x0c1ed3c4#32, 0x135128e0#32⟩
  | 3 => ⟨0xd343e4d5#32, 0xfaa4cea4#32, 0x4bb711ef#32, 0x4b1b96b7#32, 0xe0fb26cf#32, 0xa85a9604#32, 0x39ba8458#32, 0xc0b6c5c3#32⟩
  | 4 => ⟨0x628c361f#32, 0x09cb2e5b#32, 0xaad9c6b7#32, 0x26a9fa95#32, 0xd1da6779#32, 0x7ee24ccf#32, 0x01410c97#32, 0x93399500#32⟩
  | 5 => ⟨0xb1a9f968#32, 0x7833dc44#32, 0xbc8f17d3#32, 0xcbc255b7#32, 0xaa499a78#32, 0xfec85cc9#32, 0x8a0c335c#32, 0x86ed26e9#32⟩
  | 6 => ⟨0xfd75bcd8#32, 0xcb55a5e4#32, 0x24e09288#32, 0xac8eb429#32, 0x42534ec1#32, 0x099b72be#32, 0xce0ea2c5#32, 0x479bf3e7#32⟩
  | 7 => ⟨0xe394d2a0#32, 0x516d738d#32, 0x6e0459b9#32, 0x1bb0dd47#32, 0x1d0daa77#32, 0x9671a531#32, 0x3b62140e#32, 0xc70a226e#32⟩
  | 8 => ⟨0xe4c4728d#32, 0x876749be#32, 0xbe4d6297#32, 0xdfadd42c#32, 0xe2684450#32, 0x0d96c5e9#32, 0x14615750#32, 0x8eb9098f#32⟩
  | n + 9 => let h := wordTmr (n + 8); Merkle.tmrProd h h

/-- Fast scribe CMR bottoming out at precomputed 4-bit nibbles, with equal-half sharing. -/
def fastScribe : (n : Nat) → BitVec (2 ^ n) → Hash256
  | 0, w => bitCmr w.toNat
  | 1, w => pairCmr w.toNat
  | 2, w => nibCmr w.toNat
  | n + 3, w =>
    let hi := w.extractLsb' (2 ^ (n + 2)) (2 ^ (n + 2))
    let lo := w.extractLsb' 0 (2 ^ (n + 2))
    if hi == lo then let h := fastScribe (n + 2) hi; Merkle.cmrPair h h
    else Merkle.cmrPair (fastScribe (n + 2) hi) (fastScribe (n + 2) lo)

def fastWordCmr (n : Nat) (w : BitVec (2 ^ n)) : Hash256 :=
  Merkle.cmrJet (BitVec.ofNat 64 (2 ^ n))
    (Merkle.ihrFinalize (fastScribe n w) Merkle.tmrUnit (wordTmr n))

private theorem bitCmr_eq : ∀ w : BitVec 1, Merkle.scribeWordCmr 0 w = bitCmr w.toNat
  | .ofFin i =>
    (by decide +kernel : ∀ i : Fin (2 ^ 1),
      Merkle.scribeWordCmr 0 (.ofFin i) = bitCmr (BitVec.ofFin i).toNat) i

private theorem pairCmr_eq : ∀ w : BitVec 2, Merkle.scribeWordCmr 1 w = pairCmr w.toNat
  | .ofFin i => by
    rw [Merkle.scribeWordCmr, bitCmr_eq, bitCmr_eq]
    have h : ∀ i : Fin (2 ^ 2),
        Merkle.cmrPair (bitCmr ((BitVec.ofFin i).extractLsb' 1 1).toNat)
          (bitCmr ((BitVec.ofFin i).extractLsb' 0 1).toNat) = pairCmr (BitVec.ofFin i).toNat := by
      decide +kernel
    exact h i

theorem nibCmr_eq : ∀ w : BitVec 4, Merkle.scribeWordCmr 2 w = nibCmr w.toNat
  | .ofFin i => by
    rw [Merkle.scribeWordCmr, pairCmr_eq, pairCmr_eq]
    have h : ∀ i : Fin (2 ^ 4),
        Merkle.cmrPair (pairCmr ((BitVec.ofFin i).extractLsb' 2 2).toNat)
          (pairCmr ((BitVec.ofFin i).extractLsb' 0 2).toNat) = nibCmr (BitVec.ofFin i).toNat := by
      decide +kernel
    exact h i

theorem fastScribe_eq : (n : Nat) → (w : BitVec (2 ^ n)) →
    Merkle.scribeWordCmr n w = fastScribe n w
  | 0, w => bitCmr_eq w
  | 1, w => pairCmr_eq w
  | 2, w => nibCmr_eq w
  | n + 3, w => by
    change Merkle.cmrPair _ _ = _
    unfold fastScribe; dsimp only
    split
    · rename_i h
      rw [fastScribe_eq (n + 2), fastScribe_eq (n + 2), eq_of_beq h]
    · rw [fastScribe_eq (n + 2), fastScribe_eq (n + 2)]

theorem wordTmr_eq : (n : Nat) → Merkle.typeRoot (.word n) = wordTmr n
  | 0 => by decide +kernel
  | 1 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 0]; decide +kernel
  | 2 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 1]; decide +kernel
  | 3 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 2]; decide +kernel
  | 4 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 3]; decide +kernel
  | 5 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 4]; decide +kernel
  | 6 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 5]; decide +kernel
  | 7 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 6]; decide +kernel
  | 8 => by rw [Ty.word, Merkle.typeRoot, wordTmr_eq 7]; decide +kernel
  | n + 9 => by
    change Merkle.tmrProd (Merkle.typeRoot (.word (n + 8))) (Merkle.typeRoot (.word (n + 8))) = _
    rw [wordTmr_eq (n + 8)]; rfl

theorem wordCmr_eq_fast (n : Nat) (w : BitVec (2 ^ n)) :
    Merkle.wordCmr n w = fastWordCmr n w := by
  simp only [Merkle.wordCmr, Merkle.typeRoot, fastWordCmr, fastScribe_eq, wordTmr_eq]

end Simplicity2Lean
