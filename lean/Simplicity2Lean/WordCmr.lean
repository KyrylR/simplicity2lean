import SimplicityCore.Spec.MerkleRoot

open Simplicity

namespace Simplicity2Lean

/-! Precomputed nibble CMRs and symbolic word type Merkle roots for fast
pure-kernel `Merkle.wordCmr` evaluation without expanding per-bit scribe trees. -/

private def pairCmr : Nat → Hash256
  | 0 => .ofBitVec 0xd7fe8db34cbe07fbbbbe2dfb5f93f67835f28251c5699d697e5329b1098e557d#256
  | 1 => .ofBitVec 0xc8acfd1ec3362653d5116e841ed1c85656a1b1404b27285cd5583292869dbea0#256
  | 2 => .ofBitVec 0xc05e06a0597a5ca6380337fa9ee62e6c756b80b98e26ec2e4cd8854d53a53ce1#256
  | _ => .ofBitVec 0xcadff522ee374c329fa844807ac2d8e74034c5ef19a40043149fcc1d5e14c2cb#256

private def nibCmr : Nat → Hash256
  | 0  => .ofBitVec 0x93e415c1817571053d8603fe85585840e43c6af1699fbc63740187687793713f#256
  | 1  => .ofBitVec 0xa50f9ad32f7b99004c1d13541cb3202b20edcbbadf50d062f0b4a4ed0b741549#256
  | 2  => .ofBitVec 0x7a1223a28ac472d8c64f003f88d8a2d181045f4c32b95bd49f1df21f371d5ab0#256
  | 3  => .ofBitVec 0x04f7548fb4659eb8ce4e38da517cb5a919e9bb828abb2fa2eb5f5d0b7a09aa0b#256
  | 4  => .ofBitVec 0xc4a49fc4ceadccc234b9d2eaabdba05fee8627b5a93898fa1b7b5b5436dcdf25#256
  | 5  => .ofBitVec 0x60e08b908aac6e49242aeaad158831704da76a92c31971d4b8783db777bd9cd9#256
  | 6  => .ofBitVec 0x7b9d9624a92159e0c0240863041f3049130f6965a7f8e3b78037469bf9b0a971#256
  | 7  => .ofBitVec 0xd0018e788cec517693687f2742c86d09f7c7749fb15da6200871fbba88945e73#256
  | 8  => .ofBitVec 0xece5ca22e2b1a94bd10a64ae731a3223f42e5bbe5feb55cb453b5484db5837a0#256
  | 9  => .ofBitVec 0x7090ebfba23c088cd4b3050afa96246ebeda85c0700e3ae53b321f29647097f0#256
  | 10 => .ofBitVec 0x0513c250b0b5f8d83de6b1ecfed51b4ce57682a95a78c03d06de85d634213f8b#256
  | 11 => .ofBitVec 0x534b3c8be145a3347725f932141fcc0404f0aa5342ee18efa5fc9a4bc65a22c7#256
  | 12 => .ofBitVec 0xe64a6c69b1abc702a217faa9967f6059e884565fdcf472ffea8f5f4f9aa642d8#256
  | 13 => .ofBitVec 0xd5dd3331f2ff9417607ab98991218d15bb09575c02ecb7df1bfc1445146e2a90#256
  | 14 => .ofBitVec 0xb93d341919ae147d305b477a4b5a17282f9350141c3808ffc8df563364f6f456#256
  | _  => .ofBitVec 0x3a95256e380d2cb82c38d9403f3584786fef84a508dd1dda3eded3bc93e198bb#256

private def wordTmr : Nat → Hash256
  | 0 => Merkle.tmrSum Merkle.tmrUnit Merkle.tmrUnit
  | n + 1 => let h := wordTmr n; Merkle.tmrProd h h

private def fastScribe : (n : Nat) → BitVec (2 ^ n) → Hash256
  | 0, w => Merkle.scribeWordCmr 0 w | 1, w => pairCmr w.toNat | 2, w => nibCmr w.toNat
  | n + 3, w =>
    let hi := w.extractLsb' (2 ^ (n + 2)) (2 ^ (n + 2))
    let lo := w.extractLsb' 0 (2 ^ (n + 2))
    if hi == lo then let h := fastScribe (n + 2) hi; Merkle.cmrPair h h
    else Merkle.cmrPair (fastScribe (n + 2) hi) (fastScribe (n + 2) lo)

def fastWordCmr (n : Nat) (w : BitVec (2 ^ n)) : Hash256 :=
  Merkle.cmrJet (BitVec.ofNat 64 (2 ^ n))
    (Merkle.ihrFinalize (fastScribe n w) Merkle.tmrUnit (wordTmr n))

private theorem pairCmr_eq : ∀ w : BitVec 2, Merkle.scribeWordCmr 1 w = pairCmr w.toNat
  | .ofFin i => by
    have h0 : Merkle.cmrInjl Merkle.cmrUnit = _ := Merkle.cmr_injl_unit
    have h1 : Merkle.cmrInjr Merkle.cmrUnit = _ := Merkle.cmr_injr_unit
    exact (by intro j; simp only [Merkle.scribeWordCmr, h0, h1]; revert j; decide +kernel :
      ∀ j : Fin (2 ^ 2), Merkle.scribeWordCmr 1 (.ofFin j) = pairCmr j.val) i

private theorem nibCmr_eq : ∀ w : BitVec 4, Merkle.scribeWordCmr 2 w = nibCmr w.toNat
  | .ofFin i => by
    rw [Merkle.scribeWordCmr, pairCmr_eq, pairCmr_eq]
    exact (by decide +kernel : ∀ j : Fin (2 ^ 4),
      Merkle.cmrPair (pairCmr ((BitVec.ofFin j).extractLsb' 2 2).toNat)
        (pairCmr ((BitVec.ofFin j).extractLsb' 0 2).toNat) = nibCmr j.val) i

private theorem fastScribe_eq : (n : Nat) → (w : BitVec (2 ^ n)) →
    Merkle.scribeWordCmr n w = fastScribe n w
  | 0, _ => rfl | 1, w => pairCmr_eq w | 2, w => nibCmr_eq w
  | n + 3, w => by
    change Merkle.cmrPair _ _ = _; unfold fastScribe; dsimp only; split
    · rename_i h; rw [fastScribe_eq (n + 2), fastScribe_eq (n + 2), eq_of_beq h]
    · rw [fastScribe_eq (n + 2), fastScribe_eq (n + 2)]

private theorem wordTmr_eq : (n : Nat) → Merkle.typeRoot (.word n) = wordTmr n
  | 0 => rfl | n + 1 => congrArg (fun h => Merkle.tmrProd h h) (wordTmr_eq n)

theorem wordCmr_eq_fast (n : Nat) (w : BitVec (2 ^ n)) :
    Merkle.wordCmr n w = fastWordCmr n w := by
  simp only [Merkle.wordCmr, Merkle.typeRoot, fastWordCmr, fastScribe_eq, wordTmr_eq]

end Simplicity2Lean
