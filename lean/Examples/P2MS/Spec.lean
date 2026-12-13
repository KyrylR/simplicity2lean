import Examples.Common
import Examples.P2MS.Live
import Examples.P2MS.Policy

open Simplicity Simplicity2Lean Examples.Common

namespace Examples.P2MS

private def bump (n : BitVec 8) : Bool → BitVec 8
  | true => n + 1
  | false => n

private theorem two_of_three : ∀ a b c : Bool,
    bump (bump (bump 0 a) b) c = 2 → (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c) := by decide

/-- `s5` implements `checksig_add`, leaving the counter unchanged without a signature or verifying `pk` and incrementing the counter by 1. -/
private theorem wp_add {env : ElementsEnv} {n : BitVec 8} {pk : BitVec 256}
    (opt : UVal) {tr : ElementsTrace} {Q : UVal → ElementsTrace → Prop}
    (next : ∀ tr' (used : Bool), tr ⊆ tr' → (used = true → SignedBy pk.toNat env tr') →
      Q (toU (BitWidth.w8.write (bump n used))) tr') :
    wp ElementsJet.jetSem env s5 Q
      (.pair (toU (BitWidth.w8.write n)) (.pair (toU_word 8 pk) opt)) tr := by
  cases opt with
  | inl => exact next tr false (List.Subset.refl _) nofun
  | inr sig =>
    refine wp_frame (fun sub h => h.trans sub) (List.Subset.refl tr) <|
      wp_checksig fun _ signed => jet_wp_word_unary ?_
    let carry := decide (2 ^ 8 ≤ n.toNat + 1 + 0)
    refine wp_assert (.scalar (.complement .w1)) (CoreJet.ofBit carry) (!carry)
      (by cases carry <;> rfl) fun _ sub _ subAll => ?_
    change Q (toU (BitWidth.w8.write ((n + 1 : BitVec 8) + 0#8))) _; rw [BitVec.add_zero]
    exact next _ true subAll fun _ => signed.mono ((List.subset_cons_self _ _).trans sub)
  | _ => trivial

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun _ _ _ => fun
    | .pair s₁ tail =>
      wp_add s₁ fun _ u₁ _ h₁ =>
      match tail with
      | .pair s₂ s₃ =>
        wp_add s₂ fun _ u₂ sub₂ h₂ =>
        wp_add s₃ fun _ u₃ sub₃ h₃ =>
        wp_eq .w8 fun _ sub₄ heq =>
          have sub₂₄ := sub₃.trans sub₄
          have sub₁₄ := sub₂.trans sub₂₄
          match two_of_three u₁ u₂ u₃ heq with
          | .inl ⟨a, b⟩ => .inl ⟨(h₁ a).mono sub₁₄, (h₂ b).mono sub₂₄⟩
          | .inr (.inl ⟨a, c⟩) => .inr (.inl ⟨(h₁ a).mono sub₁₄, (h₃ c).mono sub₄⟩)
          | .inr (.inr ⟨b, c⟩) => .inr (.inr ⟨(h₂ b).mono sub₂₄, (h₃ c).mono sub₄⟩)
      | .unit | .inl _ | .inr _ => trivial
    | .unit | .inl _ | .inr _ => trivial

theorem sound : ElementsSound cmr skel Policy := elements_certified_sound certified

-- BIP-340 with d = 1 and 2, zero auxiliary randomness and (testEnv cmr).sigAllHash.
private def witness : Witness :=
  ⟨(
    .inr (
      SecpJet.write 0xda6745f2576c6e9bb125ae5d3d7b4b28471c292a170f8a9149685fc88dc28433,
      SecpJet.write 0xb326f8541dae257f0e5c84849d2cbe309a05a88bda2a860028ccc090d5d50a47
    ),
    .inr (
      SecpJet.write 0xa398c6f124b0caad6d5ca1925cfa1a50d2fee90bbddf9483c7395ce2412ee540,
      SecpJet.write 0x807a28b4ee4fd7737279a89fde2cb2382cb189753b66c10abf3e0b064e290080
    ),
    .inl ()
  )⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, witness, testEnv_wf cmr, rfl, prog_agree witness, by decide +kernel⟩

end Examples.P2MS
