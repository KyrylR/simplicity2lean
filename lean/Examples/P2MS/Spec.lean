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

/-- Each step leaves the counter unchanged for a missing signature or increments it after verifying the signature. -/
private def Step (k : Skel ElementsJet) : Prop :=
  ∀ {env : ElementsEnv} {n : BitVec 8} {pk : BitVec 256} (opt : UVal) {tr : ElementsTrace}
    {Q : UVal → ElementsTrace → Prop},
    (∀ tr' (used : Bool), tr ⊆ tr' → (used = true → SignedBy pk.toNat env tr') →
      Q (toU (BitWidth.w8.write (bump n used))) tr') →
    wp ElementsJet.jetSem env k Q (.pair (toU (BitWidth.w8.write n)) (.pair (toU_word 8 pk) opt)) tr

theorem certified : ElementsCertified cmr skel Policy :=
  suffices step : Step _ from
    elements_certified_of_wp skel_cmr fun _ _ _ => fun
      | .pair s₁ tail =>
        step s₁ fun _ u₁ _ h₁ =>
        match tail with
        | .pair s₂ s₃ =>
          step s₂ fun _ u₂ sub₂ h₂ =>
          step s₃ fun _ u₃ sub₃ h₃ =>
          wp_eq .w8 fun _ sub₄ heq =>
            have sub₂₄ := sub₃.trans sub₄
            have sub₁₄ := sub₂.trans sub₂₄

            match two_of_three u₁ u₂ u₃ heq with
            | .inl ⟨a, b⟩ => .inl ⟨(h₁ a).mono sub₁₄, (h₂ b).mono sub₂₄⟩
            | .inr (.inl ⟨a, c⟩) => .inr (.inl ⟨(h₁ a).mono sub₁₄, (h₃ c).mono sub₄⟩)
            | .inr (.inr ⟨b, c⟩) => .inr (.inr ⟨(h₂ b).mono sub₂₄, (h₃ c).mono sub₄⟩)
        | .unit | .inl _ | .inr _ => trivial
      | .unit | .inl _ | .inr _ => trivial
  by
    intro env n pk opt tr Q next

    cases opt with
    | inl => exact next tr false (List.Subset.refl _) nofun
    | inr sig =>
      refine wp_frame (fun sub h => h.trans sub) (List.Subset.refl tr) <|
        jet_wp_unit rfl <| jet_signed fun _ signed => jet_wp_word_unary ?_

      let carry := decide (2 ^ 8 ≤ n.toNat + 1 + 0)
      refine wp_assert (.scalar (.complement .w1)) (CoreJet.ofBit carry) (!carry)
        (by cases carry <;> rfl) fun _ sub _ subAll => ?_

      change Q (toU (BitWidth.w8.write ((n + 1 : BitVec 8) + 0#8))) _
      rw [BitVec.add_zero]
      exact next _ true subAll fun _ => (signed _).mono ((List.subset_cons_self _ _).trans sub)
    | _ => trivial

theorem sound : ElementsSound cmr skel Policy := elements_certified_sound certified

private def witness : Witness :=
  ⟨(.inr (testSig (testEnv cmr) .one), .inr (testSig (testEnv cmr) .two), .inl ())⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, witness, testEnv_wf cmr, rfl, prog_agree witness, by decide +kernel⟩

end Examples.P2MS
