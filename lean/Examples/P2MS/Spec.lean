import Examples.Common
import Examples.P2MS.Live
import Examples.P2MS.Policy

open Simplicity Simplicity2Lean Examples.Common

namespace Examples.P2MS

/-- At least `k` positions in `pks` have verified signatures for `env` in `tr`. -/
private def AtLeast (env : ElementsEnv) (tr : ElementsTrace) : Nat → List Nat → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | k + 1, pk :: pks => (SignedBy pk env tr ∧ AtLeast env tr k pks) ∨ AtLeast env tr (k + 1) pks

private theorem AtLeast.mono {env : ElementsEnv} {tr₁ tr₂ : ElementsTrace} {k : Nat} {pks : List Nat}
    (sub : tr₁ ⊆ tr₂) : AtLeast env tr₁ k pks → AtLeast env tr₂ k pks := by
  induction pks generalizing k with
  | nil => cases k <;> exact id
  | cons pk pks ih =>
    cases k with
    | zero => exact id
    | succ k => exact Or.imp (And.imp (SignedBy.mono sub) ih) ih

private theorem AtLeast.skip {env : ElementsEnv} {tr : ElementsTrace} {k : Nat} {pk : Nat}
    {pks : List Nat} (h : AtLeast env tr k pks) : AtLeast env tr k (pk :: pks) := by
  cases k with | zero => trivial | succ _ => exact .inr h

/-- `s5` implements `checksig_add`: an optional signature either leaves the counter
unchanged or verifies `pk` and increments the counter by 1. -/
private theorem wp_add {env : ElementsEnv} (c : Nat) (seen : List Nat) {pk : BitVec 256}
    (opt : UVal) {tr : ElementsTrace} {Q : UVal → ElementsTrace → Prop}
    (h : AtLeast env tr c seen)
    (next : ∀ tr' c', c' ≤ c + 1 → AtLeast env tr' c' (pk.toNat :: seen) →
      Q (toU_word 3 (BitVec.ofNat 8 c')) tr') :
    wp ElementsJet.jetSem env s5 Q
      (.pair (toU_word 3 (BitVec.ofNat 8 c)) (.pair (toU_word 8 pk) opt)) tr := by
  cases opt with
  | inl => exact next tr c (Nat.le_succ c) h.skip
  | inr sig =>
    have hinc : (WordJet.increment .w8).eval false (BitVec.ofNat 8 c, 0, 0, 0) =
        (CoreJet.ofBit _, BitWidth.w8.write (BitVec.ofNat 8 (c + 1))) :=
      congrArg (CoreJet.ofBit _, BitWidth.w8.write ·) (by
        change BitVec.ofNat 8 c + 1#8 + 0#8 = BitVec.ofNat 8 (c + 1)
        rw [BitVec.add_zero, ← BitVec.ofNat_add])
    refine wp_checksig fun _ sub₁ signed => jet_wp_word_unary hinc <| jet_wp_skip_verify fun _ sub₂ => ?_
    have sub := (List.subset_cons_self _ _).trans sub₂
    exact next _ (c + 1) (Nat.le_refl _) (.inl ⟨signed.mono sub, h.mono (sub₁.trans sub)⟩)
  | _ => trivial

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun _ _ _ sigs => by
    rcases sigs with _ | _ | _ | ⟨s₁, tail⟩ <;> try trivial
    refine wp_add 0 [] s₁ trivial fun _ c₁ hc₁ h₁ => ?_
    rcases tail with _ | _ | _ | ⟨s₂, s₃⟩ <;> try trivial
    refine wp_add c₁ _ s₂ h₁ fun _ c₂ hc₂ h₂ =>
      wp_add c₂ _ s₃ h₂ fun _ c₃ hc₃ h₃ =>
      wp_eq .w8 fun _ sub heq => ?_
    obtain rfl : c₃ = 2 := eq_of_ofNat_eq (by omega) (by decide) heq
    have h := h₃.mono sub
    simp only [AtLeast, or_false, and_true, and_false] at h
    rcases h with ⟨p3, p2 | p1⟩ | ⟨p2, p1⟩
    · exact .inr (.inr ⟨p2, p3⟩)
    · exact .inr (.inl ⟨p1, p3⟩)
    · exact .inl ⟨p1, p2⟩

theorem sound : ElementsSound cmr skel Policy :=
  elements_certified_sound certified

-- BIP-340 with d = 1 and 2, zero auxiliary randomness and (testEnv cmr).sigAllHash.
private def witness : Witness :=
  ⟨(.inr (SecpJet.write 0xda6745f2576c6e9bb125ae5d3d7b4b28471c292a170f8a9149685fc88dc28433,
          SecpJet.write 0xb326f8541dae257f0e5c84849d2cbe309a05a88bda2a860028ccc090d5d50a47),
    .inr (SecpJet.write 0xa398c6f124b0caad6d5ca1925cfa1a50d2fee90bbddf9483c7395ce2412ee540,
          SecpJet.write 0x807a28b4ee4fd7737279a89fde2cb2382cb189753b66c10abf3e0b064e290080),
    .inl ())⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, witness, testEnv_wf cmr, rfl, prog_agree witness, by decide +kernel⟩

end Examples.P2MS
